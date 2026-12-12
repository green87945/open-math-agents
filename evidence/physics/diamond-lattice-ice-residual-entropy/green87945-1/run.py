#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""A lower bound for cubic ice. Prepared by green87945.

Census, kernels, conflict and splice routines adapted from jangsa
(#262064, 76bcf2a37a27), ipt01titus (#248836, 8f6368d2c4fb and #240691)
and rgoldman73-dev (#247466), under Apache-2.0. This version adds
two-cut slabs, balanced cuts, staged interpolation with bidirectional
group deletion, and bit-parallel contact propagation.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from functools import lru_cache
from math import comb, factorial
import json

LIMIT = 32


def diamond_ball(radius):
    # The A and B sublattices have coordinate sum 0 and 1, respectively.
    coords = [(0, 0, 0, 0)]
    index = {coords[0]: 0}
    neighbors = []
    for v in coords:
        sign = 1 - 2 * sum(v)
        row = []
        for i in range(4):
            w = tuple(x + (sign if i == k else 0) for k, x in enumerate(v))
            if sum(map(abs, w)) > radius:
                continue
            if w not in index:
                index[w] = len(coords)
                coords.append(w)
            u = index[w]
            # An edge is named by its A endpoint and coordinate direction.
            edge = 4 * (index[v] if sign == 1 else u) + i
            row.append((u, edge))
        neighbors.append(row)
    return coords, neighbors


def target_table(coords, neighbors, dest):
    distances = [sum(abs(a-b) for a,b in zip(v, coords[dest])) for v in coords]
    # Store only edges that can still reach the chosen endpoint in time.
    return [[[(w,e) for w,e in row if e not in (0,1) and distances[w] < r]
             for row in neighbors] for r in range(LIMIT//2)]


def half_paths(table, mid, steps):
    vertices, bonds, used = [mid], [], set()
    def visit(v, r):
        if r == 0:
            yield tuple(vertices), tuple(bonds)
            return
        for w, e in table[r][v]:
            if e in used:
                continue
            vertices.append(w)
            bonds.append(e)
            used.add(e)
            yield from visit(w, r-1)
            used.remove(e)
            bonds.pop()
            vertices.pop()
    yield from visit(mid, steps)


def path_masks(paths):
    # Lists of row numbers are packed into Python integer bitsets once.
    by_vertex, by_edge, by_repeats = defaultdict(list), defaultdict(list), defaultdict(list)
    for i, (vertices, edges) in enumerate(paths):
        distinct = set(vertices)
        by_repeats[len(vertices) - len(distinct)].append(i)
        for v in distinct:
            by_vertex[v].append(i)
        for e in edges:
            by_edge[e].append(i)
    def pack(rows):
        bits = bytearray(rows[-1]//8+1)
        for i in rows:
            bits[i//8] |= 1 << (i % 8)
        return int.from_bytes(bits, 'little')
    return [{key:pack(rows) for key,rows in tab.items()}
            for tab in (by_vertex, by_edge, by_repeats)]


def add_hits(bins, mask):
    """Move each indexed item containing this feature to the next count bin."""
    carry = 0
    for k, group in enumerate(bins):
        hits = group & mask
        bins[k] = (group ^ hits) | carry
        carry = hits
    if carry:
        bins.append(carry)


def count_at_midpoint(mid, steps, left, right):
    right_vertices, right_edges, repeated = path_masks(half_paths(right, mid, steps))
    if not repeated:
        return {}
    # In bit plane p, bit i is digit p of the contact count of right path i.
    init = [0,0,0,0,0]
    for k,mask in repeated.items():
        for p in range(5):
            if (k>>p)&1:
                init[p] |= mask
    all_paths = sum(repeated.values())
    counts = [0]*32
    rv, re = right_vertices.get, right_edges.get
    def addone(a,b,c,d,e,q):
        b0 = a&q
        c0 = b&b0
        d0 = c&c0
        return a^q, b^b0, c^c0, d^d0, e^(d&d0)
    if mid:
        init = addone(*init, rv(0,0))
    # Implement a depth-first tree, traversing only viable suffixes.
    seen={0,mid}
    used=set()
    def descend(v,r,mask,planes,extra):
        if not r:
            a,b,c,d,e=planes
            h=[(mask,extra)]
            for p,group in enumerate((a,b,c,d,e)):
                if group:
                    for u in range(len(h)):
                        g,y=h[u]
                        both = group&g
                        if both:
                            if g==both:
                                h[u]=(both,y+(1<<p))
                            else:
                                h[u]=(g^both,y)
                                h.append((both,y+(1<<p)))
            for g,k in h:counts[k]+=g.bit_count()
            return
        for w,f in left[r][v]:
            if f in used:continue
            old=mask & ~re(f,0)
            if not old:continue
            used.add(f)
            if w in seen:
                descend(w,r-1,old,planes,extra+1)
            else:
                seen.add(w)
                q=rv(w,0)
                descend(w,r-1,old,addone(*planes,q) if q else planes,extra)
                seen.remove(w)
            used.remove(f)
    descend(mid,steps,all_paths,init,int(mid==0))
    return {k:m for k,m in enumerate(counts) if m}


def trail_census(coords, neighbors):
    start, end = neighbors[0][0][0], neighbors[0][1][0]
    left = target_table(coords, neighbors, start)
    right = target_table(coords, neighbors, end)
    # Stabilizer of the unordered pair of specified root bonds.
    perms = [p+q for p in permutations((0,1)) for q in permutations((2,3))]
    reps = []
    for mid, v in enumerate(coords):
        orbit = {tuple(v[i] for i in p) for p in perms}
        if v != min(orbit):
            continue
        d0 = sum(abs(a-b) for a,b in zip(v, coords[start]))
        d1 = sum(abs(a-b) for a,b in zip(v, coords[end]))
        reps.append((mid, len(orbit), max(d0,d1)))
    census = {}
    for length in range(6, LIMIT+1, 2):
        steps = length//2-1
        totals = Counter()
        for mid, orbit, distance in reps:
            if steps < distance or (steps-distance)%2:
                continue
            for j, count in count_at_midpoint(mid, steps, left, right).items():
                totals[j] += orbit*count
        # There are six possible local pairs per vertex. A length-L circuit
        # has L passages, including two at each repeated vertex.
        for j, n in totals.items():
            census[length,j] = Fraction(6*n, length)
        print('counted', length, 'bonds;', sum(totals.values()), 'anchored passages', flush=True)
    return census


def gap_windows(adj, depth):
    """All edge-simple windows starting with bond zero, up to label symmetry."""
    path = [0]
    def grow(v, fresh):
        if len(path) == depth + 2:
            yield tuple(path)
            return
        for w, e in adj[v]:
            label = e % 4
            if e not in path and label <= fresh:
                path.append(e)
                yield from grow(w, fresh + (label == fresh))
                path.pop()
    yield from grow(adj[0][0][0], 1)


def gap_discounts(windows, masks, full, lengths, density):
    """Least gain from seeing the next 10 within the same window."""
    # Accumulate the counts and sum of distances to that next transition.
    costs = set()
    for window in windows:
        remaining = full ^ masks.get(window[1], 0)
        number = total = 0
        for d in range(2, len(window)-1):
            hit = remaining & masks.get(window[d], 0) & ~masks.get(window[d+1], 0)
            n = hit.bit_count()
            number += n
            total += d*n
            remaining ^= hit
        costs.add((number, total))
    return {l: min(l*n - t for n,t in costs)/density for l in lengths}


def side_trails(coords, adj, limit):
    """One passage at zero via bonds 2 and 3, in that order."""
    result = defaultdict(list)
    used = {2}
    seen = Counter([0, adj[0][2][0]])
    distance = [sum(map(abs, v)) for v in coords]
    def visit(v, j):
        for w, e in adj[v]:
            if e in used or len(used)+1+distance[w] > limit:
                continue
            if w == 0:
                if e == 3:
                    result[len(used)+1, j].append(tuple(used - {2}))
                continue
            used.add(e)
            seen[w] += 1
            visit(w, j + (seen[w] == 2))
            seen[w] -= 1
            used.remove(e)
    visit(adj[0][2][0], 0)
    return result


def splice_counts(side, masks, target):
    """Combine two edge-disjoint tours with complementary root passages."""
    k, b = target
    eligible = masks.get(1, 0) & ~(masks.get(2, 0) | masks.get(3, 0))
    counts = {}
    for (l, a), paths in side.items():
        if l > k or l+k > LIMIT or a+b == 0:
            continue
        n = 0
        for edges in paths:
            forbidden = 0
            for e in edges:
                forbidden |= masks.get(e, 0)
            n += (eligible & ~forbidden).bit_count()
        counts[l,a,k,b] = (6 if l == k else 12)*n
    return counts


def short_conflicts(coords, neighbors, density):
    """Mean conflicts from rooted-edge pairs, with source label symmetry."""
    from array import array
    limit = 20
    windows = list(gap_windows(neighbors, 6))
    lengths = range(8, 63, 2)
    sides = side_trails(coords, neighbors, LIMIT//2)
    splices, discounts = {}, {}
    first, anchor = neighbors[0][0]
    distance = [sum(map(abs, v)) for v in coords]
    trails = defaultdict(lambda: array('H'))
    representatives = defaultdict(list)
    used = bytearray(4*len(coords))
    visits = bytearray(len(coords))
    path = [anchor]
    used[anchor] = visits[0] = visits[first] = 1

    def visit(v, length, repeats, next_label, canonical):
        if v == 0:
            key = length, repeats-1   # the final return is the closing visit
            trails[key].extend(path)
            if canonical:
                representatives[key].append(tuple(path))
        for w, e in neighbors[v]:
            if used[e] or length+1+distance[w] > limit:
                continue
            old = visits[w]
            used[e] = 1
            visits[w] = old+1
            path.append(e)
            label = e % 4
            visit(w, length+1, repeats+(old>0),
                  next_label+(label==next_label), canonical and label<=next_label)
            path.pop()
            visits[w] = old
            used[e] = 0

    visit(first,1,0,1,True)
    ordered = sorted(trails, key=lambda group: len(trails[group])//group[0])
    averages = {}
    for index, target in enumerate(ordered):
        k = target[0]
        partners = trails[target]
        n = len(partners)//k
        if n != 6*len(representatives[target]) or Fraction(2*n,k)!=density[target]:
            raise ValueError(('root edge and label symmetry',target))
        rows = defaultdict(lambda: bytearray((n+7)//8))
        for i in range(n):
            pos, bit = i//8, 1 << (i%8)
            for e in partners[i*k:(i+1)*k]:
                if e != anchor:
                    rows[e][pos] |= bit
        masks = {e:int.from_bytes(bits,'little') for e,bits in rows.items()}
        del rows
        full = (1<<n)-1
        splices.update(splice_counts(sides, masks, target))
        discounts[target] = gap_discounts(windows, masks, full, lengths, density[target])
        for src in ordered[:index+1]:
            if max(src[0],k)>18 and min(src[0],k)>16:
                continue
            histogram = Counter()
            for source in representatives[src]:
                bins = [full]
                for e in source:
                    mask = masks.get(e)
                    if mask:
                        add_hits(bins,mask)
                for j, group in enumerate(bins,1):
                    histogram[j] += group.bit_count()
            pairs = 12*sum(Fraction(number,h) for h,number in histogram.items())
            averages[src,target] = averages[target,src] = pairs/(density[src]*density[target])
        del masks
    return averages, discounts, splices


def max_refinements(k):
    """Maximum number of one-circuit pairings on k four-valent junctions."""
    def words(word, unclosed, next_label):
        if len(word) == 2*k:
            yield word
            return
        if next_label < k:
            yield from words(word+(next_label,), unclosed+(next_label,), next_label+1)
        for v in unclosed:
            yield from words(word+(v,), tuple(w for w in unclosed if w != v), next_label)

    @lru_cache(None)
    def completions(edges):
        n = len(edges)//2
        if n == 1:
            return 2
        last = n-1
        keep = [(a,b) for a,b in edges if b != last]
        neighbors = [a for a,b in edges if b == last and a != last]
        def reduced(pairs):
            added = [tuple(sorted(pair)) for pair in pairs]
            return completions(tuple(sorted(keep+added)))
        if not neighbors:
            return 0
        if len(neighbors) == 2:
            return 2*reduced([neighbors])
        a,b,c,d = neighbors
        return sum(reduced(pairs) for pairs in
                   [((a,b),(c,d)), ((a,c),(b,d)), ((a,d),(b,c))])

    best = 0
    for word in words((), (), 0):
        edges = tuple(sorted(tuple(sorted((word[i-1], v))) for i,v in enumerate(word)))
        best = max(best, completions(edges))
    return best


@lru_cache(None)
def refinement_bound(k):
    if k > 6:
        return 3**(k-6)*refinement_bound(6)
    return max_refinements(k) if k else 1


@lru_cache(None)
def contact_factor(j):
    return sum(Fraction(comb(j,k)*6**k, refinement_bound(k)) for k in range(j+1))


def weight(length, j):
    return contact_factor(j) / 3**length


@lru_cache(None)
def splice_gain(a, b):
    """Share each improvement equally over all r marked vertices."""
    gain = Fraction()
    for x in range(a+1):
        for y in range(b+1):
            r = 1+x+y
            split = 2*refinement_bound(x)*refinement_bound(y)
            extra = Fraction(1, split) - Fraction(1, refinement_bound(r))
            if extra > 0:
                gain += comb(a,x)*comb(b,y)*6**r*extra/r
    return gain


def extra_pressure(masses, counts):
    """Increase the activities along a second interpolation."""
    extra = Counter()
    for (l,a,k,b), n in counts.items():
        extra[l+k,1+a+b] += n*splice_gain(a,b)/3**(l+k)
    edge = pair = Fraction()
    for table in (masses, extra):
        for (length,j), z in table.items():
            edge += z*length/2
            pair += z*(length+4*j)/6
    if not 0 <= pair <= edge:
        raise ValueError('invalid pair mass')
    answer = Fraction()
    scale = 10**24
    for (length,j), z in extra.items():
        bound = edge + (length-1-j)*(edge-pair)
        answer += Fraction(scale*z/(1+bound/length)**length//1,scale)
    return answer


def directed_conflict(src, target, masses, caps, discounts):
    l, j = src
    k, g = target
    adjacent = Fraction(k+4*g, 6)
    single = Fraction(k, 2)
    step = single - adjacent
    # Assign by first shared edge, starting at a degree-two vertex.
    first_hit = single + (l-1-j)*step
    if k < l or (k == l and g != j):
        cover = 0
    elif k == l:
        cover = refinement_bound(g) * caps[target] / masses[target]
    elif k-l < 6 or g <= j:
        cover = 0
    else:
        cover = adjacent
    discount = discounts.get(target, {}).get(l, 0)
    return min(first_hit, l*step + cover - discount)


def halfspace_paths(max_length):
    """Enumerate ordered halfspace trails up to both coordinate swaps."""
    coords, adj = diamond_ball(max_length)
    height = [a+b-c-d for a,b,c,d in coords]
    limit = max_length//2
    width = limit.bit_length()
    mask = (1 << width)-1
    # Packed counters for upward crossings of each height. A path capable
    # of reaching height zero within max_length uses at most 'limit' ups.
    def inc(h,k):
        return 1 << (width*h) if h < k else 0
    moves = []
    for v,row in enumerate(adj):
        options = []
        if not sum(coords[v]) and height[v] >= 0:
            for w,e in row:
                if height[w] < 0:
                    continue
                for u,f in adj[w]:
                    if e != f and height[u] >= 0:
                        delta = inc(height[v],height[w]) + inc(height[w],height[u])
                        options.append((u,w,e,f,delta))
        moves.append(options)
    layers = [[tuple(x for x in options if height[x[0]]<=max_length-l)
               for options in moves] for l in range(2,max_length+1,2)]
    pitch = max_length+2
    bins = [defaultdict(lambda: [0]*(pitch*pitch)) for _ in range(limit+1)]
    # For the last pair of steps, the increment to the packed counts is
    # independent of the edge choice: one level-0 up if at 0, else none.
    last = [tuple((u,w,e,f,bins[limit][u]) for u,w,e,f,_ in row)
            for row in layers[-1]]
    used = bytearray(4*len(coords))
    seen = bytearray(len(coords))
    seen[0] = 1
    @lru_cache(None)
    def code(depth, packed):
        while packed:
            count = packed & mask
            depth -= count
            if count == 1:
                return depth+1
            packed >>= width
        return 0

    def walk(v, depth, repeats, packed):
        if not height[v]:
            bins[depth][v][repeats*pitch+code(depth,packed)] += 1
        if depth == limit-1:
            base = repeats*pitch+code(limit,packed+(height[v]==0))
            for u,w,e,f,out in last[v]:
                if not (used[e] or used[f]):
                    out[base + (seen[w]+seen[u])*pitch] += 1
            return
        for u,w,e,f,delta in layers[depth][v]:
            if used[e] or used[f]:
                continue
            a,b = seen[w],seen[u]
            seen[w] = seen[u] = used[e] = used[f] = 1
            walk(u, depth+1, repeats+a+b, packed+delta)
            seen[w],seen[u] = a,b
            used[e] = used[f] = 0

    result = defaultdict(Counter)
    result[0][(coords[0],0,-1)] = 1
    # The first coordinate used from each pair (0,1), (2,3) may be fixed
    # to 0,2 respectively. Until the first 2, edge simplicity and H>=0
    # force the initial word 0,1,0,1,... . Paths not using 2 or 3 have
    # orbit size two; once both pairs occur, the orbit has size four.
    v = 0
    for depth in range(limit):
        w,e = next((w,e) for w,e in adj[v] if e%4==0)
        seen[w] = used[e] = 1
        if depth+1 < limit:
            z,g = next((z,g) for z,g in adj[w] if g%4==2)
            seen[z] = used[g] = 1
            walk(z, depth+1, 0, depth+1+(1<<width))
            seen[z] = used[g] = 0
        v,f = next((u,f) for u,f in adj[w] if f%4==1)
        seen[v] = used[f] = 1
        a,b,c,d = coords[v]
        far = 0 if depth == 0 else -1
        result[2*depth+2][(a,b,c,d),0,far] += 1
        result[2*depth+2][(b,a,c,d),0,far] += 1

    for depth, entries in enumerate(bins):
        for v, array in entries.items():
            a,b,c,d = coords[v]
            out = result[2*depth]
            for index,count in enumerate(array):
                if count:
                    repeats,key = divmod(index,pitch)
                    far = 2*(key-1) if key else -1
                    for u in ((a,b,c,d),(b,a,c,d),(a,b,d,c),(b,a,d,c)):
                        out[u,repeats,far] += count
    return result


def slab_extensions(max_t, seps):
    """Two crossing legs in a primitive slab. Keys are (t, separation)."""
    transitions = defaultdict(Counter)
    # At depth h=-H the sublattice is known; x0, x2 determine x1, x3.
    for d in range(1, 2 + (max_t-2)//4):
        walks = defaultdict(list)
        vertices = [(1,0,0)]
        edges = set()
        crossing = [0]*(d-1)

        def visit(h, x, y):
            if h == d:
                walks[len(edges)].append((x, y, set(vertices), set(edges), tuple(crossing)))
            if len(edges) + d-h + d-1 > max_t-2:
                return
            sign = 1 if h%2 == 0 else -1
            for direction in range(4):
                k = h + (sign if direction >= 2 else -sign)
                if not 1 <= k <= d:
                    continue
                X = x + (sign if direction == 0 else 0)
                Y = y + (sign if direction == 2 else 0)
                # Name the bond at its shallower endpoint.
                edge = (h,x,y,direction) if h < k else (k,X,Y,direction)
                if edge in edges:
                    continue
                r = min(h,k)-1
                vertices.append((k,X,Y))
                edges.add(edge)
                crossing[r] += 1
                visit(k,X,Y)
                crossing[r] -= 1
                edges.remove(edge)
                vertices.pop()
        visit(1,0,0)

        # Disjoint translated walks have a separation-independent weight.
        # Correct only the finitely many offsets where vertices coincide.
        baseline = Counter()
        changes = defaultdict(Counter)
        for l, first in walks.items():
            for m, second in walks.items():
                t = l + m + 2
                if t > max_t or t < 2+4*(d-1):
                    continue
                for x, y, v, e, p in first:
                    for X, Y, w, f, q in second:
                        if any(a+b < 4 for a,b in zip(p,q)):
                            continue
                        s = t - len(v) - len(w)
                        key = (t,X-x,Y-y,s)
                        baseline[key] += 1
                        bad = {(a-u,b-z) for h,a,b,i in e for k,u,z,j in f
                               if h == k and i == j}
                        hits = Counter((a-u,b-z) for h,a,b in v for k,u,z in w if h == k)
                        for sep, extra in hits.items():
                            changes[sep][key] -= 1
                            if sep not in bad:
                                changes[sep][t,X-x,Y-y,s+extra] += 1
        for a,b in seps:
            tab = baseline.copy()
            tab.update(changes.get((a,b), {}))
            for (t, dx, dy, s), count in tab.items():
                if count:
                    A, B = a+dx, b+dy
                    if d%2:
                        A, B = -B, -A
                    transitions[t,(a,b)][A,B,s] += count
    return transitions


def slab_census(paths, max_t=12):
    """First cut whose upper length exceeds M, requiring lower length <= M."""
    M = max(paths)
    caps = defaultdict(Counter)
    for k, data in paths.items():
        if k + max_t <= M:
            continue
        for ((a,b,c,d), j, far), count in data.items():
            caps[a,c][k,j] += count

    # Separation of the entrances to the slab after taking one step down.
    entrances = defaultdict(Counter)
    for (a,c), data in caps.items():
        for delta, mult in ((-1,1),(0,2),(1,1)):
            if (a,c,delta) == (0,0,0):
                continue  # would reuse the same upper crossing bond
            for key, count in data.items():
                entrances[a,c+delta][key] += mult*count

    result = Counter()
    for (t,sep), entries in slab_extensions(max_t, entrances).items():
        for (A,B,s), count in entries.items():
            # Match the bottom of the slab to the lower cap.
            ends = [(-A,1-B)]
            if A or B:
                ends.append((-A,-B))
            for v in ends:
                for (k,j), upper in entrances[sep].items():
                    if k + t <= M:
                        continue
                    for (l,h), lower in caps.get(v,{}).items():
                        if l + t > M:
                            result[k+t+l+2,j,s,h] += upper*count*lower
    return result


def balanced_cuts(paths):
    """Nearest cut to equal lengths, preferring the shorter lower cap on ties."""
    d=Counter()
    for n in paths:
        for k in paths:
            low=defaultdict(Counter)
            for (u,j,f),v in paths[n].items():
                if f<k:
                    low[u][j]+=v
            up=Counter()
            for (u,j,f),v in paths[k].items():
                if f<=n:
                    up[u,j]+=v
            for ((a,b,c,g),j),v in up.items():
                for u in [(-a,-b,1-c,-1-g)]+([(-a,-b,-c,-g)] if any([a,b,c,g]) else []):
                    for h,x in low.get(u,{}).items():
                        d[n+k+2,j,h]+=v*x
    return d


def tour_masses(density, split_counts):
    masses = {key: n*weight(*key) for key,n in density.items()}
    caps = {key: weight(*key) for key in masses}
    short_check = Counter()
    for (length,j,k), number in split_counts.items():
        key = length,j+k
        if length<=LIMIT:
            short_check[key] += number
            continue
        activity = contact_factor(j)*contact_factor(k)/3**length
        masses[key] = masses.get(key,0) + number*activity
        caps[key] = max(caps.get(key,0),activity)
    if any(n>density.get(key,0) for key,n in short_check.items()):
        raise ValueError('cut census exceeds full census')
    return masses, caps


def multiscale_pressure(masses, caps, exact, discounts, pieces=128):
    """Insert one length at a time. Account for incompatible neighbors
    by telescoping the clique deletions in both orders."""
    scale = 10**20
    def floor(q):
        return Fraction((scale*q)//1,scale)

    classes = sorted(masses)
    A = sum(masses[i]*Fraction(i[0],2) for i in classes)
    B = sum(masses[i]*Fraction(i[0]+4*i[1],6) for i in classes)
    if not 0 < B < A:
        raise ArithmeticError("edge and pair masses")
    # Uniform inverse clique-product bound for a length K.
    free = {K:floor(1/((1+A)*(1+A-B)**(K-1))) for K,j in classes}
    U = {(i,j):directed_conflict(i,j,masses,caps,discounts) for i in classes for j in classes}
    M = {(i,j):exact.get((i,j),min(U[i,j],U[j,i])) for i in classes for j in classes}
    # For a fixed h and an edge of h, the mass of q meeting h away
    # from that edge is at least A_q-B_q. Improve this when the
    # average of W_h(q) is known from the exact overlap calculation.
    corrections = defaultdict(list)
    for (h,q), avg in exact.items():
        short = Fraction(q[0]-2*q[1],3)
        more = U[h,q] - Fraction(q[0],2) - short
        loss = U[h,q] - avg
        if min(more,loss) < 0:
            raise ArithmeticError("intersection bounds")
        corrections[h].append((q,more,loss))
    earlier = []
    by_length = defaultdict(list)
    for i in classes:
        by_length[i[0]].append(i)
    pressure = Fraction(0)
    active = Fraction(0)
    for L, current in sorted(by_length.items()):
        active_now = sum(masses[q]*free[L]*Fraction(L-2*q[1],3) for q in current)
        live = earlier+current
        for i in current:
            # C0 + C1*u - C2*u^2 bounds the effective mean conflict.
            C = [Fraction(0)]*3
            for h in live:
                k = int(h[0]==L)
                mh = M[i,h]
                C[k] += masses[h]*mh
                away = [mh*active, mh*active_now]
                for q,more,loss in corrections[h]:
                    if q[0] > L:
                        continue
                    extra = mh*more - U[h,i]*loss
                    if extra>0:
                        away[int(q[0]==L)] += masses[q]*free[q[0]]*extra
                factor = masses[h]/(2*(1+(h[0]-1)*(A-B)))
                if (h[0]-1)*(A-B) >= 2:
                    raise ArithmeticError("replacement coefficient")
                C[k] -= factor*away[0]
                C[k+1] -= factor*away[1]

            # Upper round C. On each subinterval Jensen uses the
            # exact mean of the resulting quadratic.
            a,b,c = [-((-scale*v)//1) for v in C]
            den = 6*pieces**2*scale
            top = scale*(L*den)**L
            acc = 0
            for s in range(pieces):
                value = a*6*pieces**2 + b*3*pieces*(2*s+1) + 2*c*(3*s*s+3*s+1)
                if value < 0:
                    raise ArithmeticError("negative upper bound")
                acc += top//(L*den+value)**L
            pressure += masses[i]*Fraction(acc,scale*pieces)
        earlier.extend(current)
        active += active_now
    return pressure



def finish(density, overlaps, discounts, splices, paths, slabs):
    masses, caps = tour_masses(density, balanced_cuts(paths))
    for (L,j,s,h), number in slabs.items():
        if number <= 0 or not LIMIT < L <= 62:
            raise ArithmeticError("bad slab count")
        key = (L,j+s+h)
        z = contact_factor(j)*contact_factor(s)*contact_factor(h)/3**L
        masses[key] = masses.get(key,0) + number*z
        caps[key] = max(caps.get(key,0),z)
    pressure = multiscale_pressure(masses, caps, overlaps, discounts)
    pressure += extra_pressure(masses, splices)
    if pressure <= 0:
        raise ArithmeticError("positive pressure expected")
    lower = Fraction(3,2)*sum(pressure**k/factorial(k) for k in range(9))
    scale = 10**12
    a = (scale*lower)//1
    # The upper endpoint is the Chen-Ran bound cited in the problem.
    print(json.dumps({"interval":[f"{a//scale}.{a%scale:012d}","1.52769873835"]}))


def main():
    coords, adj = diamond_ball(LIMIT//2)
    density = trail_census(coords, adj)
    overlaps, discounts, splices = short_conflicts(coords, adj, density)
    print("overlap entries",len(overlaps),flush=True)
    paths = halfspace_paths(22)
    slabs = slab_census(paths,16)
    print("new slab classes",len(slabs),flush=True)
    finish(density, overlaps, discounts, splices, paths, slabs)


if __name__ == "__main__":
    main()
