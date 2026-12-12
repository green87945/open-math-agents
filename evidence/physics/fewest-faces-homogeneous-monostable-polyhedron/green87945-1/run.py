"""A diameter obstruction for homogeneous monostability and a 14-face witness."""
from fractions import Fraction as F
from itertools import combinations
import json

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def edge(i, parent):
    # Each form is a dot product of two sparse linear combinations of vectors.
    return [(i, 1)], [(i, 1), (parent, -1)]


def exclude(n, forms, weights):
    """Check that the weighted sum of the nonpositive forms is definite."""
    assert len(forms) == len(weights)
    M = [[0] * n for _ in range(n)]
    for (left, right), t in zip(forms, weights):
        assert type(t) is int and t >= 0
        for i, a in left:
            for j, b in right:
                M[i][j] += t*a*b
                M[j][i] += t*a*b
    # Positive pivots in exact symmetric elimination (scaled Schur complements).
    while M:
        p = M[0][0]
        assert p > 0
        M = [[p*x - row[0]*y for x, y in zip(row[1:], M[0][1:])]
             for row in M[1:]]
    return 1


def visit(depth, n, forms, proof):
    if type(proof[0]) is int:
        return exclude(n, forms, proof)
    direction, cases = proof
    assert len(direction) == len(cases) == len(depth)
    assert all(type(c) is int for c in direction)
    leaves = 0
    for s, case in enumerate(cases):
        # A minimizer comes from one of these groups. Use fresh variables
        # for its branch, even if two actual branches share some vertices.
        extra = []
        b = s
        for k in range(n, n + depth[s]):
            extra.append(edge(k, b))
            b = k
        for i in range(len(depth)):
            extra.append((list(enumerate(direction)), [(b, 3), (i, 1)]))
        leaves += visit(depth, n + depth[s], forms + extra, case)
    return leaves


def lower():
    chain = [edge(i, i-1) for i in range(1, 4)]
    short = visit([0, 1, 2, 2], 4, chain, SHORT)
    assert len(PATHS) == 4
    long = []
    for root, proof in enumerate(PATHS):
        edges = [edge(i, i+1 if i < root else i-1) for i in range(7) if i != root]
        long.append(visit([0]*7, 7, edges, proof))
    assert short == 7 and long == [19, 13, 7, 7]
    print("Verified definite matrices:", short, long)
    return 8


# Each fork lists [direction, children in order]. Leaves give multipliers
# for all forms in order of creation, with the initial edges first.
SHORT = [[1, 0, 1, 0], [
    [252665613, 410446903, 252665613, 0, 0, 84221871, 0],
    [194291991, 164748095, 62222121, 516515671, 62222121, 0, 0, 0],
    [75139809, 146474469, 16070909, 219577640, 487148899, 55588274, 0, 0, 0],
    [[0, 0, 1, 0], [
        [68518252, 133797055, 216595931, 265421092, 272297139, 30914821, 0, 0, 0, 0, 0, 12455711, 0],
        [42920790, 110275291, 186736299, 214028162, 311611328, 33750422, 0, 0, 0, 59198887, 0, 0, 41478822, 0],
        [6976195, 17503496, 105085805, 144096680, 139523733, 13400785, 0, 0, 0, 140663822, 356963472, 0, 0, 75786012, 0],
        [17658549, 29826530, 152035994, 116753152, 130915361, 15787034, 0, 0, 0, 171417402, 293781834, 0, 0, 71824144, 0],
    ]],
]]

PATHS = [
    [[1, 0, 0, 1, 0, 0, 0], [
        [166666667, 166666667, 111111111, 166666667, 166666667, 166666667, 0, 0, 0, 55555556, 0, 0, 0],
        [268711979, 156493232, 265271457, 83928081, 115239930, 55177661, 55177661, 0, 0, 0, 0, 0, 0],
        [123972795, 278679310, 232941096, 147585964, 121508495, 47656170, 47656170, 0, 0, 0, 0, 0, 0],
        [101906787, 185758824, 444553721, 75394375, 51123734, 23926320, 117336239, 0, 0, 0, 0, 0, 0],
        [73905944, 140537217, 220828499, 466410794, 14405380, 6480504, 77431662, 0, 0, 0, 0, 0, 0],
        [[-65, 2, 190, 142, 332, -500, -1], [
            [68257718, 135052314, 218002784, 276930088, 248967285, 535405, 52224370, 0, 0, 0, 0, 0, 0, 0, 0, 30036, 0, 0, 0, 0],
            [41752966, 115236756, 339135244, 183314473, 260859385, 12915139, 46703786, 0, 0, 0, 0, 0, 0, 0, 0, 0, 82250, 0, 0, 0],
            [28157953, 19629119, 176545823, 417761960, 284107896, 28157953, 45477158, 0, 0, 0, 0, 0, 0, 0, 0, 0, 162139, 0, 0, 0],
            [29461312, 0, 181878924, 370577543, 358948401, 29461312, 29461312, 0, 0, 0, 0, 0, 0, 0, 0, 155060, 0, 56135, 0, 0],
            [33184300, 12201205, 143215200, 462581876, 282255649, 33184300, 33184300, 0, 0, 0, 0, 0, 0, 0, 0, 193169, 0, 0, 0, 0],
            [20627512, 12152088, 131310058, 202754666, 591742668, 20627512, 20627512, 0, 0, 0, 0, 0, 0, 0, 0, 157985, 0, 0, 0, 0],
            [10993008, 14337188, 109900702, 177814877, 318933298, 357619837, 10233882, 0, 0, 0, 0, 0, 0, 0, 0, 167207, 0, 0, 0, 0],
        ]],
        [[-29, -14, 143, 249, 500, -249, -500], [
            [65829225, 149002704, 248501631, 199703269, 70256297, 218608621, 48050127, 0, 0, 0, 0, 0, 0, 0, 0, 48126, 0, 0, 0, 0],
            [33051375, 95359451, 140328279, 265872294, 212991362, 199877450, 52487306, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32483, 0, 0, 0],
            [31834858, 58373693, 100142641, 236782179, 225303487, 311761365, 35734536, 0, 0, 0, 0, 0, 0, 0, 0, 0, 67241, 0, 0, 0],
            [24729656, 58123224, 180436747, 179835052, 355803701, 162239542, 38758165, 0, 0, 0, 0, 0, 0, 0, 24390, 44470, 0, 5055, 0, 0],
            [9935060, 14196312, 68007329, 199874842, 393997964, 273327903, 40521659, 0, 0, 0, 0, 0, 0, 50738, 0, 88193, 0, 0, 0, 0],
            [11092648, 3891053, 75683784, 210123717, 497689835, 190556804, 10834889, 0, 0, 0, 0, 0, 0, 0, 18411, 108858, 0, 0, 0, 0],
            [5213345, 906325, 90714723, 145751664, 315692548, 435481062, 6122383, 0, 0, 0, 0, 0, 0, 0, 0, 117950, 0, 0, 0, 0],
        ]],
    ]],
    [[0, 1, 1, 0, 0, 0, 0], [
        [193204596, 151390617, 174552955, 255842850, 114357040, 55325971, 0, 55325971, 0, 0, 0, 0, 0],
        [166666667, 111111111, 166666667, 166666667, 166666667, 166666667, 0, 0, 55555556, 0, 0, 0, 0],
        [59685016, 186920655, 161604003, 288355071, 59685016, 59685016, 0, 184065224, 0, 0, 0, 0, 0],
        [44039081, 131952947, 504571191, 132443849, 98914771, 44039081, 0, 44039081, 0, 0, 0, 0, 0],
        [26034358, 92759432, 198460086, 550993300, 52596442, 26034358, 0, 53122023, 0, 0, 0, 0, 0],
        [4695179, 82247322, 170884736, 236946149, 461155416, 4695179, 0, 39376020, 0, 0, 0, 0, 0],
        [[-9, -11, 255, 81, 500, -217, -500], [
            [48084392, 72135046, 147269625, 181124050, 213370414, 309563854, 0, 28410478, 0, 0, 0, 0, 0, 0, 0, 42141, 0, 0, 0, 0],
            [30068939, 162613322, 280505337, 236735997, 84566867, 126302354, 0, 79095637, 0, 0, 0, 0, 0, 0, 0, 111547, 0, 0, 0, 0],
            [35243690, 52717782, 263068743, 226417140, 267473190, 118117862, 0, 36818434, 0, 0, 0, 0, 0, 0, 143159, 0, 0, 0, 0, 0],
            [25466046, 108422582, 260962083, 338278042, 112845140, 126834558, 0, 27047758, 0, 0, 0, 0, 0, 0, 143792, 0, 0, 0, 0, 0],
            [19110193, 83389292, 210118407, 348472291, 151653597, 166229688, 0, 20866838, 0, 0, 0, 0, 0, 0, 159695, 0, 0, 0, 0, 0],
            [7897297, 5433999, 115736019, 202795120, 435549450, 217042349, 0, 15439199, 0, 0, 0, 0, 0, 0, 0, 106567, 0, 0, 0, 0],
            [2123824, 1738969, 112705682, 140896143, 336684095, 403604430, 0, 2123824, 0, 0, 0, 0, 0, 0, 0, 123034, 0, 0, 0, 0],
        ]],
    ]],
    [[-4, 3, 65, 40, 28, 12, -43], [
        [438236394, 172548307, 112289938, 110187272, 47671596, 118021421, 0, 0, 1045073, 0, 0, 0, 0],
        [55017100, 220505242, 172434832, 241643737, 108885822, 200666849, 0, 0, 846417, 0, 0, 0, 0],
        [138807659, 158967954, 236962269, 118876303, 206866323, 138807659, 0, 0, 0, 0, 711834, 0, 0],
        [128909241, 204481420, 207745460, 150070698, 177900720, 128909241, 0, 0, 1983219, 0, 0, 0, 0],
        [34330699, 34330699, 106927255, 617612664, 75110679, 129684399, 0, 0, 2003604, 0, 0, 0, 0],
        [19711726, 19711726, 96979669, 316199875, 510341049, 35619537, 0, 0, 1436418, 0, 0, 0, 0],
        [5445436, 19669994, 97230187, 147517771, 305671981, 423796716, 0, 0, 667914, 0, 0, 0, 0],
    ]],
    [[-4, 3, 18, 85, 13, 6, -21], [
        [503384166, 290088238, 133687084, 32573093, 31019537, 8311337, 0, 0, 0, 936545, 0, 0, 0],
        [36098378, 612035195, 210089952, 68184836, 36098378, 36098378, 0, 0, 0, 1394883, 0, 0, 0],
        [129287200, 134125039, 278459540, 129287200, 198032795, 129287200, 0, 0, 0, 1521026, 0, 0, 0],
        [115305040, 195506829, 225696110, 202232082, 145502721, 115305040, 0, 0, 452177, 0, 0, 0, 0],
        [128981407, 142051754, 128981407, 274966831, 194519766, 128981407, 0, 0, 0, 1517428, 0, 0, 0],
        [35044728, 79293608, 83079856, 210454145, 555752829, 35044728, 0, 0, 0, 1330106, 0, 0, 0],
        [14107392, 25949378, 19104068, 135584511, 334673144, 469619247, 0, 0, 0, 962259, 0, 0, 0],
    ]],
]


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def cross(u, v):
    return tuple(u[i-2]*v[i-1] - u[i-1]*v[i-2] for i in range(3))


def combine(c, vectors):
    return tuple(dot(c, row) for row in zip(*vectors))


def det(a, b, c):
    return dot(a, cross(b, c))


def vertices(N, H):
    assert len(N) == len(H) == 14 and min(H) > 0
    # A strictly positive dependence of four spanning normals bounds P.
    for ns in combinations(N, 4):
        w = [(-1)**i * det(*(ns[:i] + ns[i+1:])) for i in range(4)]
        if min(w) > 0 or max(w) < 0:
            break
    else:
        raise ValueError("No bounding simplex found")
    V = {}
    for I in combinations(range(len(N)), 3):
        a, b, c = [N[i] for i in I]
        D = det(a, b, c)
        if not D:
            continue
        v = combine([F(H[i], D) for i in I], [cross(b,c), cross(c,a), cross(a,b)])
        slack = [h - dot(n, v) for h, n in zip(H, N)]
        if min(slack) >= 0:
            assert slack.count(0) == 3
            V[frozenset(I)] = v
    assert len(V) == 24
    return V


def centroid(N, V):
    mass, moment = 0, (0, 0, 0)
    for i in range(len(N)):
        face = [u for u in V if i in u]
        assert len(face) >= 3
        m = combine([F(1, len(face))]*len(face), [V[u] for u in face])
        count = 0
        for u, v in combinations(face, 2):
            if len(u & v) != 2:
                continue
            count += 1
            # Tetrahedron (origin, m, V[u], V[v]).
            vol = abs(det(m, V[u], V[v]))
            assert vol > 0
            mass += vol
            moment = combine([1, vol, vol, vol], [moment, m, V[u], V[v]])
        assert count == len(face)
    return tuple(x/(4*mass) for x in moment)


def margin_squared(N, H, expected):
    V = vertices(N, H)
    G = centroid(N, V)
    R2 = max(dot(u, u) for u in (combine([1, -1], [v, G]) for v in V.values()))
    stable, bounds = [], []
    for i, n in enumerate(N):
        assert H[i] > dot(n, G)
        p = combine([1, (H[i]-dot(n, G))/dot(n, n)], [G, n])
        tests = []
        for j, b in enumerate(N):
            if i == j:
                continue
            z = H[j] - dot(b, p)
            t = combine([1, F(-dot(n, b), dot(n, n))], [b, n])
            B = dot(t, t)
            if B:
                tests.append((z*z/B, z, j, t))
            else:
                assert z > 0
        outside = [r for r in tests if r[1] < 0]
        if not outside:
            assert all(r[1] > 0 for r in tests)
            stable.append(i+1)
        m, z, j, t = max(outside) if outside else min(tests)
        shift = combine([z/dot(t, t)], [t])
        q = combine([1, 1], [p, shift])
        bounds.append((m/R2, i, j, q, shift))
    assert stable == [expected]
    # Show the minimum lower bound is sharp by reaching an actual edge.
    value, i, j, q, shift = min(bounds)
    for k, b in enumerate(N):
        assert dot(b, combine([1, 1], [G, shift])) < H[k]
        if k in (i, j):
            assert dot(b, q) == H[k]
        else:
            assert dot(b, q) < H[k]
    print("Stable face:", expected, "limiting projection and blocker:", i+1, j+1)
    return value


# Reshetov, Appendix A. The right sides are the squared normal lengths.
ORIGINAL = [
    (19, 70, -410),
    (0, 289, -186),
    (-26, -389, -2),
    (-6, 207, -331),
    (13, -329, 101),
    (1, -167, 233),
    (-5, -263, 181),
    (0, -73, 253),
    (-27, -85, -443),
    (0, 107, 201),
    (0, 181, 103),
    (0, 287, -27),
    (32, -394, -134),
    (0, 18, 244),
]

# New witness with common right side 10**7.
NEW = [
    (438216, 19484596, -1176459),
    (181754, 14731504, 7697972),
    (-1376, 9598392, 11794280),
    (-135515, 4446415, 13445819),
    (-340470, -469455, 13224957),
    (79592, -4740740, 11407746),
    (-944097, -7880347, 8243457),
    (463012, -9505058, 4901160),
    (464405, 13371232, -9550008),
    (405130, 7449182, -12898317),
    (284829, 1817876, -13603840),
    (-105511, -3198709, -12247342),
    (584409, -7052276, -9205710),
    (-823827, -9075881, -5764859),
]


def upper():
    old = margin_squared(ORIGINAL, [dot(n, n) for n in ORIGINAL], 11)
    new = margin_squared(NEW, [10**7]*len(NEW), 1)
    assert F(2146, 10**8)**2 < old < F(2147, 10**8)**2
    assert F(29977, 10**8)**2 < new < F(29978, 10**8)**2
    assert F(1396, 100)**2 * old < new < F(1397, 100)**2 * old
    return len(NEW)


if __name__ == "__main__":
    print(json.dumps({"interval": [str(lower()), str(upper())]}))
