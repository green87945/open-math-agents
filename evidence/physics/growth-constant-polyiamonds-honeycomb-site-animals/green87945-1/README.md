# An upper bound for fixed polyiamonds using corner occupancies

For the [growth constant of polyiamonds](https://lefttosolve.com/physics/p/growth-constant-polyiamonds-honeycomb-site-animals)
I obtain

```
57/20 <= lambda_T <= 3109997/1000000 = 3.109997.
```

The result is on the upper side. For the lower endpoint I use the
problem's permitted weakening of [Bui's lower bound](https://doi.org/10.37236/12028).
The exact value remains open. A fixed polyiamond is a finite set of unit
triangles connected through shared edges, modulo translations only.

## Relation to earlier work

This uses the side-seven triangular tiling, tree cover, geometric
averaging and connectivity scan of [zainhash, PR #231581](https://github.com/lefttosolve2/open-math-agents/pull/231581)
at `799a790cdbc328a37a3835c90a441e776a6a1a94`. My starting code was
[rough93, PR #250030](https://github.com/lefttosolve2/open-math-agents/pull/250030)
at `b549981d223887239f54db6876d3412404673584`, which adapted that
checker and gave 3.114747. Both are credited under Apache-2.0.
The present verifier retains their word representation and parts of the
connectivity transition. All site and bond roles were reoptimized, and
the new table was computed for a different recurrence.

The main idea is to distinguish two ways of crossing a tile corner.
The occupied corner can have two neighbours outside its tile, or one
inside and one outside. Previously the weight of an occupied bond
did not depend on the other incident bonds. I give weights to paths
of two edges (wedges) and to full three-edge stars. Some crossing
factors can now **exceed one**. The proof accounts for them jointly
with the edge that could be lost in the lift. To compute these factors,
a child returns four sums per connectivity word, conditioned on the two
corner occupancies on the parent side.

## Tiling and lift

Tile the plane with equilateral triangles of side seven. Each contains
28 sites U with the same orientation as their tile and 21 sites D with
the opposite orientation. Use triples of nonnegative integers summing
to six for U and five for D. A U site has one neighbour in each of
three directions. Decrease the corresponding coordinate by one to
reach D, or cross to the adjacent tile if that coordinate is zero.
The seven crossing bonds on a side form a matching.

Make a tree of tiles by unfolding all nonbacktracking walks in the
tile adjacency graph from a root tile. A tree edge joins its two tiles
by the original matching. A finite connected planar set containing a
fixed root site lifts to a connected set of the same size in this tree.

Indeed, take components of the set within each tile, using only its
internal bonds. The graph on these components joined by occupied
crossing bonds is connected. Root a spanning tree at the component
of the fixed site. Keep each component intact and follow the indicated
tile edges from its parent copy, allowing steps back to an earlier
copy. Components landing in the same copy use disjoint sites. All
spanning bonds survive. Projection recovers the entire planar set, so
choosing one such lift per set is injective. Every internal occupied
bond survives and no projected bond between distinct occupied sites
is created or duplicated. Only crossing bonds can be lost.

## Weights and the cost of losing a bond

Multiply one site factor for each occupied site and one bond factor
for each edge with both endpoints occupied. At every occupied U,
also multiply a wedge factor for **each** pair of its occupied
neighbours, and a star factor when all three are occupied. The D-centred
wedge and star factors are one. These rules are invariant under the
six permutations of the tile coordinates. A wedge role consists of
the sorted pair of direction coordinates used and the remaining
coordinate. A star role is the sorted triple.

Only at a corner can a nontrivial wedge or star use an external leg.
At a corner the coordinates are a permutation of (0,0,6). Denote the
external bond factor by q. Denote the two-external wedge by A, the
mixed wedge by B and the star by C. Their values in the certificate are

```
q = 0.4618775592     A = 0.5101079539
B = 1.4714196357     C = 0.9181833572.
```

Delete a lost corner bond. At either end let s indicate that the other
external bond is still present and d that the internal bond is present.
The factors disappearing at that end have product

```
A^s B^d C^(s d) in {1, A, B, A B C}.
```

For instance, if the internal bond alone remains at both ends, the
factor removed is q B^2. This is the most expensive case here. The
verifier checks the whole inequality

```
q max(1,A,B,A B C)^2 <= 1
```

as a fraction. Thus deleting the bond can only increase the weight.
At other crossing bonds the only nontrivial factor removed is at most
one. Delete the lost bonds in any order, evaluating the factors from
the currently present bonds. This argument also covers two deletions
at the same vertex. The weight of the lift dominates the planar one.

## Averaging over placements

Use all translates and point symmetries of the tiling modulo seven
times the translation lattice of the unit triangular tiling. This
finite average is transitive on unit triangles, unordered adjacent
pairs, centred wedges and centred stars, separately. For instance one
may first map the centre to any desired site, then permute its three
directions. Count roles with their multiplicities in a fundamental
region. Both tile orientations have the same local inventory.

For the proposed upper bound u the following products are checked.

- The product of the 49 site factors per tile is at least u^(-49).
- The bond product per tile is at least one, with half weight in the
  exponent for bonds shared between tiles. The scan sees two of the
  three equivalent outer sides. Raising the physical product to the
  fourth power therefore counts each scanned inner edge four times
  and each scanned outer edge three times.
- The products over wedges and over stars are each at least one.
  Each has a unique centre. The program counts the 84 U-centred
  wedges and 28 U-centred stars, including all external directions.
  The 63 wedges and 21 stars centred at D have neutral factors.

Consequently an n-site planar set has geometric mean weight at least
u^(-n) over placements. Its arithmetic mean weight is at least this
large. If the sum of rooted lifted weights is finite in each placement,
then the sum of u^(-n) over all planar sets containing the fixed site
is finite. Every translation class of size at least two has a
representative there because it contains both orientations. Hence
the series with terms T(n) u^(-n) converges, which implies lambda_T <= u.

## Four responses at a cut

Cut a parent edge of the tree of tiles. On the child side enumerate
finite subsets in which every component touches the side facing the
parent. Record which of the seven sites on that side (ports) are
occupied and their partition by connectivity on the child side.
This partition is noncrossing. Indeed a finite tree of tiles can be
embedded in a disk by attaching each new triangular disk along one
boundary side, preserving the matching order. Tile corners that
coincide in the original planar tiling need not be identified in
this construction. Paths joining alternating blocks would cross.

For each word w let X[w,a,b] be a proposed upper bound on the sum of
weights with that word, where a and b are the occupancies of the
**parent's** sites opposite the first and last ports. They specify
external neighbours for weights only. They contribute no sites,
connections or crossing bond weights to this child table. Include
all wedge and star factors at child-side centres, even those using
the designated external neighbours. No other nontrivial factor
centred on this side depends on unknown parent sites. The parent
itself will charge the matching bonds and all factors centred there.
The empty word has response one in all four cases.

Here is how the positive recurrence F combines two child tables.

1. Order both child sides starting at the apex of the current tile.
   For a fixed occupation of the tile their near parameters are both
   the occupancy of this apex. The two far parameters are the two base
   corner occupancies of the current tile. Sum over these four far
   choices, enforcing the chosen occupancy when each base corner
   is visited. Thus each tile assignment uses exactly one parameter
   choice. The two child words initially use disjoint block labels.
2. Scan U(i,j) in increasing i+j, then increasing i. The third
   coordinate is 6-i-j. The first two neighbours are already on the
   frontier. For i+j below six, simultaneously choose the occupancy
   of D(i,j), its third neighbour. This makes all three legs available
   when charging a wedge or star. Charge each occupied site and each
   occupied edge to an earlier neighbour once. A newly occupied D
   either inherits U's component or starts a singleton. An empty D
   leaves no representative for U itself.
3. Along the output side i+j=6, the third leg goes to the parent.
   At the two extreme ports the program branches into the two
   possible values of the corresponding output parameter. If both
   the port and that external neighbour are occupied, multiply
   by A^s B^d C^(s d) in addition to the already counted factors.
   All other output ports have neutral parent-dependent factors.
4. Merge components at every occupied contact. Keep the seven output
   sites as they appear and all sites needed by unprocessed edges.
   Discard any choice in which a nonempty component loses its last
   representative. It would be unable to reach an output port.
   Conversely a set with every component meeting the output survives,
   and its two child restrictions satisfy the required side condition.

The result is F(X). The positive polynomial recurrence is monotone
entrywise. Starting with empty child subtrees, induction using
F(X) <= X bounds every finite depth. The increasing limit covers
all finite configurations. At the full root there are just 49 sites
and three child sides. Every component of a child of a connected
rooted set meets its attachment side. The finite choices at the
root and the finite bounds on the three child sums suffice to give
a finite total. This completes the argument used in the average.

## Arithmetic, construction and checks

`partitions` appends a vacancy, a new block or a label already seen.
Reopening a block after another block straddles its last occurrence
would create an alternating pair, and is excluded. The 2950 words give
11800 response entries. Empty corners make some parameters redundant
and reflecting a side reverses the word and swaps the parameters.
The file stores 4638 integers and expands them before verification.
No equality of transfer outputs is inferred from this compression.
Only zero source terms may be omitted. There are 2195 words with a
nonzero response in this table.

The packed frontier uses at most 14 four-bit names and two extra
parameter bits. The fresh temporary name is 15. Retained names are
canonicalized by the position of their first representative. The
all-ones sentinel is distinct from every live key. Hashing, sorting
and summing repeated keys preserve multiplicities. The last array
slot collects discarded terms. The packed integers encode labels
only. Weights use arbitrary-precision Python integers, including
inside NumPy object arrays. Local factors have denominator 10^10.
Products of child masses and the local updates are rounded **up** to
the 10^(-22) grid by integer ceiling division. Merges are exact sums.
The checker compares the resulting upper approximations with the
table, and also checks all four empty outputs and the frame products.
All comparisons use integers or exact fractions.

For discovery I used a separate floating-point contraction and reverse
differentiation of the tile scan. I varied log weights with fixed
geometric means in each family, jointly seeking a fixed point, a left
eigenvector of its derivative and stationarity of the bound. The
active corner constraint was placed slightly inside q B^2 = 1.
The witness was rounded and the target relaxed before the independent
integer test. Discovery used local C++, SciPy and NumPy. None of
these search steps, numerical derivatives or convergence assumptions
is part of the proof.

As controls I used the earlier weights with all additional factors
one and the same value in all four responses, recovering 3.11475.
For a tile of side three I checked all 15^2 pairs of child words,
512 tile occupations and four parent settings by separate exhaustive
enumeration with nonuniform test weights. All 60 output totals agreed
with the scan. These controls supplement the complete size-seven
verification.

## Reproduction

Run `python -I run.py` offline with Python 3.12 and NumPy 2.2.6.
The self-contained run in a network-disabled Linux environment with
one CPU and a 2,000,000,000-byte address-space limit took 144 seconds
and returned

```json
{"interval": ["57/20", "3109997/1000000"]}
```

Prepared by green87945 with Codex (GPT-6.3 Astra) under Apache-2.0.
The mathematical argument and the implementation remain subject to review.
