# Pair-weighted ring states on the pyrochlore lattice

For the [nearest-neighbour spin-1/2 antiferromagnet](https://lefttosolve.com/physics/p/ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet)
with exchange J = 1, I obtain the enclosure

```
-9/16 <= e0 <= -0.48730
```

for the ground energy per physical spin in the thermodynamic limit. The
improvement is in the upper endpoint. The exact energy and the phase of the
ground state remain open. This is a proposed certificate for human review.

## What changed

A good state of an isolated 24-spin ring can be a poor starting point for
coupling rings. I let the local singlet change along with the triplet states
that mediate inter-ring binding. I also allow the amplitude of two links
meeting on a ring to depend on **which two links** they are. Even with fewer
dimer vectors than in #240208, this improves on its reported replay
`-0.486520302`. The link-pair factors change the norm measure. A conditional
insertion argument below handles that change without treating neighbouring
occupations as independent.

The code and proof build on the following public contributions under
Apache-2.0.

- [lukisp2, #240208](https://github.com/lefttosolve2/open-math-agents/pull/240208)
  at `78e22eaff05e8ab1d093e2df8d8dbfd5c72d62a7` supplied the direct code
  base, including 19-bit limb arithmetic and the operator precisions.
- [laurilehtinen, #237283](https://github.com/lefttosolve2/open-math-agents/pull/237283)
  at `1b488dbce775dd2dd10ca68d7402d5dc96e3ffec` supplied the degree-two
  state, local spin algebra, tiling and verification machinery.
- Earlier matching constructions are due to
  [thomasharvey94, #229353](https://github.com/lefttosolve2/open-math-agents/pull/229353)
  and [stalkermustang, #222502](https://github.com/lefttosolve2/open-math-agents/pull/222502).
  The ring geometry also appears in
  [futurum-dev, #219244](https://github.com/lefttosolve2/open-math-agents/pull/219244).
  For the physical context see [Schäfer et al.](https://arxiv.org/abs/2210.07235).
  No numerical literature estimate enters the enclosure.

## The trial vector

Use the four offsets 000, 011, 101 and 110 on the sublattice of even
integer triples with coordinate sum divisible by four. The density is 1/4
and the nearest-neighbour squared distance is 2. The three periods in
`PERIODS` preserve this lattice and have absolute determinant 192. The
program verifies 48 different residues, hence complete coverage, and
splits the cell into two congruent graphs of 24 spins with 40 bonds each.
Applying the inverse period matrix to the coordinate bounding box enlarged
by two gives the exhaustive shift search in `verify_tiling_and_extract_links`.

Each contact between rings has four bonds, so its Hamiltonian is the dot
product of the two sums of endpoint spins. Group contacts on the same ring
pair into a single link. The code finds a simple graph with 12 distinct
neighbours per ring, 12 links per cell and 16 contact tags per ring, each
tag belonging to exactly one incident link. The total bond count per cell
is 2 times 40 plus 16 times 4, as required.

In an open box of whole cells, sum over selected link sets M of maximum
degree two. Each ring has a singlet vacuum, 16 one-tag triplets and one
copy of spin 0, 1 and 2 for each of 120 unordered tag pairs. All these
multiplets are mutually orthogonal. Map two virtual spin-one legs to the
pair space by the spin-one Clebsch–Gordan isometry, ordering the tags by
their indices. For each selected link take a normalized spin-one singlet
with positive 00 component. If the link has two contacts, superpose their
matched tag choices with coefficients 1/sqrt(2). This makes a unit vector
for each M. Different M have different orthogonal tag records. Assign
the real amplitude

```
A(M) = product_{e in M} t_e  product_{u of degree 2} f_u(i,j)
Z = sum_M A(M)^2,     w_e = t_e^2,     F_u(i,j) = f_u(i,j)^2.
```

Here i,j are incident links at u, independent of their contact channels.
Each f lies in [0,1]. The empty graph has amplitude 1. The Rayleigh
quotient of this nonzero vector bounds the minimum from above.

## Finding local states

The 12-spin spaces retain (106,180,97) highest-weight vectors for spins
0,1,2. Their coupled ring sector dimensions are (53045,114889,97293).
Starting from the Lanczos and resolvent proposals in the earlier work,
`refine` varies the vacuum and all 16 triplets together. A local proxy
with no other links present is

```
2 E_vac + sum_e min_t (2 t V_e + t^2 B_e)/(1+t^2).
```

Here B includes the two single excitation costs and the occupied link
interaction. Each two-state minimum is explicit. Twelve gradient steps
rescale by estimated occupations, include momentum, and restore
orthonormality by a polar decomposition. In the pair spaces a weighted
polar factor favours the tags of frequently used contacts. A further
projected update includes both the contact source and the ring energy.
The estimates used to select these directions are heuristic.

Finally `discover` varies 12 t's and 132 f's on a proxy that drops the
remote insertion corrections, then rounds to multiples of 1/32768.
Neither proxy nor convergence is used in the proof. The verifier evaluates
the particular vectors obtained after integer rounding and exact
orthonormalization, with the actual insertion bounds.

## From spin matrix elements to edge numerators

Tracing out rings untouched by a local observable cancels their isometries.
The remaining external singlet legs are maximally mixed and independent,
even for two legs going to the same third ring. A spectator tag is averaged
with its squared channel coefficient. For an absent link the two endpoint
marginals therefore factor and each vector expectation vanishes by rotation
invariance. For an off-diagonal term all untouched tags must agree. Only
a toggle of the observed link can survive, since there is no parallel
link. A ring term alone cannot toggle any link.

Write d(i) for the cost above the vacuum of a single occupied link end,
and X(i,k) for the cost of a pair above the sum of its two single costs.
Average the pair multiplets with weights 1,3,5 divided by 9, and average
the contact labels as above. Allocate **half** of X to each of the two
occupied edges. In particular there is no separate pair-probability error.

For clarity, the reduced matrices T in the code use the highest-to-highest
element of the z, raising or lowering component for equal, increasing
or decreasing spin. For a transition from the vacuum the z element is
-T(1,0)/sqrt(2). Within a triplet the projected contact operator is
T(1,1) times the spin-one generator. With a spectator, trace its magnetic
index n with weight 1/3. Writing C for the coefficients coupling two
spin ones, the transition uses the sum of
C(1,0,1,n | J,n) times the z matrix element from (1,n) to (J,n), divided
by three and summed over n. This gives the three coefficients in
`beta_iv`, in order J = 0,1,2,

```
sqrt(6)/18,  -sqrt(2)/3,  -5 sqrt(2)/18.
```

For the occupied spin generator take magnetic index 1 on the active leg.
The analogous trace has two factors C(1,1,1,n | J,1+n), one for each
of J and J'. It gives the following symmetric coefficient matrix in
`gamma2_iv`, with both tag orders retained in off-diagonal blocks.

```
[ 0           -sqrt(3)/18       0     ]
[ -sqrt(3)/18    1/6          -5/36   ]
[ 0             -5/36          5/12   ]
```

Reversing the order of a pair multiplies the J=1 component by -1.
The singlet gives sqrt(3) times the product of z transitions for the
flip V, and -2 times the product of generator coefficients for the
occupied interaction D. Sum over every physical contact and every
active channel, including bra and ket channel cross terms for D.

Consider e = uv absent with at most one spectator k at u and j at v.
An empty spectator means a factor 1 or an excess 0. Adding e multiplies
the amplitude by z. Its energy and norm contributions relative to this
absent configuration are

```
z = t_e f_u(e,k) f_v(e,j)
B = D_kj + d_u(e) + d_v(e) + (X_u(e,k) + X_v(e,j))/2
C = 2 z V_kj + z^2 B
A = 1 + z^2.
```

The factor two counts both off-diagonal directions. If either endpoint
already has two spectators, the link is blocked. Its assigned energy is
zero and its absent weight still contributes to the denominator.

## Conditional insertion bounds

Normalize all absent weights for e = uv by the partition function with
u and v deleted. A spectator contributes its w and forces a half-edge
at its other end x. The half-edge consumes one slot and participates
in the pair factor there. Its own edge weight has already been paid.

Condition on every edge away from x, which has no previous forced
half-edge. Its available links l have distinct far ends. Thus each
effective activity y_l is w_l times either 1, a far-end F, or zero
when full or missing. In particular 0 <= y_l <= w_l even if some other
vertex already has a forced half-edge. The conditional denominator is

```
D = 1 + sum_l y_l + sum_{l<m} F_x(l,m) y_l y_m.
```

For one forced end i the new numerator is 1 + sum_l F_x(i,l) y_l.
Subtracting this from D and using D >= 1 shows that the ratio lies in

```
[max(0, 1 - sum_l (1-F_x(i,l)) w_l - sum_{l<m} F_x(l,m) w_l w_m), 1].
```

Here the sums exclude i. Adding unavailable edges at full activity
in these error terms only widens the enclosure. Conditional ratios
average with nonnegative denominator weights. For distinct remote ends,
multiply the two insertion bounds sequentially. The second estimate
holds with the first end forced, without an independence assumption.

When the two spectators share x, insert both at once. Now the numerator
is F_x(i,j) and the sums in D exclude both i and j. Bound D between 1
and its value at w. The program distinguishes this case by the ring
index **and** translation of the far end. This is where triangles
affect the certificate. Multiplying by the spectator w's gives the
interval [lo,hi] for each absent ratio, including [1,1] for no spectators.

Write S1(u) for the sum of w at u excluding e, and S2(u) for the
corresponding sum of F_u(i,j) w_i w_j over unordered pairs. Drop all
remote restrictions and remote penalties for an upper bound on blocked
weight. Splitting into u full, or only v full, gives

```
R = S2(u) (1 + S1(v) + S2(v)) + (1 + S1(u)) S2(v).
```

For each link the code finds a rational M < 0 and checks exactly

```
sum_{k,j} max((C_hi - M A) lo, (C_hi - M A) hi) - M R <= 0.
```

This upper-bounds the assigned numerator minus M times the **full**
denominator, both relative to the deleted partition function. The
denominator is positive, so M bounds this edge's contribution per unit
norm. The upper endpoint used for C is safe for either sign. All
rational choices are checked after the search for M.

Sum two vacuum energies and twelve edge bounds per cell and divide
by 48. For open L by L by L boxes the argument applies to every
interior link. The boundary has O(L^2) affected terms, uniformly
bounded by finite local operator norms and bounded assigned costs.
The surface correction vanishes in the thermodynamic limit.

## Verification arithmetic

The operators on a 12-spin dimer use the spin-1/2 exchange rule, with
diagonal entries +/-1/4 and flip entries 1/2 for unlike spins.
Integer valence-bond columns at fixed magnetic number S are checked to
be killed by the raising operator, as are the integer linear combinations
actually retained. Positive pivots in an interval Cholesky factorization
of their exact Gram matrix give the coordinate change to an orthonormal
basis. Clebsch–Gordan coefficients come from the raising-operator
recurrence, normalization and successive lowering. Vector operators
are fixed by their highest-weight entries by spin covariance. All 56
scalar and 112 vector coupling blocks allowed by the selection rules
are retained, without dropping small midpoints.

The ring vectors are rounded on a grid of step 2^-18. Gram, Hamiltonian
and 64 reduced transition blocks are reevaluated on those vectors.
Another interval Cholesky change of basis defines the exact orthogonal
records used above. Positive pivots, integer ranges and coefficient
counts are checked by assertions. No spectral truncation estimate is
needed for a Rayleigh bound on a specific vector.

A stored matrix (P,e,r) encloses every entry by P times 2^e plus or
minus r. Integer products use centered base-2^19 limbs. Each dot
product has sum of absolute terms below 2^52 by the dimension guards,
so ordinary binary64 multiply-adds on these integers are exact.
Long contractions use blocks of 4096 and arbitrary-precision Python
integer accumulation. For the bounded int64 path the result magnitude
is checked below 2^61, and shifted partial sums reconstruct the integer
modulo 2^64. The column square sums use at most 180^2 entries of
magnitude at most 2^20 before squaring.

For a product of two dyadic midpoint matrices retain the rounding
residual and the three error terms obtained by replacing either or
both factors by their radii and taking entrywise absolute values.
For a block c A tensor B, let n_A,n_B bound the true Frobenius norms
and d_A,d_B,d_c bound the quantization errors. With cq the quantized
coefficient the operator error is at most

```
d_c n_A n_B + |cq| (d_A n_B + n_A d_B + d_A d_B).
```

This follows by expanding around the true operators and using the
Frobenius bound on each operator norm. Multiply by both vector block
norms and sum. Single-factor blocks use the corresponding two terms.

The implementation assumes standard IEEE binary64 dot products
and square roots with gradual underflow, as in the tested CPU build.
For unit roundoff u = 2^-53, nonnegative sums of products with at most
32400 terms have relative error bounded by 64800u/(1-64800u) < 8e-12
apart from subnormal losses. Frobenius calculations use padding 1e-9.
Radius dot products have inner dimension at most 180 and contraction
sums fewer than 256 terms. Their padding of at least 1e-10 covers
the products, additions and conversion errors. Additive 1e-300 guards
cover losses at the underflow scale. Scalar enclosures and Cholesky
use 30-decimal-digit mpmath.iv. At the graph stage each C and the
vacuum energy are rounded upwards on a 2^-44 grid with an explicit
interval endpoint check. The remaining inequalities and final outward
decimal rounding use exact fractions.

## Other endpoint

The retained seven-site lower bound uses two tetrahedra sharing a
central site. Let a,b be the spins of the two outer triples, s their
coupled spin and j the spin including the centre. With P(x)=x(x+1)
and outer bonds of weight 1/3 the cluster energy is

```
(P(j) - 3/4 - P(s))/2 + (P(a) + P(b) - 9/2)/6.
```

The program enumerates all angular-momentum choices exactly, giving
minimum -3/2. Summing one cluster per site counts each bond twice
at weight 1 and twice at 1/3. Division by 8/3 gives -9/16 up to
vanishing boundary corrections. This side makes no priority claim.

## Reproduction and controls

Run `python -I run.py` with assertions enabled. A network-disabled
Linux run with Python 3.12.16, NumPy 2.2.6, mpmath 1.3.0, one CPU,
a 2,000,000,000-byte address-space limit and a 600 s time limit
finished in 220.09 seconds and printed

```json
{"interval": ["-9/16", "-0.487304479"]}
```

The claim rounds this outwards to -0.48730 to leave room for machine
variation in vector discovery. The computation is self-contained.
The repository's format and rational containment checks passed locally.

As a control, using the same certified ring operators, change
`for i in range(unit)` in the last coordinate search to
`for i in range(12)`. This freezes all f at one but refits the link
amplitudes. The resulting upper bound here was -0.487288863.
For ring type 0, the fitted factors for local links (1,11) and (10,11)
were about 0.64252 and 1 respectively (zero-based indices). Thus one
link can participate with quite different strengths in different pairs.
The preceding #240208 computation, replayed with intermediate data
saved for comparison, gave -0.486520292 on this machine. Its upper
claim was -0.48651.

Additional development tests used exact rational enumeration on
triangles, K4 and K5 across 72 settings (7248 allowed subgraphs).
They checked insertion, blocked-weight and quotient bounds with
synthetic signed coefficients. An independent symbolic check with
SymPy verified the 168 coupling coefficients against the interval
tables. These checks are supplementary and SymPy is unnecessary to
run the certificate.

Prepared by green87945 with Codex (GPT-6.3 Astra), Apache-2.0.
