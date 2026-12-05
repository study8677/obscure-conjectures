# Arithmetic and structural screens at orders 216–220

The initial rosters have 36, 0, 28, 0 and 12 spectra. The prior
rank-one and rank-two integer screens leave fourteen integer spectra
at 216 and five at 220. The quadratic rank-one screen excludes
twenty-seven by a nonsquare product of projector diagonals and the
last one (degree 31/37 at 218) by exhausting the two signed population
counts and their necessary per-type neighbor equations. Thus no
spectrum remains at 217, 218 or 219.

## Local codegrees

For eigenvalue `a`, use the scaled orthogonal projector obtained as
the signed product of `L-bI` and `L-cI` minus its constant-mode
part, where b,c are the other positive eigenvalues. Its diagonal at
degree d is the signed value of `d²+d−(b+c)d+bc(1−1/n)`. Its
off-diagonal for degree pair d,f and adjacency A is the signed
value of `w−(d+f−b−c)A−bc/n`, with w the codegree. Consequently
every integer w must satisfy the Cauchy–Schwarz inequality for all
three projectors. The code enumerates the interval of possible w for
each pair and adjacency.

For a vertex of degree d with k neighbors of the other degree f,
the diagonal cubic Laplacian identity gives its exact doubled
triangle count. This equals the sum of its codegrees over neighbors;
the sum over all distinct vertices is `d(d−1)+(f−d)k`.
Thus both the neighbor and nonneighbor sums must fit the computed
intervals. Also, total mixed-edge counts must agree between classes and
lie between the least and greatest positive eigenvalue Rayleigh cut
bounds. The bitset calculation takes all integer mixed-degree sums of
each population. This excludes the degree-13/14 spectrum at order 216:
the low class has no possible k. It does not construct any graph for
an admitted k.

## Host screen

The [order-215 argument](../2026-12-05-order-215-closed/PROOF.md)
extends to several spectra. For a high of degree d, let K be the
upper bound on mixed neighbors from the smallest-root projector
deficit. If the largest eigenvalue is d+2 and d−K>28, the high
subgraph must be generalized-line. Put t equal to the ceiling of
(d−K+2)/2. Every ordinary base edge has at least one endpoint of
weight at least t, since its endpoint sum is d−k+2 for its mixed
degree k. No edge can have both ends at least t if, for every
k≤K and such endpoint pair, the combinatorial upper bound on
high-only triangles is below the cubic requirement minus k times
the mixed-edge codegree cap. If there are no such endpoint pairs
at a given k, this test is vacuous.

When that holds, the high vertices partition into hosts of
weight at least t, including the attachment hosts. A host has
weight at most the larger of the high-edge and high-nonedge
codegree caps plus two. The cross-host adjacency consists of
disjoint cliques at the small base endpoints. Consequently the
high Gram form is at least t−1 on vectors constant on each
host. If t−1 exceeds the largest-root minus the middle-root
gap, the host count is at most one plus the multiplicity of the
smallest positive Laplacian eigenvalue. The certificate gives
five strict population contradictions. Four are at order 216
and one at order 220, distinct from the local-codegree exclusion.

The consecutive lower bound is still 216, since there are nine
unresolved spectra there. These are necessary spectra, not
realized graphs.

## Small endpoint and exceptional frame screens

For the degree-28/31 and degree-20/22 spectra at 216, the high Gram
block again has diagonal two. The high deficit bounds the mixed
degree k. At an ordinary edge of weights a≤b, each of its a−1
small-side high neighbors shares at most a−1 high neighbors with
the mark: at most a−2 on its own side and one from a common leaf.
It also shares at most k lows. Therefore the sum of the deficits
from the a−1 edges to that side is at least
`(a−1) max(0, high_edge_cap − k − (a−1))`.
This cannot exceed the deficit left after charging the mandatory
mixed-edge deficits. Both sides’ possible weights, a bound on the
number of high triangles, and this test are applied in the ledger.

For a one-ended star (a=1), each of the other b−1 highs already
shares b−2 highs with the mark. The number of mixed triangles
using two highs is therefore at most
`(b−1) max(0, high_edge_cap − (b−2))`; those using two lows
are at most `C(k,2)`. For an attached vertex, the opposed pair
already shares m high neighbors, where m is the high degree of
the marked vertex.

The [exceptional E8 frame bound](../2026-12-05-order-208-first-floors/PROOF.md)
gives at most floor(m²/4)+2m edges among the high neighbors;
for [E7](../2026-12-05-order-208-rank-six-k9-closed/PROOF.md)
the corresponding bound is floor(m²/4)+m with m≤16, also covering
E6. Taken together the tests eliminate every possibility for the
degree-28/31 spectrum. For the degree-20/22 spectrum only E8 at
k=5 or 6 passes. The existing exact dominant-direction test on
the sum of perpendicular neighbor roots finds no directions
for m=17 with e≥105 or m=16 with e≥92. This removes the last
two possibilities without needing to enumerate any low masks.

Finally, for each possible number j of large hosts in the host screen,
every small endpoint has at most j neighbors since its neighbors
are distinct large hosts and it cannot carry attachments. The
minimum large weight is thus also at least `m_min+2−j`.
With this additional lower bound the 216 degree-57/60 case fails:
one host is too small, while two or more are already too large.
The replay lists six host exclusions total, five at 216 and one
at 220, distinct from the three non-host exclusions above. Four
spectra at 216 and four at 220 remain.

## Two further integer exclusions at 216

The local edge-deficit test also applies to degrees 25/26. Its
same-class edge/nonedge codegree caps are 16/10, its mixed cap is 10,
and parity permits k=0,2,4,6,8. For these k the previous small-endpoint
test rules out every ordinary line shape; attachments are ruled out
by the nonedge cap, and E6/E7 cannot supply eighteen high neighbors.
Thus all highs would have to lie in E8 high components with even
degrees 18,20,22,24,26.

In any such component let s be the sum of the norm-two high roots.
Every selected root has product deg_H+2 with s, an even integer.
The selected roots generate the component root lattice E8. Since
that lattice is self-dual, t=s/2 belongs to E8. The root count of the
component is at most 36: the symmetric tensors vvᵀ have nonsingular
Gram matrix 2I+G_H, because the original distinct-root products are
0 or 1 and the norms are two. They live in the 36-dimensional space
of symmetric eight-by-eight matrices. There must also be at least
19 vertices. Hence 95≤||t||²≤252. In a dominant chamber, enumerate
the possible t by the same inverse-Cartan calculation as in the
previous component censuses. For each t, count roots with products
10 through 14; their chosen multiplicities must sum to between 19
and 36 and their weighted sum must be 2||t||². The exhaustive
arithmetic file finds no choices.

For degrees 37/38, the first approximate projection can instead
be checked in exact rank three. The unscaled diagonal values at
the two degrees are 2 and 11 and the projector scalar is 558.
The lows supply only 78·2=156 trace, so the highs span the rank
three space (a missing direction would need trace 558 from the
lows alone). The existing maximum-volume high-basis algorithm
exhausts all integer basis Gram matrices up to permutation;
coefficient bounds hold for all other high vectors. Its
determinant squareclass filter rejects 1084 bases. Of the
remaining 140 bases, 139 fail the row-profile norm and adjacency
requirements and one fails the second-moment bounds. The exact
ledger is included and independently checked by the replay.
