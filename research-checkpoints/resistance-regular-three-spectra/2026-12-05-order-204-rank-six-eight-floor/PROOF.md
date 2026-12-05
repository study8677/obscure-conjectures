# Excluding six low neighbors in the last order-204 spectrum

Let \(B=(L-17I)(L-24I)-2J=294E_3\) be the frame from the
[previous restriction](../2026-12-05-order-204-rank-six-neighbor-floor/PROOF.md).
There are 92 low vertices of degree 21 and 112 high of degree 22.
High vertices have an even number \(k\) of low neighbors,
between 6 and 14; they have \(150-k/2\) triangles and total
deficit \(\sum_{j\sim i}(10-B_{ij})=30\). Each mixed edge
costs at least two. High-edge, high-nonedge, mixed-edge codegrees
are at most 15, 12, 12. The low pair bound is \(9+\delta\),
with \(\delta\) its adjacency. Write \(H\) for the high
induced graph.

## Generalized line components

A weight-17 base star is impossible: every pair of its 17 edge
vertices has 15 common high neighbors in the star and can have
no common low neighbor. Each edge vertex requires at least
six lows, demanding at least 102 distinct lows where only 92
exist. The preceding proof already rules out weights above 17.

For a high vertex with \(k=6\) the high degree is 16, so it
cannot be an attachment vertex, and its base weights sum to 18.
It needs at least \(147-6\cdot12=75\) exclusively high
triangles. The endpoint star formula with the crossing bound
leaves only pairs 2/16, 3/15, 4/14, and 5/13. At 2/16, internal
triangles are at most 106. The large star contributes at most
15 mixed wedges (15 other edge vertices, each with at most one
shared low), the small star at most six, and the induced edges
among the six lows at most 15. This totals 36 mixed triangles
instead of the required at least 41.

For the other pairs write \(a\le5\) for the small endpoint
weight. A common base neighbor of the endpoints has weight at
most \(a\), since all edge weights sum to at most 18. Its
edge to the small endpoint would have weights summing to
at most \(2a\), and this sum must be at least ten (minimum
high degree eight). Thus a common base neighbor is only
possible at \(a=5\), with the common neighbor also of weight
five. The edge between these two weight-five vertices has
\(k=14\). By its total codegree slack of two, every high
edge at that vertex has codegree at least 13. Yet for its
edge to the marked vertex the common high count is at most
four, and the marked vertex has just six low neighbors, so
the codegree is at most ten. This rules out all crossing
triangles for the three remaining weight pairs.

For a small-star neighbor \(u\) of the marked vertex \(v\),
the common high count is at most \(a-2\), since there is no
common base neighbor. Its common low count is at most six.
The high-edge pair formula \(c_{uv}=B_{uv}+5\) then gives
\(B_{uv}\le a-1\). No attachments exist at the small
endpoint (its weight is below the minimum needed to produce
high degree eight at an attachment). The \(a-1\) small-star
neighbors therefore use at least \((a-1)(11-a)\) of the
marked vertex's deficit budget. At \(a=4,5\) this exceeds
the 18 available after six mixed edges.

At 3/15 the internal triangle count is 92, and 55 mixed
triangles are needed. The mixed upper bound is exactly 55:
28 at the large endpoint, 12 at the small endpoint, and 15
edges among the lows. Hence each of the 14 large-star neighbors
shares exactly two lows with \(v\) and has \(B\)-product 10
with \(v\); each of the two small-star neighbors shares all
six lows with \(v\) and has \(B\)-product two. Thus the
sum of mixed \(B\)-products at \(v\) is 46 and at least
four of its low neighbors have product eight with it. Fix
a small-star neighbor \(u\). For any one of those four lows
\(x\), the orthogonal projection onto the direction of \(v\)
gives
\[
 B_{ux}\le(2\cdot8)/10+
   \sqrt{(10-4/10)(7-64/10)}=4 .
\]
All six lows neighbor \(u\). At \(u\) their deficits,
together with the edge to \(v\), are at least
\(4\cdot6+2\cdot2+8=36\), beyond its budget 30.
This excludes six low neighbors in every generalized line
component.

## Exceptional components

As in the preceding restriction, use the norm-\(17/2\) dual
slices and all orbits of eligible marked roots. For any
marked high with \(k=6\), the high-neighbor set has size 16.
Its triangle count is 147 and at most 72 triangles
use a low, so the internal neighborhood edge count is at
least 75. The vertex and pair codegree bounds are the same
as in the earlier mask checks. The sum of
\(\max(0,9-d_S(j))\) over the selected high neighbors is
at most 18: the high-edge codegree cap is 15, each high
neighbor can have at most six common lows with the marked
vertex, and at most 18 deficit can be spent on high edges.

The input enumerator takes every low projection in the
exceptional dual lattice of norm squared at most three and
product one to the marked root. It enumerates compatible
masks on the selected highs. The search exhausts six
projected lows, allowing repeated projections, and all
low-pair adjacencies. The residual Gram matrix in the
orthogonal complement must be positive semidefinite. It is
checked by exact integer-scaled symmetric Schur steps; a
zero pivot must have zero row. Each complete configuration
must have exactly 147 triangles at the marked root, counting
high-neighborhood edges, high-low wedges, and low-low edges.
The local codegree counts are necessary lower bounds and
must satisfy the pair caps.

To reduce the high-neighborhood enumeration, the input
constructs explicit simple reflections in roots perpendicular
to both the slice vector and the marked root. These are
isometries of the high and dual-low root data. They act by
verified permutations of the neighbor universe and preserve
all constraints. The checker uses the resulting orbits of
high-neighborhood subsets; it is not necessary that the
chosen reflections generate the full stabilizer. No retained
orbit representative admits the six lows. This completes
the exceptional case and proves the stronger floor.
