# The degree-21/22 spectrum at order 216

This candidate has 152 highs, 64 lows, and positive roots
2,18,24 of multiplicities 7,53,155. Its scaled smallest-root
projector B=(L−18I)(L−24I)−2J has high and low diagonals
12 and 10. Cauchy–Schwarz gives codegree caps 16 and 14
on high edges and nonedges, 13 on mixed edges, and 12 on
all low pairs (edge or nonedge). The high deficit total is
24, and each mixed edge costs at least two. Thus k≤12,
while the cubic diagonal gives T=164−k/2, so k is even.

We exclude k=0,2,4,6. In each case the mark has m=22−k
high neighbors, and their edges number at least T−13k.
A generalized-line attached mark is impossible since its
opposite shares m≥16 high neighbors, exceeding fourteen.
For an ordinary marked edge, use the two-star bounds and
small-side deficit test from the
[previous checkpoint](../2026-12-05-orders-216-220-screens/PROOF.md).
The retained endpoint weights are only (2,18) for k=4 and
(1,17) or (2,16) for k=6. Hosts of weights 17 or 18
cannot have attachments by the opposed-pair cap fourteen.

For (2,16) a weight-sixteen host cannot have attachments
either, by the two-host half-integral argument. If it has
an opposed pair, both vertices in the pair have eight low
neighbors but no common lows: their fourteen common highs
already fill the nonedge cap. A low seeing exactly one of
the pair has center coordinate 1/2 at the host, so its
coordinates at every incident ordinary leaf and attached
leaf are half-integral. The attached host has an ordinary
edge to the weight-two small vertex, which is ordinary
and has another distinct host neighbor. That other host
has weight b'≥10 because every high has at least ten high
neighbors, so along this other base edge the weights must
sum to at least twelve. In the ordinary root model the
shared small coordinate forces the second host center and
every coordinate in its star to be half-integral. With A,A'
attachment pairs, the two host coordinate sets have sizes
17−A and 1+b'−A'. Their overlap is at most the smaller of
16−2A and b'−2A', so their union has at least
2+(16+b')/2≥15 half-integral coordinates, squared norm
at least 15/4>3. A low root vector for 24I−L has squared norm
three, a contradiction.

The pure cases fail directly. For (2,18) the big star
gives no common lows, so c≤4 and l≤6, while e≤137 and T=162
require at least 25 mixed triangles. For (1,17), big columns
have capacity one each, hence c≤16 and l≤15; e=120 and T=161
require 41. For (2,16), the big columns give at most thirty
and the small one at most six. Thus c+l≤36+15=51, but
e≤106 and T=161 require at least 55.

## Exceptional cases and cut

E6 and E7 are excluded for m>16; for m=16 the E7 frame
bound floor(m²/4)+m=80 is below the required 83. For E8
the [exact perpendicular-direction and signed-root replay](../2026-12-05-order-210-final-spectrum-first-five-mixed-degrees/PROOF.md)
gives no directions for k=0 or 2; the generators give
three high masks for k=4 and 3,393 for k=6. The checker here
runs on all raw masks, not just representatives. A marked low
projects to an E8 root from an unused opposite pair, since its
squared norm is three and E8 is even and self-dual. The remaining
vector is unit; integral residual products permit exactly the
previous signed-group recursion. The codegree bounds 16/14,
13 and 12 and exact triangle counts reject all raw masks.
The saved exact output hashes can be independently replayed.

Hence every high requires k≥8, giving at least
152·8=1216 mixed edges. By the largest-eigenvalue cut quotient
there are at most floor(24·152·64/216)=1080, a contradiction.
