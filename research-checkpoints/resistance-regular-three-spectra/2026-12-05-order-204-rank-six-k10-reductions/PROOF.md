# Ten-low-neighbor restrictions at order 204

Use the [ten-neighbor floor](../2026-12-05-order-204-rank-six-ten-floor/PROOF.md).
The last order-204 candidate has 112 high vertices of degree
22 and 92 lows of degree 21. The high and low frame squared
norms in \(G=24I-L\) are two and three, respectively.
Every high has an even number \(k\ge10\) of low neighbors,
high degree at most 12, and \(150-k/2\) triangles.
High-edge and mixed-edge codegrees are at most 15 and 12.

## No marked vertex in an ordinary 1/13 star

A generalized line base edge with endpoint weights 1/13
is in an ordinary star with 13 edges: odd weight cannot
host attachments while all high degrees are even. Its
high component is a clique on 13. At its marked vertex
the high triangle count is 66 and the required mixed
count is 79. A low neighbor meeting \(r\) star vertices
has squared projection norm \(r-r^2/14\), using the
inverse of the high-star Gram \(I+J\). Thus \(r\le4\) or
\(r\ge10\). Call the latter large low neighbors.

If there are \(t\) large lows among the ten at the marked
vertex, then small ones each contribute at most three
mixed wedges through highs. Large ones contribute at
most 12 minus their degree among the marked lows,
by the mixed-edge codegree cap. Counting the edges
among marked lows only once gives mixed triangles at most
\(30+9t+\binom{10-t}{2}\). Thus \(t\ge4\).
Each pair of high neighbors in the star has at least 11
common highs and can share at most four lows; hence the
marked vertex has at most 48 mixed wedges through highs.
At least 31 edges among its lows are needed. But a large
low has degree at most three in that set, giving at most
\(\binom{10-t}{2}+3t<31\) for \(4\le t\le10\).
This is a contradiction.

## Exceptional components

Use the demonstrated root-slice and low-mask search
from the [eight-neighbor proof](../2026-12-05-order-204-rank-six-eight-floor/PROOF.md).
Here a marked root has 12 high neighbors and ten lows,
and its triangle count is 145. The exact search excludes
every eligible exceptional root orbit except those belonging
to norm-two E8 slices, which are intentionally *not tested*
in this ledger. It restricts possible projections to the
dual lattice, exhausts low tuples with their residual Gram
conditions, and tests the local codegree and triangle
equations. A useful exact pruning inequality is as follows:
if the high-neighborhood has \(e\) edges, the sum of the low
mask sizes is \(c\), and there are \(l\) edges among its
ten lows, then \(e+c+l=145\) and \(c+2l\le120\).
Thus any upper bound \(c_{\max}\) for the total mask size
must satisfy \(2e+120+c_{\max}\ge290\). The checker bounds
the remaining mask contributions by unused high codegree
capacities and the support of remaining masks.

The norm-two E8 slice does admit a separate size restriction.
Let its slice vector be \(t\), its selected high roots
\(u_1,\ldots,u_m\), and \(s=\sum u_i\). Then
\(m^2=(t\cdot s)^2\le2\|s\|^2\le28m\) because the
high degrees are at most 12. Equality at \(m=28\) would
give \(s=14t\) and make all high degrees 12.
There are 56 roots in the full slice, paired by
\(u\mapsto t-u\); one root from each pair must be selected
to reach 28. A low's projection \(p\) is zero or a squared
norm-two E8 root, since E8 is self-dual and its norm squared
is even. Its number of neighbors in the component is
\(p\cdot s=14(p\cdot t)\). Positivity and its degree cap 21
would force \(p\cdot t=1\), so \(p\) is itself a slice root.
It pairs 2 with itself and -1 with \(t-p\), neither allowed
as a high-low product; yet one of those two must be present.
Thus no low can meet a component of size 28. This contradicts
the ten lows at every high when that component has degree 12.
Consequently each remaining norm-two E8 component has size
at most 27.
