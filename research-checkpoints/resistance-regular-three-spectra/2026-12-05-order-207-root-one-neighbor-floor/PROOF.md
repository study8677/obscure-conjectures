# No high vertex with one or three low neighbors at order 207

For the degree-20/21 candidate with the spectrum in the README,
the cubic identity is \((L-I)(L-18I)(L-23I)=-2J\).
Modulo two this gives \(L^3+L=0\). Since
\(\mathrm{diag}(L^3)=L\mathrm{diag}(L)\) over \(\mathbb F_2\)
and \(\mathrm{diag}(L)\) is the high indicator, every
vertex has an even number of high neighbors. The number
\(k\) of low neighbors at a high is odd. On a high diagonal
the cubic gives 10261, while the signed walk count is
\(10584-k-2T\); hence \(2T=323-k\).

The frame \(B=(L-18I)(L-23I)-2J=374E_1\) has squared norms
12 on lows, 13 on highs. The common-neighbor count is
\(B_{ij}+2+(d_i+d_j-41)A_{ij}\). High-edge codegree is at most
16, high-nonedge at most 15 and mixed-edge at most 14.
The positive semidefinite \(G=23I-L\) restricts to
\(2I+A_H\) on the high induced graph.

For a generalized line component, an attachment host has
weight at most 17 from its opposite pair's nonedge codegree
cap. A base weight cannot exceed 18: it would have no
attachments and two base-edge vertices at the host would
have at least 17 common high neighbors, beyond the edge
cap. A high of \(k=1\) or 3 has high degree 20 or 18
and is not an attachment vertex. For endpoint weights
\(a\le b\), the star count bounds internal triangles by
\(\binom{a-1}{2}+\binom{b-1}{2}+a-1\), including all
possible common-base-neighbor crossings. A marked high
needs at least \(T-14k\) internal triangles. The finite
weight arithmetic leaves no possibility at \(k=1\) and
only 2/18 and 3/17 at \(k=3\).
At 2/18 the large star has 16 high common neighbors per
pair, hence no pair shares lows. Mixed triangles come
from at most three wedges at the small star plus three
edges among the lows, fewer than the required 23.
At 3/17, the odd-weight host has no attachments because
all high degrees are even. The large star has 15 common
high neighbors per pair and can share at most one low
per pair with the marked vertex. The mixed triangles are
at most 16 at that star, six at the small star and three
among the lows, fewer than the required 37.

For exceptional components use the dual-slice argument
as in the [order-204 local proof](../2026-12-05-order-204-root-one-no-k0/PROOF.md).
The frame sum divided by 23 has norm squared nine and
pairs to one with each high root. Its projection to a
component is a dual weight with squared norm at most nine.
The input script enumerates the full finite dominant list,
marks each root orbit under reflections fixing the weight,
and builds its neighbor graph. A marked root with \(k=1\)
needs 20 high neighbors with at least 147 induced edges,
and with \(k=3\) it needs 18 with at least 118 induced
edges. The independent subset enumeration tests integer
Gram compatibility and the edge/nonedge codegree bounds;
no set passes in either case. With odd parity, every
high must therefore have at least five low neighbors.
