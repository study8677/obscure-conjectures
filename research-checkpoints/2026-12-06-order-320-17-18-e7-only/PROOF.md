# Order 320, degrees 17/18: ordinary components excluded; 284 highs impossible

For the eight order-320 rows with degree pair 17/18 and roots 4, 12, 20 in the [remaining roster](../2026-12-06-order-320-nine-small-rank/PROOF.md), call degree-18 vertices high and the others low. In (Q=20I-L) the high vectors have squared norm two and lows have squared norm three. Put (P=(L-12I)(L-20I)-	frac34 J_{m all}=128 E_4). Its high and low diagonal entries are (21/4) and (5/4). For distinct vertices its entry is their codegree minus (3/4), minus (d_i+d_j-32) if adjacent. Cauchy gives high–high codegree caps 10 for an edge and 6 for a nonedge, mixed-edge cap 6, and low-edge cap 4.

At a fixed high the (P)-pairing sum over neighbors is (14(21/4)) from (LP=4P). Subtracting from (18(21/4)) gives deficit 21. Each mixed neighbor has deficit at least three, so the mixed degree (kle7). Expanding the pairing sum using the codegree formula gives (2T=159-k), where (T) is the number of triangles at the high. In particular (k) is odd and every high has 11, 13, 15 or 17 high neighbors.

## Root component reduction

The norm-two high vectors have pairings zero or one and generate finite simply-laced root lattice components, as in the [same degree/root family at order 240](../2026-12-05-order-240-degree-17-18-family/PROOF.md). An ordinary component with an opposite pair would have a nonadjacent pair with the same high neighborhood of at least eleven vertices, above the nonedge cap six. Thus ordinary components have simple line bases. The E6 bound of ten high neighbors excludes E6. In E8, tensor squares bound the component size by 36, since the squared Gram on highs is (Q_H+2I), positive definite. The rows all have at least 60 highs, so the full center (c=sum_v q_v/20) has nontrivial residual outside any E8 component. Its squared norm is 16. Write (z) for its projection into E8 and (s=|z|^2), so (0<s<16). The center projection belongs to the self-dual E8 lattice, hence its pairings with all vertices are integers. Their sum is (20s), while their squared sum is at most (16s+4s^2/16<20s) by the frame eigenvalues. This contradicts (x^2ge x) for integers.

## No ordinary line base

For a marked base edge with endpoints of degrees (A,B), (A+B=20-k) is odd. Every edge of the base therefore joins opposite degree parities, so the base is bipartite. The marked high has (U=A-1,V=B-1) neighbors in two disjoint cliques and its high-only triangle count is exactly (e=inom U2+inom V2). The cap of ten on adjacent high codegrees implies (A,Ble12) (any two highs on an endpoint of size (J) share (J-2) high neighbors).

Let (X) count the triangles at the mark with one low and (Y) those with two lows. The mixed-edge cap gives (X+2Yle6k). Each of the (U) highs in the first clique has (A-2) common high neighbors with the mark, so at most (min(k,12-A)) common lows; similarly for the other clique. Hence (Xle Z=min(6k,Umin(k,12-A)+Vmin(k,12-B))). The triangle upper bound (e+min(Z+inom k2,lfloor(Z+6k)/2floor,6k)) rules out every permitted case except ((k,A,B)=(7,1,12)) up to exchanging endpoints; the replay enumerates them all.

In the exceptional mode (X=0) and (T=76=e+21) requires all seven low neighbors to be a clique. Any pair of those lows has the marked high and five other lows in common, contradicting the cap of four for adjacent lows. Thus no ordinary high component survives.

## Consequence for the high count

Every high component must therefore be E7. A marked high has at most sixteen high neighbors in E7: among the 32 roots pairing one to the mark (x), each pair (y,x-y) has negative mutual inner product. Since high degree is odd, it is at most fifteen. For the sum (S) of all (H) high vectors, (|S|^2le17H) and (langle c,Sangle=H). Cauchy gives (H^2le16cdot17H), hence (Hle272). This excludes the row with 284 highs (multiplicities 12, 58, 249). The seven lower-high-count rows in this family are not excluded here; they must consist only of E7 components. In particular, order 320 is still open with twenty rows in the roster.
