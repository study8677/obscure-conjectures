# Order 320: the degree-13/14 spectrum is impossible

Consider the [remaining row](../2026-12-06-order-320-nine-small-rank/PROOF.md) with degrees 13 and 14, nonzero roots 2, 10, 16, and 168 degree-14 vertices (highs). Set (Q=16I-L) and (P=(L-10I)(L-16I)-J_{m all}/2=112E_2). In (Q) highs have square two and lows square three. In (P) the corresponding squares are (11/2,7/2). For distinct vertices its entry equals codegree minus (1/2) and, on an edge, minus (d_i+d_j-26). Integer Cauchy bounds the high edge/nonedge codegrees by 8/6 and the mixed-edge codegree by 5.

At a high the deficit budget (2(11/2)=11) is calculated from (LP=2P); each mixed neighbor costs at least two because its pairing is at most (5-1-1/2). Thus (kle5) for mixed degree (k). The sum of pairings over neighbors is (12(11/2)=66), also equal to (2T-14(5/2)+k) by the codegree identity, so (2T=101-k). Hence (kin{1,3,5}); induced high degrees are exactly from ({9,11,13}).

## Ordinary components and E8

Use the [ordinary/exceptional classification and triangle-count argument for the 17/18 family](../2026-12-06-order-320-17-18-e7-only/PROOF.md). Attachments are impossible: an opposite pair would share its at least nine high neighbors, exceeding the nonedge cap six. For simple base endpoint weights (A,B) we have (A+B=16-k) odd, so the base is bipartite. The high edge cap eight gives (A,Ble10). With (U=A-1,V=B-1) the high-only count at a high is (e=inom U2+inom V2). If (X,Y) count triangles with one and two lows, then (X+2Yle5k) and (Xle Z=min(5k,Umin(k,10-A)+Vmin(k,10-B))), because the high neighbors on each host already share (A-2) or (B-2) highs with the mark. The upper bound (e+min(Z+inom k2,lfloor(Z+5k)/2floor,5k)) is strictly below ((101-k)/2) in every possible mode, as the exact table shows.

An E8 component would contain at most 36 highs by the tensor-square bound. Since there are 168, the projection (w) of the center (c=sum_v q_v/16) onto any E8 component satisfies (0<s=|w|^2<20=|c|^2). Its inner products with the generating roots are one, so E8 self-duality gives integral pairings with the full vectors. Their sum is (16s), whereas the squared sum is at most (14s+2s^2/20<16s) by the frame eigenvalues. This contradicts integer squares being at least the original integers.

## E6 and E7

The [previous exact E7 center check](../2026-12-06-order-320-17-18-closed/PROOF.md) adapts directly: the projected dominant center has squared norm at most 20, its products with simple roots are nonnegative integers, and the positive inverse Cartan entries give coordinate bounds for the finite enumeration. Now run both rank-six and rank-seven root systems and consider size 10 through 28 (the symmetric-square cap 28 is a conservative relaxation in E6). Enforce selected pairings nonnegative, induced degrees in ({9,11,13}), and edge/nonedge codegrees at most 8/6. Codegrees within the high component alone cannot exceed these caps. Both searches exhaust all candidate subsets for all 63 rank-six and 36 rank-seven directions, using separate branching and screening as described in the previous proof, and find none. Thus neither exceptional component is possible.

All high component types have been excluded, contradicting the existence of this row. Twelve candidate spectra remain at order 320; the overall problem is still open.
