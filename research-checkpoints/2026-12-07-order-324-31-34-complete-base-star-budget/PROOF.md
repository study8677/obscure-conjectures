# Complete bipartite base and star incidence budgets in the 31/34 row

Use the [order-324 degree-31/34 rank-five setup](../2026-12-07-order-324-31-34-odd-component-efficiency/PROOF.md) and the [high–low common-neighbor bound](../2026-12-07-order-324-31-34-connector-degree-18/PROOF.md). There are 172 lows of squared Gram norm five. Two distinct lows share at most eleven neighbors.

## Every isolated 20-star requires at least 22 lows that cannot touch another high component

Its 20 highs form an isolated high-component clique with Gram matrix (I+J), and all of them are private in the sense of the connector proof. That proof applies to all such highs where it derives the bound (b≤14) on a low's clique-neighbor count and the local inequality (deg_F(w)≤17-b) for a low in the neighborhood F of a clique high. Its classification by squared projection norm, which does not require any connector, permits only sparse (b≤8) or dense (b=13,14).

A dense low with 13 clique neighbors has squared projection residual (1/21); one with 14 has residual (7/21). They cannot both occur for the same clique. Their projected dot for integer overlap c is (c-182/21), whose distance from either allowed full bit is at least (7/21); but the residual dot has absolute value at most (sqrt{7}/21). Thus all dense lows of this clique have the same b. There is at least one dense low: if all lows were sparse, the mixed and two-low triangles at any clique high would be at most (15cdot23/2) by the local degree bound, whereas they must number 206.

If the dense size were 14, the [local triangle calculation](../2026-12-07-order-324-31-34-connector-degree-18/PROOF.md) would give at least 12 dense neighbors per clique high. Two dense lows share nine highs when nonadjacent and ten when adjacent, by the same projection-dot calculation. Each dense low has at most three low neighbors inside the neighborhood of each of its fourteen clique neighbors. If a pair of dense lows is adjacent, it contributes in ten of these neighborhoods because every high is private. The induced dense graph has degree at most (lfloor14cdot3/10
floor=4). With n dense lows, the sum of squared dense incidences at the 20 clique positions is at most (14n+18inom n2+4n=9n^2+9n). By Cauchy–Schwarz this gives (196n^2≤20(9n^2+9n)), hence (n≤11). That gives at most 154 dense incidences, less than (20cdot12=240). So the dense size is 13.

For size 13, the local triangle contribution per dense low is at most 14, and that of a sparse low is at most (23/2), by adding (b-1) mixed triangles and half its degree in F. Thus the dense count t at each high must satisfy (206≤345/2+(5/2)t), which requires (t≥14). All highs together therefore need at least 280 dense incidences. Each dense low contributes thirteen, so at least 22 distinct lows are needed.

Each of these lows has residual squared norm (1/21) off its star-clique span. A high from another high component has squared norm two and lies in the orthogonal complement of that span. Its full dot with the low has magnitude at most (sqrt{2/21}<1) and is an adjacency bit, hence zero. In particular the sets of dense lows of distinct star-20 components are disjoint.

## Number of low neighbors needed by a complete bipartite base

Suppose another ordinary component comes from a complete (K_{a,b}) with (a,b≥6). For any low, its adjacency bits to this component can be written (u_i+v_j) on every edge ij from its site coordinates. If both sides had two distinct coordinate values, their nonzero differences would be integers (differences of bits), and the maximum and minimum edge sums would differ by at least two. So only one side can vary. A low touching this component selects a nonempty subset of rows and meets all b highs for every selected row, or selects a nonempty subset of columns and meets all a highs for each selected column. The full matrix of ones, if it occurred, can be assigned to either type once.

For any pair of rows, at most one row-type low selects both: otherwise those two lows would share at least (2b≥12) graph highs, which is forbidden. Likewise each pair of columns is selected by at most one column-type low. Let (n_R,n_C) be their numbers, and let (r_i,c_j) count the low selections at individual sites. Every high in this component has induced degree (a+b-2), so each of its low counts is (D=36-a-b). Hence (r_i+c_j=D) for every ij, forcing each r_i to be the same r and each c_j the same c, with (r+c=D). Summing (inom k2≥k-1) over the subset size k of each low of the respective type gives
[
  n_R ge ar-inom a2,qquad n_C ge bc-inom b2.
]
Therefore this complete base needs at least (min(a,b)(36-a-b)-inom a2-inom b2) distinct lows. These cannot include any of the 22 certified dense lows per separate star-20 component.

For (K_{8,9}) the required count is (8cdot19-28-36=88). Four separate star-20 components would require another 88 distinct lows, above the total 172. Thus that profile is impossible; in particular a (K_{8,9}) ordinary base can coexist with at most three star-20 components. The full 31/34 spectral row is not excluded here.
