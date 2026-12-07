# Degree 20 is impossible on non-star even sides of size at most seven

Use the [order-324 degree-31/34 rank-five setup](../2026-12-07-order-324-31-34-odd-component-efficiency/PROOF.md), the [private-leaf bounds](../2026-12-07-order-324-31-34-private-leaf-caps/PROOF.md), and the [common-neighbor constraints](../2026-12-07-five-spectral-rows-site-intersections/PROOF.md). In an ordinary connected bipartite base, assume the even-degree side has size a between two and seven. It has maximum degree at most 20; we exclude degree 20. The star case on a one-site side is not covered.

Let i be an even-side site of degree 20. Its incident edges form a clique of 20 graph highs. A *private* high in the clique comes from an edge to a base neighbor of degree one. There are at least 17 private highs, since each nonprivate base neighbor has odd degree at least three, uses at least two other sites of i's side, and no such site can share two neighbors with i. There is at least one nonprivate neighbor as the base is connected and the even side has another site. The clique thus has between one and three nonprivate highs.

## Dense clique neighbor counts

Write b for a low's count of high neighbors inside the 20-clique. The clique Gram matrix is (I+J), so the projected squared norm is (b-b^2/21≤5), giving either (b≤8) or (b≥13). In addition every high–low pair shares at most 14 graph neighbors when nonadjacent and 16 when adjacent: the PSD matrix (Q^2-9Q) has diagonal 20 on highs and 11 on lows, and its entry there is the common-neighbor count minus twice the adjacency indicator. Its absolute value is at most (sqrt{220}<15). If (15≤b<20), a nonadjacent clique high shares b highs with the low, impossible. If (b=20), each adjacent clique high shares nineteen highs with it, also impossible. Thus only (b=13,14) can be dense.

Let g be the high represented by a base edge from an outside site to a nonprivate neighbor of i. It has exactly one adjacency to the clique, at the edge from that neighbor to i. Orthogonal projection to the clique span gives for any low of count b the projected dot with g equal to (arepsilon-b/21), with (arepsilonin{0,1}); this follows from the inverse (I-J/21). For (b=13), the low squared residual norm after projection is (1/21). The squared residual norm of g is at most two, so the full dot differs from (arepsilon-13/21) by at most (sqrt{2/21}). Its distance from each allowed full dot 0 or 1 is at least (8/21>sqrt{2/21}). Thus (b=13) cannot occur, and every dense low has exactly fourteen clique neighbors.

## At least twelve dense neighbors at every private high

Fix a private high v. It has nineteen high neighbors (all in the clique) and fifteen low neighbors, whose induced subgraph is F. For any low w adjacent to v with b clique neighbors, the common neighbors of v,w consist of (b-1) highs and (deg_F(w)) lows. Hence (deg_F(w)≤17-b). The triangles at v required by (2T=697+3h) number 377, of which 171 use two other highs. All the rest count as (sum_{win F}(b_w-1)+e(F)). Each w contributes at most ((b_w+15)/2) to this sum by the degree bound, which is at most (23/2) for a sparse w and (29/2) for a dense w. If t is the dense count, then (206≤345/2+3t), so (t≥12).

## At most thirteen dense lows in the clique

Two dense lows have b=14 and squared residual norm (1/3). If their overlap on clique highs is c, their dot within the clique span is (c-196/21=c-28/3). The full dot, a bit, can differ from this by at most (1/3). Thus a nonadjacent dense pair shares exactly nine clique highs, and an adjacent pair exactly ten. Every edge among dense lows is therefore seen at at least seven private highs (at most three shared clique highs are nonprivate). At a private high seeing a dense low w, its degree in F is at most (17-14=3). Summing over private highs adjacent to w, of which there are at most fourteen, counts each dense neighbor of w at least seven times. Hence each dense low has at most (14cdot3/7=6) dense neighbors.

Let n>0 be the total dense count and (t_j) count dense lows meeting clique high j. Then (sum_j t_j=14n). Counting dense pairs once for each shared clique high yields
[
  sum_j t_j^2 = 14n+18inom n2+2e_D le 9n^2+11n,
]
using (2e_D≤6n) for the induced dense edge count. Cauchy–Schwarz on the twenty high positions gives (196n^2≤20(9n^2+11n)), hence (n≤13). The clique therefore receives at most (14cdot13=182) dense incidences, but its at least seventeen private highs alone need (17cdot12=204). This contradiction rules out degree 20 on the even side in question, so its degrees are at most 18. No whole spectral row is excluded here.
