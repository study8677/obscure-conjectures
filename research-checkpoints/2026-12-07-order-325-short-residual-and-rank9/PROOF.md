# Short residuals and complete nine-site nonbipartite bases

Use the [minimum high degree bound](../2026-12-07-five-spectral-rows-high-minimum-degree/PROOF.md) for the order-325 rows. High vectors have squared norm two, their distinct pair dots are adjacency bits, and the high-induced graph has minimum degree at least six.

## A residual of squared norm at most 3/4 touches no outside highs

Let u be a vector of squared norm at most (3/4) pairing to bits with each high in a union of entire high components. We prove that all those bits are zero. Call the highs paired to one active. Two active highs cannot be nonadjacent, because projecting onto two orthogonal squared-norm-two vectors with dots one costs squared norm one. So the active set is a clique of size t. For (t≥1), its Gram matrix (I+J) gives projection squared norm (t/(t+1)), so (t≤3).

- If (t=3), the entire vector is in the clique span. A nonactive high adjacent to c of those active highs has dot (c/4), so c must be zero. The active highs would have degree two in the union.
- If (t=2), the remaining squared norm of u off the active pair is at most (1/12). A nonactive high adjacent to both active highs has projected dot (2/3) and squared norm (4/3) off the pair span (inverse of the two-high Gram), so its residual cannot cancel more than (1/3). It is impossible. A nonactive high adjacent to just one active high has projected dot (1/3) and also squared norm (4/3) off their span. Equality in Cauchy–Schwarz is required to cancel (1/3). For a fixed adjacency pattern to the two highs this forces the same residual and the same projection for all such nonactive highs, so there is at most one high with that pattern; distinct highs cannot be the same vector. Each active high then has at most two high neighbors.
- If (t=1), call the active high g. The residual (u-g/2) has squared norm at most (1/4). If g has n high neighbors, each pairs to (-1/2) with this residual. The sum of those n high vectors has squared norm at most (n^2+n) (each norm squared is two and each distinct dot at most one); its projection on g has squared norm (n^2/2). Cauchy–Schwarz therefore gives ((n/2)^2≤(1/4)(n^2/2+n)), forcing (n≤2) if n is nonzero.

All possibilities with positive t contradict minimum induced high degree six. This lemma applies to a low residual off a high component, using the union of all other high components, because their spans are orthogonal to the first one.

## Consequence for nine-site nonbipartite bases

Use the [half-integral argument and order-325 parity](../2026-12-07-order-325-nonbipartite-rank-caps/PROOF.md). In an ordinary nonbipartite base of rank nine, a half-integral low has all ±1/2 coordinates and squared projection (9/4). Its residual has squared norm at most (3/4), so by the lemma it has no outside high adjacencies. Its positive-induced edge count is therefore even. The negative sites are independent; since the base order is odd and its degree parity uniform, all degrees are even. The cross-edge count from the negative sites is their degree sum, also even. Thus the number of edges of the base is even.

An order of 34 edges is impossible: the nine-site complete graph has 36 edges and all degrees eight, so two missing edges would have to form a simple even-degree graph, impossible. If the base has 36 edges (complete), choose its half-integral low. There is at most one negative site, so its dot with the component part of P (all-halves coordinates) is at least (7/4). As it has no outside high adjacencies, its residual is orthogonal to every other high component. It therefore needs dot of magnitude at least (3/4) with the residual part of P off **all** high components. Cauchy–Schwarz with low residual squared norm at most (3/4) forces unused squared projection budget at least (3/4).

Thus ranks nine have even order, and their only allowable order above 32 is the complete 36-edge case, which requires at least (3/4) of unused projection budget. Neither full order-325 spectral row is excluded by this lemma.
