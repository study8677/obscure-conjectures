# Excluding order 301

Use the [necessary spectral screens](../2026-12-06-orders-296-300-screens/PROOF.md) for the graph of the §8 question in [arXiv:2611.21670v1](https://arxiv.org/abs/2611.21670v1). The two independent enumerations (root multiplicities first, and degree population first) each leave the same single order-301 row: degrees 38 and 40, populations 154 and 147, positive Laplacian roots 1, 35, 43 with multiplicities 4, 125, 171. It remains to exclude this necessary row.

For the Laplacian (L) of such a graph set
[
P=(L-35I)(L-43I)-5J.
]
Since (35cdot43=301cdot5), (P) is 1428 times the orthogonal projector onto the Laplacian eigenvalue one. Thus (Pmathbf1=0), (P^2=1428P), and (LP=P). Let (p_i) be vectors with Gram matrix (P). Their norm squares are 18 on degree-38 vertices (lows), and 20 on degree-40 vertices (highs), by the diagonal of (L^2).

Every entry involving a low is at most 18 by integrality and Cauchy; every entry is at most 20. The eigenvector equation at a vertex of degree (d) gives neighbor pairing sum ((d-1) P_{ii}). If any neighbor had negative pairing, the (d-1) others, each bounded by (P_{ii}), could not reach this sum. So negative off-diagonal entries occur only on nonedges, where (P_{ij}) equals codegree minus five and is at least (-5).

For a column (j) write (U_j=20) if high and 18 otherwise, and define (s_j(x)=(x+5)(U_j-x)) on the interval ([-5,U_j]). These slacks are nonnegative. On a row (i), set (x_j=P_{ij}). Using the row sum and projector identity,
[
sum_j s_j(x_j)
 =14700+13860+2sum_{j	ext{ high}}x_j-1428P_{ii}.
]
The sum over highs is at most (154cdot5) because it is the opposite of the sum over lows. The total slack is therefore at most 1540 for a high row and 4396 for a low row.

For two rows (i,k), put (2g=|p_i-p_k|^2) and suppose (g>0). Then
[
sum_j (P_{ij}-P_{kj})^2=2cdot1428g,qquad
|P_{ij}-P_{kj}|le w=lfloorsqrt{40g}floor .
]
For (x,yin[-5,U_j]) and (delta=|x-y|), one has
(s_j(x)+s_j(y)ge delta(U_j+5-delta)): at fixed difference the sum is concave in the smaller argument and minimized at one of the interval endpoints. Thus, when (w<23), (delta^2le w[s_j(x)+s_j(y)]/(23-w)).

If distinct high vectors had dot at least ten, then (g=20-P_{ik}) would lie in (1,ldots,10). The per-row slack bounds would force (2856g(23-w)le3080w), but the checked integer margins are positive for all ten values. Similarly, a high-low pairing at least ten would have (g=19-P_{ik}in1,ldots,9) and force (2856g(23-w)le5936w), again contradicted by each exact margin.

At a high vertex the total deficit of its neighbor pairings from 20 is precisely 20. Any low or any high of a different vector type costs at least eleven, so at most one such neighbor occurs. There is at least one: forty equal-vector neighbors would give total deficit zero. Thus every high has exactly 39 neighbors in its identical-vector class. Each class induces a 39-regular graph, hence has even size by the handshake lemma. Their total size 147 is odd. This excludes the only row at order 301.

Together with the separate [order-300 closure ledger](ORDER300.md) and the earlier consecutive bound through 299, this excludes every order through 301. The general existence question remains open.
