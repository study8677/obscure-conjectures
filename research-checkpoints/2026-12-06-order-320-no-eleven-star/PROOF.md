# A size-eleven star is impossible in both remaining rows

Use the order-320 degree-37/38 row (roots 4,32,40) or degree-45/46 row (roots 4,40,48), which now have only odd star bases, by their [37/38](../2026-12-06-order-320-37-38-a4-only-odd-stars/PROOF.md) and [45/46](../2026-12-06-order-320-45-46-a4-only-odd-stars/PROOF.md) reductions. Let \(a=4<b<c\) be the positive roots, \(P=(L-bI)(L-cI)-(bc/320)J\) and \(Q=cI-L\). Write \(p_H,p_L\) for the \(P\) diagonals and \(M\) for the mixed pairing upper bound (respectively \(22,18,19\) or \(28,24,25\)).

At an 11-star the mixed degree \(k=c-12\) uses at least \(3k\) units of the high deficit budget \(4p_H\), leaving exactly four. In the ten-neighbor high clique, at least six neighbors of each high therefore have equal \(P\)-vectors to it. Every equality class has size at least seven, so the entire star is a single class. Let \(p_*\) denote its shared \(P\)-vector. At any incident low, its integral pairing \(\alpha\) to \(p_*\) is in \([M-4,M]\); moreover all lows together spend at most 44 of the extra mixed budget, counted with their multiplicities of hits \(r\) in this star. In particular \(\sum_{\rm low}r(M-\alpha)\le44\).

Realize \(Q\) as a Gram and its frame space as the orthogonal sum of last, middle and center spaces, with frame eigenvalues \(c-a,c-b,c\). Denote by \(R\) the projection onto the \(c-a\) space. Then \(P_{uv}=(b-a)\langle Rq_u,Rq_v\rangle\). The center \(g\) has square \(C=320/c\); let \(g_1\) be its projection onto the 11-star span. It is \(11/12\) times the mean high vector there, has square \(\gamma=11/12\), and \(\langle Rg_1,Rg_1\rangle=\nu=\gamma^2 p_H/(b-a)\). The middle-space projection of \(g_1\) has square \(D=\gamma-\gamma^2/C-\nu>0\), since its center projection is \((\gamma/C)g\).

All local star contrast vectors (the span of high differences) lie in the middle space, since the \(P\)-vectors coincide and the center pairings coincide. They are orthogonal to the middle projection of \(g_1\). A low with \(r\) hits on this star has projection square \(r-r^2/11\) in those contrasts (their Gram form on coefficient vectors summing to zero is the identity). Its product with the middle projection of \(g_1\) is exactly
\[
r/12-\gamma/C-\gamma\alpha/(b-a),
\]
by subtracting its center and \(R\) products from its product \(r/12\) with \(g_1\). The low's full square in the middle space is \(U=3-1/C-p_L/(b-a)\). Hence a necessary condition is
\[
r-r^2/11+\frac{(r/12-\gamma/C-\gamma\alpha/(b-a))^2}{D}\le U .
\]
The exact check tries all \(\alpha\in[M-4,M]\). This leaves sizes \(8,9,10,11\) in both rows and, in the second row, a size-eight low costs at least four of the extra budget at each of its hits (so at most one such low occurs).

The total low incidence is \(11k\). For any high pair in the 11-star their common-neighbor count is exactly 30 or 38, by the shared high \(P\)-vector and the adjacent codegree identity. Nine of the common neighbors are other highs, so the ordered coactivation sum \(\sum r(r-1)\) is exactly \(11\cdot10\cdot21=2310\) or \(11\cdot10\cdot29=3190\), respectively. The replay enumerates the counts of the four possible positive sizes under these two constraints and the 44-unit extra budget, leaving no solutions in either row.

After this exclusion each star has odd size at least thirteen. The existing caps are 23 in 37/38 and 29 in 45/46; the respective totals 72 and 60 force exactly four stars. The replay lists the surviving size profiles under these necessary conditions. Neither full spectrum is claimed excluded.
