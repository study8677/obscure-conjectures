# The odd ordinary bipartite site-degree cap is 15 in the 325 degree-36/37 row

Use the [parity, local-common-neighbor, and projection bounds](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md) and [ordinary site intersection bound](../2026-12-07-five-spectral-rows-site-intersections/PROOF.md). The preceding odd site cap was 19, and all high-induced degrees are at least six. We rule out hub degrees \(s=17,19\).

## Sparse and dense marks

The \(s\) highs at a hub form a clique. Its Gram matrix is \(I+J\). A low with \(b\) neighbors in the clique has squared projection \(b-b^2/(s+1)\), so \(b\le3\) or \(b\ge s-2\). The case \(b=s-2\) is impossible by even high-neighbor parity. To prove this, its squared residual off the clique span is \(9/(s+1)\). A high outside the clique has either zero or one common base endpoint with the clique's edges in the sense of touching zero or one clique high: in an ordinary bipartite base an edge not incident with the hub can share its opposite-side endpoint with at most one of the hub's edges, and other components are orthogonal.

For an outside high touching a single clique high, its projected dot with the low is \(\varepsilon-(s-2)/(s+1)\), where \(\varepsilon\) is the bit at that clique high. The outside high's squared residual is \(1+1/(s+1)\). The residual dot is bounded in absolute value by \(3\sqrt{s+2}/(s+1)\), which is strictly less than \((s-2)/(s+1)\) for \(s=17,19\). If \(\varepsilon=0\), this makes the full dot negative, so \(\varepsilon=1\) is required; with that bit the full dot cannot reach one. A clique-orthogonal outside high likewise cannot be adjacent to the low for \(s=19\) by strict Cauchy–Schwarz. For \(s=17\), equality would force the low residual to be half that high \(g\). Choose a high neighbor \(g'\) of \(g\), necessarily outside the clique. Its low dot would be \(1/2\) if clique-orthogonal and \(1/2+3/(s+1)\) if not, since the connector bit has already been forced. Neither is an adjacency bit. Thus there are no outside high neighbors for \(b=s-2\), an odd count. Every dense low therefore has \(b=s-1\) or \(s\); every other low is sparse with \(b\le3\).

## Count at a private high

Suppose the hub has a degree-one base neighbor. The corresponding private high \(g\) has exactly the other \(s-1\) clique highs as its high neighbors and \(N=38-s\) low neighbors. Its required triangle count is \((902+s-1)/2\), and exactly \(\binom{s-1}{2}\) of those use two highs. Among its \(N\) low neighbors let \(d\) be the number of dense lows and \(u\) their number with \(b=s\). Given another clique high, it shares at least \(s-2\) highs with \(g\), and two adjacent highs share at most 28 graph neighbors in this row. So the common low capacity for \(g\) and each other clique high is at most \(30-s\). Every dense neighbor of \(g\) touches at least \(s-2\) of these other highs, yielding
\[
d(s-2)\le(s-1)(30-s).
\]
In particular \(d\le13\) at \(s=17\) and \(d\le11\) at \(s=19\). The mixed triangle count is at most \(2(N-d)+(s-2)d+u\).

Write \(E_D\) for the number of edges among the \(d\) dense neighbors of \(g\), and \(X\) for edges between those dense neighbors and the other \(N-d\) lows adjacent to \(g\). For any two dense lows the clique gives at least \(s-2\) common highs, plus one for each of those two lows being universal in the clique. Distinct lows share at most 18 common graph neighbors when nonadjacent and at most 21 when adjacent. In the low graph therefore the number of wedges whose endpoints are both dense is at most
\[
(20-s)\binom d2+3E_D-u(d-1).
\]
Here the common low bound is counted only within \(g\)'s \(N\) low neighbors, a relaxation. The number of these wedges is at least
\[
W(d,2E_D)+W(N-d,X),
\]
where \(W(k,t)\) is the minimum of \(\sum_{j=1}^k\binom{x_j}{2}\) over nonnegative integers summing to \(t\). It is computed by making the integers differ by at most one, since transferring one from a larger to a smaller integer lowers the sum whenever they differ by at least two. Hence low-low triangles at \(g\) are at most \(E_D+X+\binom{N-d}{2}\), subject to the wedge inequality.

The Python replay enumerates \(s,d,u,E_D,X\) in these bounds. The Lean replay enumerates the same \(s,d,u,E_D\) ranges, but tests the smallest \(X\) at which the triangle bound could reach the required count. This is sufficient since \(W(N-d,X)\) is nondecreasing. Even maximizing the triangle upper bound gives a deficit of at least seven for \(s=17\) and at least 21 for \(s=19\). Thus no degree-17 or degree-19 hub in an ordinary odd bipartite base can have a degree-one neighbor.

## Finish with the projection budget

If such a hub has no degree-one neighbor, all its neighbors have odd degree at least three. Since the hub has degree at least ten, no other site on its side can share more than one of its neighbors (the ordinary site intersection bound). The hub side therefore has at least \(1+2s\) sites by counting distinct endpoints of two-step paths, and the opposite side at least \(s\). In an ordinary bipartite component with sides of size \(a,b\), the projected squared cost of the common vector is \(ab/(a+b)\). This is increasing in each argument; here it is at least \(s(1+2s)/(1+3s)\). For \(s=17,19\) this exceeds the whole graph budget \(325/39=25/3\). Neither degree is allowed. Thus the odd ordinary base has maximum degree at most 15 in this row.
