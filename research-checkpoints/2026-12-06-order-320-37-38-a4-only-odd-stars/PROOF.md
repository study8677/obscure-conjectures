# No even high component in the order-320 degree-37/38 row

Use the [double-star projection reduction](../2026-12-06-order-320-double-star-projection/PROOF.md) for the row with roots \(4,32,40\) and 72 highs of degree 38. It leaves only smaller degrees one and two. Endpoint parity agrees along every edge, so a connected base is either a star (all smaller degrees one, larger degree odd), or all smaller degrees two with larger degrees in \(\{14,16,18,20,22\}\). We exclude the latter.

Let \(m\) be the number of larger hosts and \(t\) the number of smaller hosts in this base. Then \(m\le5\), its high population is \(2t\), and \(t\ge7m\). Realize the high \(Q=40I-L\) vectors by the bipartite edge roots. On a projected low choose the gauge with minimum larger coordinate zero. Larger-coordinate differences are integral by traversing the connected base. If their range were at least two, there would be two disjoint collections of at least fourteen smaller neighbors with values separated by at least one. In every gauge shift their squared norm is at least seven (use the two group means), exceeding the allowed three. Thus the larger coordinates \(x_i\) are binary, and smaller coordinates \(y_j\) lie in \(\{-1,0,1\}\).

Let \(u\) be the number of larger ones, \(f\) the number of smaller minus ones, and \(p\) the count of smaller ones. A minus one requires the two neighbors to be selected, and none of the at least fourteen neighbors of a larger zero can be negative. Thus \(f\le t-14\). The local norm is
\[
u+f+p-(u+f-p)^2/(m+t).
\]
For \(z=u+f\) this is at least \(z-z^2/(m+t)\); the difference is \(p(1+(2z-p)/(m+t))\ge0\). The checked component size bounds show the latter norm exceeds three for every possible \(z\ge4\). If \(u=3\) then \(m\ge4\) and \(f=0\); a positive \(p\) already violates the local norm. For \(p=0\), the residual-center term \((1-3t/(m+t))^2/[8-mt/(m+t)]\) added to \(3-9/(m+t)\) exceeds three as well. Thus \(u\le2\), and every low with a minus one has a double selection and at most one minus one.

Fix a pair of larger axes. Two lows selecting both have at least \(d_i+d_j-4\ge24\) common highs in their two large stars: only up to two hits can be lost from either low because it has at most one minus one. They must be adjacent, since the low nonedge common-neighbor cap is 22. There cannot be three such lows, since they would form a clique and supply a common low in addition to at least 24 common highs, exceeding the low edge cap 24. Thus at most two lows select each fixed pair. At most \(2\binom m2\) smaller axes therefore see any minus-one coordinate. There are at least two unaffected smaller axes, since \(t\ge7m\) and \(m\le5\).

Let \(F_i\) be the number of lows selecting larger host \(i\), and \(\rho_j=\sum_\ell y_{\ell,j}\). Mixed degree at mark \((i,j)\) gives \(F_i+\rho_j=38-d_i\). Connectedness implies that all \(d_i+F_i\) are equal, and hence all \(\rho_j\) equal some \(\rho\). On two unaffected smaller axes the low coordinates are binary and have \(\rho\) ones each. The associated difference vector in the \(Q\) frame has square two, is orthogonal to the center, and receives four units of frame quadratic form from the high vectors (each smaller host has degree two). The frame's smallest positive eigenvalue eight therefore requires at least twelve units from lows. Thus \(2\rho\ge12\).

Consider the paired highs on one unaffected smaller axis whose larger endpoints have degrees \(d_i,d_k\). They have zero common highs and \(z\ge\rho\ge6\) common lows: every low with \(y_j=1\) hits both. Their adjacent \(P\)-pairing is \(z-8\), and the \(P\)-square of either high is 22. Each paired high spends \(30-z\) deficit units on this other high, and at least three per mixed neighbor. With mixed degree \(38-d_i\) and total budget 88, the extra for its mixed neighbors is at most \(3d_i+z-56\), and similarly at the other high.

A common low has \(P\)-square 18. Its two \(P\)-pairings sum to an integer at most \(\lfloor\sqrt{18(28+2z)}\rfloor\) by Cauchy on the sum of the two high vectors. Since each mixed pairing is at most 19, their combined deficit beyond the basic three per edge is at least \(38-\lfloor\sqrt{18(28+2z)}\rfloor\) for this low. Summing over their \(z\) common lows gives a contradiction: for every \(d_i,d_k\in\{14,16,18,20,22\}\) and \(6\le z\le38-\max(d_i,d_k)\), the exact replay checks
\[
z\left(38-\lfloor\sqrt{18(28+2z)}\rfloor\right)>3(d_i+d_k)+2z-112 .
\]
Thus no even component is possible. This leaves odd stars, not an exclusion of the entire spectrum.
