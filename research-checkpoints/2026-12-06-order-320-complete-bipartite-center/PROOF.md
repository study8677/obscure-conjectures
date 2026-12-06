# A global center bound strengthens the complete-base obstruction

Use all notation and the deficit inequality from the [local mask-and-deficit screen](../2026-12-06-order-320-complete-bipartite-budgets/PROOF.md). Its local squared norm allowed a mask of size \(r\) when \(r-r^2/(A+B)\le3\). The full \(Q\) frame also contains the known center, which strengthens that bound.

Represent \(Q\) by vectors \(q_i\). Since \(Q\mathbf1=c\mathbf1\), the vector \(g=c^{-1}\sum_i q_i\) pairs to one with every vertex and has squared norm \(320/c\). In the projection to a complete \(K_{A,B}\) line-base span, its coordinates are \(B/(A+B)\) on the \(A\)-side and \(A/(A+B)\) on the \(B\)-side. Indeed they sum to one on all edge roots and lie perpendicular to the signed part-indicator, which spans the orthogonal complement of those roots. The resulting center square is \(AB/(A+B)\). If this exceeds \(320/c\), no such base can occur.

For a row mask of size \(r\) the product of its local projection with the local center is \(rB/(A+B)\): the representative indicator has this product, and the removed gauge component is orthogonal to the center. The analogous product for a column mask is \(rA/(A+B)\). The residual center square is \(g_* = 320/c-AB/(A+B)\). If \(g_*=0\), the appropriate local product must equal one. If \(g_*>0\), in the row case Cauchy on the complement of the base span gives the necessary inequality
\[
r-\frac{r^2}{A+B}+\frac{(1-r B/(A+B))^2}{g_*}\le3.
\]
The column case replaces \(B\) in the numerator by \(A\). The replay computes the two maximum mask sizes from these tests, then applies the same exact projector deficit inequality to every incidence split as in the preceding checkpoint. If a side has no legal nonempty mask it must have zero mixed incidence; the test includes this condition.

For the \(K_{4,8}\) example in the 37/38 row, the maximum row and column mask sizes are three and five. The mark has 28 low neighbors and high deficit allowance four. For \(r+s=28\), the lower bound becomes \(r+\max(0,-28+3s)\), whose exact minimum is 19, so this component is impossible.

Compared with the preceding screen the number of excluded row-and-shape combinations increases from 62 to 92, split as 18, 14, 18, and 42 by spectrum. The survivors of this necessary test all have \(A\le3\). These are shape restrictions, not complete exclusions of the four spectra.
