# Excluding the full 16-high minimum-cost E6 section

Use the [minimum E6 section](../2026-12-07-order-325-minimum-e6-section/PROOF.md). At minimum cost \(4/3\), the only order above 12 permitted by even induced-degree parity is the 16-root full section. We rule out that section in both order-325 rows.

## The parity-cube coordinates

The exact replay regenerates the E6 roots and the 54 minimum-cost choices of the projected common vector. In each of their dot-one sections it matches the 16-root Gram graph to the graph on the 16 length-five sign vectors \(\varepsilon\) with \(\prod_i\varepsilon_i=1\), with adjacency at Hamming distance two. The replay checks the entire bijection, including nonedges, for every section. This is an equality of Gram matrices with the vectors
\[
g_\varepsilon=\tfrac34 P_U+\tfrac12\varepsilon,\qquad
\|P_U\|^2=\tfrac43,
\]
where the sign coordinates are in a five-dimensional space perpendicular to \(P_U\). Indeed their distinct dots are \(2-d_{\rm Ham}/2\), zero or one, and their norms are squared two. The common vector in the span is unique because it pairs to one with all the spanning high roots. All 16 highs have induced degree ten.

The bit evaluations of any low projection on the sign cube have the form \(f(\varepsilon)=c+\sum_i b_i\varepsilon_i\). Since \(f^2=f\), every pair coefficient \(2b_ib_j\) vanishes. To justify comparing coefficients, the constant, five single-coordinate characters and ten two-coordinate characters are linearly independent on the even-parity sign cube: two distinct indexed sets of size at most two have symmetric difference of size one to four, whose character has zero sum by flipping one coordinate in that difference and one outside it. Thus \(f\) is constant zero or one, or selects one sign of a single coordinate (a nonconstant such form has its two values exactly zero and one). The projected vector is respectively \(0\), \(P_U\), or \(P_U/2\pm e_i\), with \(e_i\) a coordinate unit vector perpendicular to \(P_U\).

## Low-neighbor count

Call a low with projection \(P_U\) universal. Its residual squared norm is \(5/3\); residuals of two such lows have mutual dot at most \(-1/3\), because their projection dot is \(4/3\) and full dot at most one. If there were \(b\) universal lows, the squared norm of their residual sum would be at most \(b(6-b)/3\). Thus \(b\le6\), and equality \(b=6\) would force zero sum. This is impossible since each has dot \(1-4/3=-1/3\) with the part of the common vector off the component. Hence \(b\le5\).

For each coordinate \(i\) write \(t_i^+,t_i^-\) for the counts of the two sign selectors. Every high has the same number of low neighbors (its full degree minus ten), so the function \(b+\sum_i t_i^{\varepsilon_i}\) is constant on the parity cube. Independence of the singleton characters gives \(t_i^+=t_i^-=t_i\). For fixed \(i\), let \(R_+,R_-\) be the sums of residual vectors in the two groups. A same-sign group's projection dot is \(4/3\), so each sum has squared norm at most \(t_i(6-t_i)/3\), as above. Across opposite signs the projection dot is \(-2/3\); every full dot is nonnegative, so every residual cross dot is at least \(2/3\). Cauchy–Schwarz gives
\[
2t_i^2/3\ \le\ \langle R_+,R_-\rangle\ \le\ t_i(6-t_i)/3.
\]
Thus \(t_i\le2\), including \(t_i=0\). Every high can then have at most \(5+5\cdot2=15\) low neighbors. The required number is 23 or 27. The full section is impossible in both rows, leaving at most twelve highs at minimum E6 cost.
