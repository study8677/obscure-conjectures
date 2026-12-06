# The 45/46 row cannot contain a 13-star

The [star-only](../2026-12-06-order-320-45-46-a4-only-odd-stars/PROOF.md) and [no-eleven](../2026-12-06-order-320-no-eleven-star/PROOF.md) reductions apply. At a 13-star the high mixed degree is 34, so the high-neighbor deficit budget left after minimum mixed costs is \(112-3\cdot34=10\). Among twelve high neighbors, at least two thus share the mark's \(P\) vector. Partition the star into equality classes of sizes \(s_1,\dots,s_g\ge3\). If two class vectors had deficit at least two, the sums of high-neighbor deficits from one high in each would be at least \((13-s_i+s_j)+(13-s_j+s_i)=26>20\). Hence all distinct class pairings equal 27, and the class \(P\) Gram is \(I+27J\). The extra mixed budget for a high from class \(i\) is at most \(10-(13-s_i)=s_i-3\).

Write \(Q=48I-L\), \(C=20/3\), and use the \(Q\)-frame space split into least-root, middle-root, and center spaces as in the no-eleven proof. For a low write \(r_i\) for its hit count in class \(i\), and \(\alpha_i\) for its integral \(P\) pairing to the common vector of that class. By Cauchy, \(-25\le\alpha_i\le25\); when \(r_i>0\), \(\alpha_i\ge25-(s_i-3)\). The low's square in the least-root space is \(24/36\). The projection there onto the class-anchor span has square
\[
\frac1{36}\left(\sum_i\alpha_i^2-\frac{27(\sum_i\alpha_i)^2}{1+27g}\right).
\]
This is obtained by inverting \(I+27J\), with the scaling from \(P\) to \(Q\).

The low's square in the middle space is \(3-1/C-24/36\). The local contrasts within class \(i\) lie in the middle space, because the \(P\)-vectors and center products of the class coincide, and cost \(r_i-r_i^2/s_i\). They are mutually orthogonal and orthogonal to the middle-space class means. The \(Q\) Gram of the class means is \(J+\operatorname{diag}(1/s_i)\); subtracting their least-root and center projections gives the middle-space Gram
\[
D+\gamma J,\quad D=\operatorname{diag}(1/s_i-1/36),\quad \gamma=1-27/36-1/C=1/10.
\]
The low's products with those middle-space means are \(\beta_i=r_i/s_i-\alpha_i/36-1/C\). Accordingly its minimum projected middle-space square is the sum of the contrast costs and \(\beta^\top(D+\gamma J)^{-1}\beta\). The checker computes the inverse quadratic form by the rank-one formula, keeping only low types within both square budgets. It may use these same tests on a prefix of classes, since each tests an orthogonal projection onto a subspace of the full tested space. It also discards zero-hit types, which make zero contributions to all later incidence bounds.

For any such type the computed least-root and middle-root projections and the center product specify a projection completely once the identities of the hit vertices are fixed. Let \(q\) be their total square. Each fixed pattern with \(q>1\) has multiplicity at most \(\lfloor2/(q-1)\rfloor\), by the sum-of-vectors projection inequality in the [mask-capacity argument](../2026-12-06-order-320-complete-bipartite-mask-capacity/PROOF.md). The capacity 260 always applies. Thus the total population of one type is bounded by this multiplicity times \(\prod_i\binom{s_i}{r_i}\).

For each class, total incidence is \(34s_i\), and ordered common-low incidence is \(27s_i(s_i-1)\) since two highs with equal \(P\) have codegree 38 and eleven other highs. For distinct classes the common-low total is \(26s_i s_j\) by their codegree 37. The extra mixed deficit in class \(i\) is at most \(s_i(s_i-3)\). For nine partitions the replay verifies an integer contradiction by combining these equalities and upper bounds with population capacities, using the signed-equality and nonnegative-inequality multipliers of the [reflected-center proof](../2026-12-06-order-320-complete-bipartite-center-reflection/PROOF.md).

In the one-class partition the single mean and contrast bound specializes to the no-eleven calculation with 13 in place of eleven and extra budget ten. The exact arithmetic yields \(r\ge11\) on every nonzero mask. This would give at least ten ordered coactivations per hit, whereas the required ratio is \(12\cdot27/34<10\). Thus that partition is also excluded.

With neither size 11 nor 13, four odd sizes summing to 60 must all be 15. That final profile is not decided here.
