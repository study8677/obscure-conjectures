# Low-heavy maximum-volume bases for two order-300 spectra

The remaining rows are identified in the [exact order-300 ledger](../2026-12-06-order-300-residual-roster/PROOF.md). We restrict the basis selection in the [maximum-volume Gram method](../2026-12-06-order-245-five-exclusions/PROOF.md), without dropping any realizable graph. Let the rank-four least-positive-eigenspace projector be scaled to a Gram frame with total frame matrix \(SI_4\); the summands on low and high vertices are \(A\) and \(B\), so \(A+B=SI_4\) and both are positive semidefinite.

* **Degrees 27/28, 24 highs, roots 6/20/30.** The unscaled integral frame has \(S=336\), high squared norm ten and low squared norm four. The trace of \(B\) is 240, so \(A\) is positive definite. For eigenvalues \(\beta_i\) of \(B\), the product \(\prod_i(1-\beta_i/S)\) is at least \(1-\sum_i\beta_i/S\), since all \(\beta_i/S\) are nonnegative and their sum is below one. Thus \(\det A\ge 336^3(336-240)\). By Cauchy–Binet, the largest determinant of a Gram basis of four lows is at least \(\det A/\binom{276}{4}\), hence at least 16 as an integer. For that maximum-volume basis every low replacement coefficient has absolute value at most one; highs retain just the Cauchy bounds. Exhaustive integer enumeration with this restriction gives 659 bases.

* **Degrees 21/22, 44 highs, roots 5/15/24.** Scale the frame by five in Gram units, so \(S=950\), low squared norm nine and high squared norm 34. Write \(\lambda_i\) for the eigenvalues of \(A\). The coefficients of \(\det(zA+B)\) count Gram minors by number of lows by Cauchy–Binet; divided by \(S^4\) they are the distribution of the sum \(X\) of four independent Bernoulli variables of success probabilities \(\lambda_i/S\). Thus \(\mathbb{E}X=256\cdot9/950\); the pointwise bound \(X\le2+2\,\mathbf1_{X\ge3}\) gives
\[
  S^4\,\Pr(X\ge3)\ge S^3(256\cdot9-2S)/2.
\]
There are \(\binom{256}{4}+44\binom{256}{3}\) four-vertex choices with at least three lows. The best Gram determinant among these choices is therefore at least 585. Bound a replacement coefficient by one only when that replacement preserves the condition of at least three lows. Other coordinates retain the Cauchy bounds. Enumerating gives 129 bases.

The same exact positive-definiteness, integrality and determinant divisibility tests as in the prior maximum-volume method apply. The scripts reproduce the two rosters and their exact hashes. No basis is excluded solely because of this accounting checkpoint.
