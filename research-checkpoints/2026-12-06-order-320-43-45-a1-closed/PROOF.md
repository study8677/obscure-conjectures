# Order 320: degree 43/45 and least root one excluded

Consider the order-320 row with positive roots \(1,40,48\), low degree 43, high degree 45 and 146 highs. The projector Gram \(P=(L-40I)(L-48I)-6J\) has rank four, norm squares 22/24 and satisfies \(P^2=1833P,\ P\mathbf1=0\). We exclude the full row.

## A maximum-volume basis with at most one high

Let \(A\) be the low-vertex frame operator. The full frame operator is \(SI\) with \(S=1833\), while \(\operatorname{tr} A=174\cdot22>2S\). By Cauchy–Binet the sum of squared volumes of bases with at most one high vector is the sum of the constant and linear coefficients of \(\det(A+x(SI-A))\). Dividing by \(S^4\), these two coefficients give the probability of at most one failure in four independent Bernoulli trials with success probabilities the normalized eigenvalues of \(A\). The expected failure count is \(4-\operatorname{tr}(A)/S\). Markov's inequality gives the volume-square sum at least \(S^3(\operatorname{tr} A-2S)/2\). Therefore a maximum-volume such basis has determinant at least
\[
\left\lceil \frac{1833^3(174\cdot22-2\cdot1833)}{2\left(\binom{174}{4}+146\binom{174}{3}\right)}\right\rceil =3063.
\]
The change-of-column determinant shows that all coordinates of another low in this basis have magnitude at most one. For a high the bound applies to the coefficient of the existing high column when one is present, and to all coefficients otherwise; those replacements preserve the at-most-one-high rule. The [integral lattice determinant-squareclass argument](../2026-12-06-order-304-three-small-rank/PROOF.md) still applies to each full-rank basis.

## Exhaustive basis census and scalar exclusion

Order low columns before the possible high and use lexicographic canonicalization among type-preserving permutations. The first off-diagonal entry \(G_{01}\) is between \(-6\) and 21: the first two basis vectors are lows of norm square 22, the lower bound is from nonnegative codegree and the upper bound is strict Cauchy from their independence. The replay partitions all bases by this first entry, including every integer in that range. The generator enumerates all positive definite basis Grams in each slice, applies the determinant and squareclass tests, and enumerates low/high code vectors with the projector integer pairing bounds, norm equations, coordinate constraints, and all three projector Cauchy pair tests. A code is its tuple of four products against the basis. The basis-vector codes themselves are included as possible repeated codes in the subsequent necessary tests. Exactly 466,502 basis rows are emitted across the 28 slices.

The scalar filter is the [same moment screen used in the degree-36/37 exclusion](../2026-12-06-order-320-36-37-a4-closed/PROOF.md). For each nonzero direction \(u\in\{-1,0,1\}^4\) up to overall sign, its true pairing sum is zero and squared sum is \(1833u^{\mathsf T}Gu\). Subtract the known basis entries. Separately for low and high codes the filtered directional values \(x\) lie within \([\ell,h]\), so \(x^2\le(\ell+h)x-\ell h\). Using the two class counts, their fixed total first moment and the possible range of the first moment within each class gives an exact upper bound on the remaining second moment. Some direction fails for every emitted basis across all slices. Each slice has zero residual and every rejection is scalar; no floating-point optimizer is needed.

The maximum-volume basis necessarily belongs to one of these exhausted slices. This excludes the entire stated spectrum. Five other spectra at order 320 remain open; the full graph problem is unresolved.
