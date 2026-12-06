# Excluding the degree-45/46 root-1 spectrum at order 294

The [order-294 necessary ledger](../2026-12-06-orders-291-295-screens/PROOF.md) includes roots 1,42,49 with multiplicities 4,101,188 and 228 highs. Its least-eigenspace projector multiplied by (42−1)(49−1) is the integral matrix P=(L−42I)(L−49I)−7J of rank four. The Gram vectors of P have squared norm 26 at lows and 27 at highs, sum to zero, and their coordinate functions satisfy the 1-eigenequation of L.

For a vector v of either norm, each adjacent deficit ||v||²−v·w is nonnegative: for a low paired with a high, the Cauchy–Schwarz upper bound sqrt(26·27) rounds down to 26 because the pairing is integral. The sum of these adjacent deficits equals ||v||². A nonedge has Gram entry equal to codegree minus seven, so a pairing below −7 must be an edge. Such an edge would spend more than the whole deficit budget. Thus every Gram entry is at least −7.

## Bounding a positive-dependence anchor

By Carathéodory's theorem, the zero vector lies in the convex hull of at most five actual vertex vectors. Choose a minimal such set with positive coefficients p_i summing to one; it is affinely independent. If its Gram is G, pairing the zero relation with anchor i gives 0≥33p_i−7, because every squared norm is at least 26 and every other pairing at least −7. Hence p_i≤7/33 and there must be five anchors. They span rank four. Moreover each p_i≥5/33 and every pair has p_i+p_j≥12/33 (subtract the maximum sum of the remaining three weights from one).

Write the off-diagonal anchor entries as −7+e_ij, with nonnegative integral e_ij. Summing the five equations of the positive dependence gives
`Σ_i (G_ii+7)p_i + Σ_(i<j) e_ij(p_i+p_j)=35`.
The first term is at least 33. Thus Σe_ij≤2/(12/33), so the sum of the ten nonnegative integer increments is at most five. Permute the five labels to put the norm-27 anchors first. The replay enumerates the six choices for that count and every increment list of total at most five. An actual anchor matrix must be singular, with one-dimensional kernel of all-positive sign. The checker tests its determinant and computes a null vector by cofactors in one row. An actual Gram of rank four with all-positive kernel cannot have that row of cofactors zero (the adjugate is a nonzero multiple of the kernel vector times its transpose). There are 38 labeled matrices meeting the tests. In all of them the positive kernel is the all-ones line; up to permutations preserving the diagonal values there are six matrices.

## Exhausting vertex types

For each canonical matrix, use the first four anchors as a basis. They are independent because the unique relation among all five uses every anchor. A vertex has integer pairings x_i with the anchors, each at least −7 and at most the Cauchy–Schwarz integer bound. The fifth pairing is minus the other four, because the anchor sum is zero. The squared norm is xᵀG₄⁻¹x for the first four pairings. Compute the exact adjugate of G₄. Enumerate the first three pairings and solve the resulting integral quadratic for the fourth, for each of the two allowed squared norms. Check all five pairings against their bounds. This exhausts its possible type. The exact result for every one of the six bases is that the only possible vectors are the five anchor vectors themselves.

The sum of all 294 vertex vectors is zero. Since the unique relation between these five types has equal coefficients, the total multiplicities of the five types must be equal. But 294 is not divisible by five. This contradiction eliminates the spectrum.
