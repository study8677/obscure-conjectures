# Exact exclusion of the order-320 degree-36/37 least-root-four spectrum

The [remaining roster](../2026-12-06-order-320-nine-small-rank/PROOF.md) includes the row with positive roots \(4,30,40\), multiplicities \(4,82,233\), and 276 vertices of degree 37, leaving 44 vertices of degree 36. This packet excludes that row only.

## Finite Gram reduction

Use the [integral tight-frame reduction](../2026-12-06-order-304-three-small-rank/PROOF.md). The rank-four Gram
\[
P=4(L-30I)(L-40I)-15J
\]
has diagonal entries 33 and 49 for the two respective degree classes, and satisfies \(P^2=3744P\) and \(P\mathbf 1=0\). The frame operator of the 276 high vectors is bounded by \(3744I\) and has trace \(276\cdot49>3\cdot3744\). They span \(\mathbb R^4\). A maximum-volume basis among high vectors has Gram determinant at least
\[
\left\lceil\frac{3744^3(276\cdot49-3\cdot3744)}{\binom{276}{4}}\right\rceil=508486.
\]
The determinant squareclass away from the primes dividing 3744 is trivial by the integral lattice argument in the cited proof. Entries of the off-diagonal Gram are integers congruent to \(-15\pmod 4\), with lower bounds \(-23,-27,-31\) for low–low, mixed, and high–high pairs from nonnegative codegree and the adjacency offset. The code for any vertex gives its four pairings to the basis. Candidate codes are enumerated using those bounds and their exact norm equation. Each high has all basis coefficients between minus one and one by maximum volume. Repeated codes corresponding to actual basis vectors are explicitly retained in the subsequent constraints.

## Exhaustive replay

The enumerator gives 11,577 basis rows. The C++ filter first checks basis and code compatibility using Cauchy bounds from all three spectral projectors. It uses all signed directions from \(\{-1,0,1\}^4\) up to simultaneous sign to bound directional second moments: for a class with directional value in \([\ell,u]\), each value \(x\) has \(x^2\le(\ell+u)x-\ell u\). The degree counts and fixed first moment bound the summed right side by a one-dimensional endpoint calculation. The filter then checks whether the necessary counts, first and second moments lie in the span of the available integer columns modulo the stated primes and prime powers. The code variables in the modular test are the shifted integers \((w-1)/4\), where \(w\) is an individual pairing. Basis contributions are subtracted. A failure of any test excludes the basis. Exactly 1,826 rows survive these deterministic filters.

The final certificate gives a nonnegative-moment exclusion for each surviving basis, using [the exact certificate framework](../2026-12-06-order-315-39-40-a8-batch7/PROOF.md). The checker reconstructs code compatibility, moments and, when used, marked-neighbor equations and multiplicity bounds. Leaves supply an integer linear form nonnegative on every available column and negative on the required right hand side; branched witnesses are checked to cover all cases. The verifier checks all retained bases with no residual. This completes a finite exclusion, not a proof of the overall open problem.
