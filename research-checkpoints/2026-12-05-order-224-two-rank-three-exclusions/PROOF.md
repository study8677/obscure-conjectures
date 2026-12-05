# Two exact rank-three exclusions at order 224

The scope is [§8, question 2 of Khan–Haidar](https://arxiv.org/html/2611.21670v1#S8): connected nonregular resistance-regular graphs whose Laplacian has exactly three distinct nonzero eigenvalues. These checks operate on two rows of the [order-224 spectral screen](../../2026-12-05-orders-221-225-screens/PROOF.md).

| Degrees | Positive eigenvalues | Multiplicities | High-degree vertices | Gram bases |
|---|---|---|---:|---:|
| 24, 25 | 2, 20, 28 | 3, 88, 132 | 86 | 97 |
| 32, 33 | 2, 28, 36 | 3, 90, 130 | 38 | 279 |

As in the [Gram-basis method](../../2026-12-05-order-220-rank-four-bases/PROOF.md), take the scaled Gram of the eigenspace for the least positive root. The denominator of the subtraction `bc/n` is 2 in each case. The scaled squared norms are 11 and 15 for the first row and 23 and 27 for the second; the scaled projector constants are 936 and 1768. The code enumerates maximum-volume Gram bases in dimension 3 and bounds all optional vectors by their basis products. It uses the determinant squareclass restriction from the cited Gram-basis method.

For each catalogued basis, a necessary pair-compatibility check applies the Cauchy–Schwarz inequalities of all three spectral projectors for either possible adjacency. A type incompatible with one of the mandatory basis types is impossible. With the remaining type columns, the shifted first and second moments of the tight frame and the two degree populations must be achievable by nonnegative populations. The moment columns are obtained by the same construction as in the [order-220 support proof](../2026-12-05-order-220-support-certificates/PROOF.md), with the parameters of the appropriate row and shift `z=(w−1)/2`.

Every basis in each row has a one-node certificate: either two mandatory basis types cannot coexist, or an integer separating form excludes all nonnegative solutions to its necessary equations. The verifier recalculates the integer signs and checks the catalogued basis ids exhaustively. Numerical linear-programming output is not needed to replay the proof.

No other spectra at order 224 are excluded by this checkpoint, and the unbounded existence question remains open.
