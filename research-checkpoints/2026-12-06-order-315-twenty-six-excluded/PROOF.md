# Order 315: thirty residual rows reduced to four

The [spectral and rank-one screen](../2026-12-06-orders-311-315-rank-one/PROOF.md) leaves thirty necessary spectra. Eleven are excluded by the [marked high tests](../2026-12-06-orders-297-300-marked-high-exclusions/PROOF.md). For degrees 23/28, the least-root projector with least root one bounds the mixed degree of each high by four: the deficit budget is its projector diagonal, and each mixed neighbor costs at least that diagonal minus the largest mixed pairing. But there are only 23 highs, so degree 28 requires at least six mixed neighbors. These twelve exclusions are replayed in [screen.json](certificates/screen.json).

Fourteen further rows are considered by the [integral maximal-basis screen](../2026-12-06-order-304-three-small-rank/PROOF.md). The verified moment witnesses leave exactly two bases requiring the additional arguments below. The C++ code generates the Gram bases; the Python verifier checks the supplied integer witnesses, not a floating-point optimizer. The basis counts and replay outcomes are recorded in [replay.txt](certificates/replay.txt).

## Rank-one parity at degrees 101/102

For the order-315 row with 309 highs, eigenvalues 15, 84, 105 and least root of multiplicity one, the (unscaled) least-root Gram has diagonals 5 and 20. Its frame can be represented by an eigenvector for eigenvalue 15 whose entries are \(\pm1\) at lows and \(\pm2\) at highs, after division by \(\sqrt5\). At a high, multiply the eigenvector equation by the sign of its own entry. The sum of neighbor entry deficits from 2 is 30. A high neighbor contributes 0 or 4, while a low contributes 1 or 3. Thus the number of low neighbors is even and nonzero (30 is not divisible by four), hence at least two per high. This would require at least \(2(309)=618\) mixed edges, while the six lows have at most \(6(101)=606\) incident edges.

## Rank-three congruence at degrees 67/68

For the 189-high row with roots 12, 54, 70, the final admissible real moment basis is basis 515. Let \(A\) have as columns the multiplicity features used by the exact moment verifier, consisting of the two type counts, three first moments and six second moments. The total contribution of the nominated basis vertices is already subtracted in the target column \(b\). Actual remaining multiplicities would be integers, with \(Ax=b\). In the coordinate order used by the verifier, the row
\[
(0,128,8,232,0,247,244,248,253,240,0)
\]
annihilates every column of \(A\) modulo 256, but its pairing with \(b\) is 128 modulo 256. The replay regenerates the basis/code list and checks these residues. Thus no integer multiplicities exist on it.

The four remaining rows are degrees 18/19 (least root 2), 27/28 (least root 5), and two at 39/40 (least roots 3 and 8). Order 315 is not yet excluded.
