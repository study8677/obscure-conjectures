# Projector integrality excludes the remaining rank-one row at 288

The residual rank-one row after the [spectral screen](../2026-12-06-orders-286-290-screens/PROOF.md) has degrees 73/74, roots 6/64/78 with multiplicities 1/79/207, and 184 highs. Use the [rank-one projector identity](../2026-12-06-order-282-final-exclusion/PROOF.md) with t=64·78 and s=64+78. Its two diagonals are A=192·4² and B=192·5². For two highs of opposite signs the off-diagonal value is −B, so the matrix identity would force n to divide t−B. But n=288 and t−B=192. All highs share a sign. Their total absolute signed contribution in units of √192 is 184·5=920; even if all 104 lows have the opposite sign, their contribution has magnitude at most 104·4=416. Thus no such eigenvector sums to zero.

## Rank two and three

After the [marked-high checkpoint](../2026-12-06-orders-288-290-marked-high-exclusions/PROOF.md), 16 residual rows have rank two or three for the least-root projector. The [maximum-volume Gram census and moment checker](../2026-12-06-order-245-five-exclusions/PROOF.md) regenerate the basis rosters for all 16 at every relevant distribution of low and high basis vertices. Three rows have no bases passing the necessary constraints; all bases for the other 13 have exact contradictions. This leaves nine order-288 rows, of ranks four through nine.
