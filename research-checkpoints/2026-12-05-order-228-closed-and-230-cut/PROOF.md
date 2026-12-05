# Remaining exclusions at 228 and a cut obstruction at 230

The [order 227–230 roster](../2026-12-05-orders-227-230-first-screens/PROOF.md) leaves five spectra at 228 and two at 230. We handle three of the 228 rows by exact Gram frames:

| Degrees | Least root | Other roots | Highs | Rank | Scale | Norm squares | Frame constant | Candidate bases |
|---|---:|---|---:|---:|---:|---|---:|---:|
| 23/26 | 3 | 19,28 | 72 | 2 | 3 | 2,29 | 1200 | 1 |
| 68/70 | 10 | 57,72 | 223 | 2 | 1 | 6,26 | 2914 | 0 |
| 34/35 | 2 | 30,38 | 30 | 3 | 1 | 13,15 | 1008 | 324 |

The [earlier exact Gram argument](../2026-12-05-order-225-first-rank-four/PROOF.md) applies, now choosing an unrestricted maximum-volume basis. Cauchy–Binet gives the lower determinant S^r/C(n,r) before integer rounding. The square-class condition, change-of-basis bounds and exact norm equations preserve every possible maximum-volume basis. The pair bounds and exact nonnegative-moment certificates exclude every enumerated basis. In particular the empty basis list in the second row is itself an exclusion.

The remaining order-228 spectra are 33/36 with roots (2,30,38) and 178 highs, and 51/52 with roots (12,38,54) and 216 highs. We also handle 230 with degrees 18/21, roots (2,15,23) and 170 highs. The [previous mixed-cut proof](../2026-12-05-order-225-six-exclusions/PROOF.md) applies with two changes in parameters: the triangle count at a high of degree h having k low neighbors is T₀−(h−d)k/2 for low degree d, and the norm-square of a low in the cI−L Gram matrix is c−d, replacing three in the pure-clique projection bound. The same Rayleigh upper bound cH(n−H)/n gives a high with k≤8,2,6, respectively. Only even k passes integral triangle parity. The three high populations all exceed 36, so the cited E8 integral-center argument excludes E8. An opposite attached pair would share at least the marked high’s h−k high neighbors, exceeding the nonedge cap. E6/E7 cannot reach high induced degree 17; for the one remaining check h−k=15 at order 230, their upper bound floor(15²/4)+15=71 for triangles made exclusively of highs is below T−kW=90, where W=5 caps a mixed-edge codegree. The ledger regenerates the remaining ordinary host weights and excludes them by their shared-neighbor and triangle bounds. These six exclusions leave order 228 empty and order 230 with its 20/21 candidate.
