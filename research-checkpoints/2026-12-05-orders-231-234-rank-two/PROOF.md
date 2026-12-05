# Five exact rank-two exclusions

Apply the [corrected rank-two method](../2026-12-05-order-225-rank-two-corrected/PROOF.md) to the following rows of the [231–235 roster](../2026-12-05-orders-231-235-first-screens/PROOF.md). The calculations use the actual two degrees, not consecutive-degree surrogates. In every case the first listed positive root has multiplicity two.

| Order | Degrees | Roots | High count | Scaled norms | Frame constant | Min determinant | Enumerated bases |
|---:|---|---|---:|---|---:|---:|---:|
|231|18/20|3,14,22|44|2,20|627|15|2|
|231|48/54|3,44,56|173|16,70|6519|1600|0|
|232|49/56|2,46,58|178|21,49|4928|907|0|
|234|36/37|9,26,39|70|5,32|1530|86|6|
|234|49/50|9,39,52|18|31,58|3870|550|3|

The exact frame has operator S I on the two-dimensional image, so some maximum-volume basis has determinant at least ceil(S²/C(n,2)). The enumerator imposes entry integrality, the determinant square-class test, exact norm conditions and the maximum-volume replacement bounds. It then checks all surviving bases through the pair and moment systems. The rows with empty basis lists are excluded before the leaf check. Every nonempty basis list is covered completely by the included exact certificates.

The first two rows were the last candidates at order 231, which is therefore excluded. The remaining rows at 232 and 234 are not resolved by this checkpoint.
