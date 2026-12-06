# The seven remaining order-242 spectra

The [roster screen](../2026-12-06-orders-241-245-screens/PROOF.md) leaves seven rows at order 242. The [exact Gram method](../2026-12-05-order-225-rank-two-corrected/PROOF.md) and [class-restricted basis variant](../2026-12-05-order-225-six-exclusions/PROOF.md) handle four:

|Degrees|Roots|Highs|Rank|Chosen basis|Eligible Gram bases|
|---|---|---:|---:|---|---:|
|36/42|2,33,44|96|2|high only|5|
|41/42|7,33,44|32|3|low only|68|
|45/46|11,33,48|94|2|high only|1|
|73/75|6,66,77|226|2|high only|8|

For each chosen class the complementary trace is strictly less than the frame constant S. At order 242 the four respective scales are 1,1,11,1, frame constants 1302,962,8954,4260, and complementary traces 146·6, 32·18, 148·27, 16·24. The chosen frame is therefore full rank, and the determinant bound S^(r−1)(S−complement trace) applies. The enumerator uses the true degree pair and restricts replacement-coordinate bounds to that same class. Every eligible basis has an exact certificate.

The other three rows have degrees/roots/high counts 39/42 with 5,33,44 and 170 highs, and 40/42 with 6,33,44 and either 50 or 221 highs. The [cut and triangle method](../2026-12-05-order-228-closed-and-230-cut/PROOF.md) uses both the total cut upper bound and the per-vertex projector deficit to bound k at a marked high. The ledger checks the exact degree-dependent triangle count, the host weight bound, the small-side deficit and, where needed, the large pure-clique projection cap. Every feasible mark has more than 28 induced high neighbors, excluding all E-types, and exceeds the high nonedge common-neighbor cap, excluding an attached mark. Every admissible ordinary host pair fails one of the tested inequalities. This exhausts the seven rows.
