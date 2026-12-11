# Exact replay fixtures

These finite fixtures are independent checks of algebraic subroutines. The proof of the limit is in the Lean source closure and does not infer general results from these fixtures.

| Script | Exact scope |
| --- | --- |
| `verify_last_two_support_routes.py` | 12,032 weighted four-node Laplacian Gram matrices retained after nonzero-column, independent-guard and dependence tests; weights in {0,1,2}, optionally one grounded vertex, positive diagonal factors in {1,3}. Rational kernel bases of restricted column sets witness all five allowed support types; different classes can overlap. |
| `verify_last_secondary_triple.py` | 500 rational five-coordinate systems for an old block, a fresh pair and a guard: exact cancellation, positive relative masses, positivity and comparability of the fresh weights, exact reconstruction and unit normalized mass. |
| `verify_two_history_retune.py` | 784 rational five-coordinate systems with two stored calibrations on each side: exact cancellation, positive comparable fixture weights, reconstruction of the second block's two corrections and normalized unit mass. |

Run `bash scripts/verify_fixtures.sh`; this compares the three outputs byte-for-byte and checks their recorded SHA-256 sums. Run `python3 scripts/verify_lean.py` for a fresh compile and recursive kernel axiom audit. That script uses Lean 4.36.0, no Mathlib, and fatal warnings.
