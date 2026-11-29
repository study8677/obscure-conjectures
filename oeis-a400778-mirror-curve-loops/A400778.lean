import A400778.CommRing
import A400778.FinCount
import A400778.MatrixDet
import A400778.MatrixTree
import A400778.BestTheorem
import A400778.MirrorCurve
import A400778.KnuthSchur
import A400778.PlanarDuality
import A400778.Conjectures

/-!
# OEIS A400778 — Single-Loop Mirror Curve (Kolam) Counts

Standalone pure Lean 4 (no Mathlib) complete resolution and formal verification of all six
conjectures of **OEIS A400778** (Karan Sharma, Nov 23, 2026):

- **Master Theorem** (`A400778.T_master`):
  `(T m n : Int) = 4 ^ (((m - 1) * (n - 1) + 1) / 2) * det (oddIntLaplacian m n)` for all `m, n ≥ 1`
- **Symmetry** (`A400778.T_symm`):
  `T m n = T n m` for all `m, n ≥ 1`
- **Row 1 & Conjecture 1** (`A400778.T_one_left`, `A400778.T_two_eq`):
  `T 1 k = 1` and `T 2 k = 4 ^ (k - 1)` for all `k ≥ 1`
- **Conjecture 2** (`A400778.T_three_eq`):
  `T 3 k = 4 ^ (k - 1) * a001353 k` for all `k ≥ 1`
- **Conjecture 3** (`A400778.T_four_closed`, `A400778.T_four_rec`):
  `(T 4 k : Int) = 64 * T 4 (k - 1) - 512 * T 4 (k - 2)` for all `k ≥ 3`
- **Conjecture 4** (`A400778.T_five_rec`):
  `(T 5 k : Int) = 256 * T 5 (k - 1) - 11776 * T 5 (k - 2) + 65536 * T 5 (k - 3) - 65536 * T 5 (k - 4)`
  for all `k ≥ 5`
- **Conjecture 5** (`A400778.T_six_closed`, `A400778.T_six_rec`):
  `(T 6 k : Int) = 1024 * T 6 (k - 1) - 237568 * T 6 (k - 2) + 12582912 * T 6 (k - 3) - 150994944 * T 6 (k - 4)`
  for all `k ≥ 5`
- **Conjecture 6** (`A400778.T_upper_bound`, `A400778.T_upper_bound_eq_iff`):
  `T m n ≤ 4 ^ ((m - 1) * (n - 1))` for all `m, n ≥ 1`, with equality iff `m ≤ 2 ∨ n ≤ 2`.
-/
