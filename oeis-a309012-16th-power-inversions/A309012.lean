import A309012.Basic
import A309012.HalfRangeDiff
import A309012.CaseMod4Eq1
import A309012.PolyRing
import A309012.Chebyshev
import A309012.CaseMod8Eq3

/-!
# Complete Formal Proof of OEIS A309012 (Zhi-Wei Sun's Conjecture, Jul 6, 2019)

This library gives a standalone, pure Lean 4 (zero Mathlib) proof of Zhi-Wei Sun's
parity conjecture for 16th-power residue inversions (OEIS A309012):

Let `p` be an odd prime, and let
  `N16 p = |{(i, j) : 0 < i < j < p / 2 ∧ (i^16 % p) > (j^16 % p)}|`.

Then:
1. If `p ≡ 1 (mod 16)`, then `2 ∣ N16 p` (`N16 p % 2 = 0`).
2. If `p ≡ 9 (mod 16)`, then `N16 p % 2 = legPosCount p % 2`, where
   `legPosCount p = |{0 < k < p / 4 : (k / p) = 1}|`.
3. If `p ≡ 3 (mod 8)` or `p ≡ 5 (mod 8)`, then `N16 p % 2 = ((p - 3) / 8) % 2`.

All definitions and proofs rely exclusively on Lean 4's core library and standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero
`native_decide`.
-/

namespace A309012

/-- **Part 3 of OEIS A309012 (unified `p ≡ 3` or `5 (mod 8)`)**:
    For every prime `p` with `p % 8 = 3 ∨ p % 8 = 5`,
    `N16 p % 2 = ((p - 3) / 8) % 2`. -/
theorem a309012_mod8_eq3_or_5 {p : Nat} (hp : IsPrime p) (hp8 : p % 8 = 3 ∨ p % 8 = 5) :
    N16 p % 2 = ((p - 3) / 8) % 2 := by
  rcases hp8 with h3 | h5
  · exact a309012_mod8_eq3 hp h3
  · exact a309012_mod8_eq5 hp h5

/-- **Complete OEIS A309012 Conjecture (Zhi-Wei Sun, Jul 6, 2019)**:
    Unified statement of all three parity congruences for every prime `p`. -/
theorem oeis_a309012_conjecture {p : Nat} (hp : IsPrime p) :
    (p % 16 = 1 → N16 p % 2 = 0) ∧
    (p % 16 = 9 → N16 p % 2 = legPosCount p % 2) ∧
    ((p % 8 = 3 ∨ p % 8 = 5) → N16 p % 2 = ((p - 3) / 8) % 2) :=
  ⟨a309012_mod16_eq1 hp, a309012_mod16_eq9 hp, a309012_mod8_eq3_or_5 hp⟩

end A309012
