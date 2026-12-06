import Lean

namespace MismatchArithmetic

theorem positive_excess_table :
    ∀ e : Fin 19, ∀ d : Fin 23,
      2 ≤ e.val → d.val * d.val ≤ 36 * (1 + e.val) →
      2 * (8 + e.val) * d.val < 70 * (1 + e.val) := by decide

theorem zero_excess_table :
    ∀ d : Fin 7, 3 ≤ d.val →
      43 * d.val * d.val + (44 - 3 * d.val) * (44 - 3 * d.val) > 18 * 86 := by decide

theorem unit_excess_extremal : 9 * (7 + 8 : Nat) < 140 := by decide

theorem unit_excess_projection :
    16 * 84 + (2 * 11 - 8) * (2 * 11 - 8 : Nat) > 18 * 84 := by decide

theorem unit_excess_budget_impossible
    (w s t p q : Int) (hw : w ≤ 17)
    (hp : t ≤ p) (hq : s ≤ q) (hi : p ≤ s + 2 * w - 38)
    (hj : q ≤ t + 2 * w - 38) : False := by omega

theorem zero_excess_budget_impossible
    (w s t bi bj x : Int) (hw : w ≤ 19) (hs : s + t ≤ w)
    (hi : bi ≤ s + 2 * w - 29) (hj : bj ≤ t + 2 * w - 29)
    (hcap : x ≤ 32 + bi + bj) (hneed : 70 ≤ x) : False := by omega

theorem four_large_stars_impossible
    (w1 w2 w3 w4 : Nat) (h1 : 19 ≤ w1) (h2 : 19 ≤ w2)
    (h3 : 19 ≤ w3) (h4 : 19 ≤ w4) (hs : w1+w2+w3+w4=72) : False := by omega

end MismatchArithmetic

#print axioms MismatchArithmetic.positive_excess_table
#print axioms MismatchArithmetic.zero_excess_table
#print axioms MismatchArithmetic.zero_excess_budget_impossible
