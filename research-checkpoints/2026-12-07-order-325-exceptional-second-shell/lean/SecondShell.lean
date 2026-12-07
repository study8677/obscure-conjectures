import Lean
namespace SecondShell

theorem coordinateCap (x : Int) (sq : x*x<9) : -2≤x ∧ x≤2 := by
  by_cases hu : x≤2
  · by_cases hl : -2≤x
    · exact ⟨hl,hu⟩
    · have hh := Int.mul_nonneg (show 0≤-x-3 by omega) (show 0≤-x+3 by omega)
      grind
  · have hh := Int.mul_nonneg (show 0≤x-3 by omega) (show 0≤x+3 by omega)
    grind

theorem pairCaps (m n : Nat) (e6 : 2*m≤20) (e7 : 2*n≤32) : m≤10 ∧ n≤16 := by omega

theorem budgetsImprove :
    3*21 < 10*10 ∧ 2*28 < 16*7 := by decide

#print axioms coordinateCap
#print axioms pairCaps
#print axioms budgetsImprove
end SecondShell
