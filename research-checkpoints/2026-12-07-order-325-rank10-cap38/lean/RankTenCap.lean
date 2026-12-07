import Lean
namespace RankTenCap

theorem axisValues (M p : Nat) (row : M=35 ∨ M=39) (bound : p≤3)
    (budget : 325*M*p ≤ 650*(M-5) + 5*M*p*p) : p≤1 := by
  have choices : p=0 ∨ p=1 ∨ p=2 ∨ p=3 := by omega
  rcases row with rfl | rfl <;>
    rcases choices with rfl | rfl | rfl | rfl <;> simp_all

theorem extremalSplit (e q m : Nat) (sum : m=e+q)
    (eCap : e≤20) (qCap : q≤21) (even : e%2=0) (odd : q%2=1)
    (order : m=39 ∨ m=41) :
    (m=41 ∧ e=20 ∧ q=21) ∨
    (m=39 ∧ ((e=20 ∧ q=19) ∨ (e=18 ∧ q=21))) := by omega

theorem triangleGaps :
    (95+10+6*11+66 < 254) ∧ (95+10+6*15+120 < 352) ∧ (327 < 351) := by decide

#print axioms axisValues
#print axioms extremalSplit
#print axioms triangleGaps
end RankTenCap
