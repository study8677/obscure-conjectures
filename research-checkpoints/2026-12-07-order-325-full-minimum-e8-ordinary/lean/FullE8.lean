import Lean
namespace FullE8
theorem bParity (b t : Nat) (degree : 2*t+b=25) (cap : b≤8) : 1≤b ∧ b≤7 := by omega
theorem cGap : 168+7*21+7+28<356 := by decide
theorem bGap : 105+6*15+8*6+105<353 := by decide
#print axioms bParity
#print axioms cGap
#print axioms bGap
end FullE8
