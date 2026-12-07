import Lean
namespace OrdinaryTrace

theorem rankNineDeficit (z a b : Nat)
    (cases : (z=1 ∧ a=0 ∧ b≤8) ∨ (z=0 ∧ a=0 ∧ b≤12) ∨ (z=0 ∧ a=1 ∧ b≤12) ∨
             (z=0 ∧ a=2 ∧ b≤6) ∨ (z=0 ∧ a=3 ∧ b=0)) :
    9*z+5*a+b≤17 := by omega
theorem mixedRankGap : 1643+4*344>6*500 ∧ 2*1643>6*500 := by decide
theorem collectiveRankEightGap : 3*344>6*125 := by decide

#print axioms rankNineDeficit
#print axioms mixedRankGap
#print axioms collectiveRankEightGap
end OrdinaryTrace
