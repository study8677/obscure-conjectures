import Init.Omega
namespace E7SectionArithmetic

theorem dims (erased : Nat) (h : erased≤5) : erased+1<7 := by omega
theorem size :
    6*7/2=21 ∧ 27-5=22 ∧ 2^7=128 ∧ 2+2*27=56 := by decide
theorem moments : 18^2=6*18+8*27 ∧ 6^2=6*6 ∧ 6<9 := by decide

#print axioms dims
#print axioms size
#print axioms moments
end E7SectionArithmetic
