import Init.Omega
namespace SmallBase325Arithmetic

theorem costSlots : 3*8=24 ∧ 36<37 ∧ 2*9<37 := by decide
theorem incidence : 9*17=153 ∧ 2*(9*8/2)=72 ∧
    153-72=81 ∧ 153-2*72=9 := by decide
theorem integral (m : Nat) (h : m<4) : m≤3 := by omega

#print axioms costSlots
#print axioms incidence
#print axioms integral
end SmallBase325Arithmetic
