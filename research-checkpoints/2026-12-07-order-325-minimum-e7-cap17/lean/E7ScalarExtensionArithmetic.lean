import Init.Omega
namespace E7ScalarExtensionArithmetic

theorem budgets (M j : Nat) (hM : 35≤M) (hj : j≤9) :
    12+4*j < 3*M-2*(27-j) := by omega
theorem cases :
  35*3-2*19=67 ∧ 35*3-2*18=69 ∧
  4*8+12=44 ∧ 4*9+12=48 := by decide

#print axioms budgets
#print axioms cases
end E7ScalarExtensionArithmetic
