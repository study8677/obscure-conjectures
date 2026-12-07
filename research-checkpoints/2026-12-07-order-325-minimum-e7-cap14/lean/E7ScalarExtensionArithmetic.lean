import Init.Omega
namespace E7ScalarExtensionArithmetic

theorem budgets (M j : Nat) (hM : 35≤M) (hj : j≤12) :
    12+4*j < 3*M-2*(27-j) := by omega
theorem cases :
  35*3-2*15=75 ∧ 39*3-2*15=87 ∧
  4*12+12=60 := by decide

#print axioms budgets
#print axioms cases
end E7ScalarExtensionArithmetic
