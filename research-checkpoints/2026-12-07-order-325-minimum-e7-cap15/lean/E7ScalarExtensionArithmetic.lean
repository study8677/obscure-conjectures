import Init.Omega
namespace E7ScalarExtensionArithmetic

theorem budgets (M j : Nat) (hM : 35≤M) (hj : j≤11) :
    12+4*j < 3*M-2*(27-j) := by omega
theorem cases :
  35*3-2*17=71 ∧ 35*3-2*16=73 ∧
  4*10+12=52 ∧ 4*11+12=56 := by decide

#print axioms budgets
#print axioms cases
end E7ScalarExtensionArithmetic
