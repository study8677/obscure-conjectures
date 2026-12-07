import Lean
namespace SmallOrdinaryTrace
theorem shell5 (n : Nat) (ineq : n*n≤8*n) (not8 : n≠8) : n≤7 := by
  by_cases h : n≤8
  · omega
  · have g := Nat.mul_le_mul_right n (show 9≤n by omega)
    omega
theorem shell6 (n : Nat) (ineq : n*n≤4*n) : n≤4 := by
  by_cases h : n≤4
  · exact h
  · have g := Nat.mul_le_mul_right n (show 5≤n by omega)
    omega
theorem shell7 (n : Nat) (ineq : 3*n*n≤8*n) : n≤2 := by
  by_cases h : n≤2
  · exact h
  · have g := Nat.mul_le_mul_right n (show 9≤3*n by omega)
    omega
#print axioms shell5
#print axioms shell6
#print axioms shell7
end SmallOrdinaryTrace
