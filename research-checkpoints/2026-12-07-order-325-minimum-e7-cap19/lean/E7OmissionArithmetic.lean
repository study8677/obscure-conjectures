import Init.Omega
namespace E7OmissionArithmetic

theorem budgets (x y : Nat) (hx : x≤2) (hy : y≤4)
    (hmix : x=0 ∨ y=0 ∨ (x=1 ∧ y=1)) : 2*x+y≤4 := by
  omega

theorem multiplicities (x y z : Nat) (hx : x≤2) (hy : y≤4) (hz : z≤4)
    (hmix : x=0 ∨ y=0 ∨ (x=1 ∧ y=1)) :
    2*x+y≤4 ∧ 3*z≤12 := by
  exact ⟨budgets x y hx hy hmix, by omega⟩

theorem impossible (M j : Nat) (hM : 35≤M) (hj : j≤7) :
    12+4*j < 3*M-2*(27-j) := by omega

#print axioms budgets
#print axioms multiplicities
#print axioms impossible
end E7OmissionArithmetic
