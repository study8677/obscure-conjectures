import Init.Omega
namespace ShortResidualArithmetic

theorem one (n : Int) (hn : 0<n) (h : n*n≤2*n) : n≤2 := by
  by_cases h2 : n≤2
  · exact h2
  · have hh := Int.mul_pos hn (show 0<n-2 by omega)
    rw [Int.mul_sub] at hh
    omega
theorem cases : 4*4>3*5 ∧ 9-8=1 ∧ 12*4=48 := by decide

#print axioms one
#print axioms cases
end ShortResidualArithmetic
