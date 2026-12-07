import Init.Omega
namespace JointSpectrumArithmetic
theorem cap (m c : Int) (h : 81*m≤1863*c+m*c) :
    (81-c)*m≤1863*c := by
  rw [Int.sub_mul, Int.mul_comm c m]
  omega
theorem trace (m r p : Int) (h : 162*m≤729*r+1134*p+m) :
    161*m≤729*r+1134*p := by omega
theorem profile :
    (6*37 : Int)-2*140 = -58 ∧ (6*37 : Nat)<2*140 := by decide
#print axioms cap
#print axioms trace
#print axioms profile
end JointSpectrumArithmetic
