import Init.Omega
namespace OddStarArithmetic

theorem starCount (s A B : Int) (ha : A≥0)
    (hB : B≤s*(35-s)-(s-10)*A) (hL : B≥8*s) : s≤27 := by
  by_cases he:s≤27
  · exact he
  have h1 : 0≤(s-10)*A := Int.mul_nonneg (by omega) ha
  have h2 : s*(35-s)≤s*7 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

theorem centerQuota (A B : Int) (hL : 208≤B) (hB : B≤234-16*A) : A≤1 := by omega
theorem triangleGap : (300+9*5+36 : Nat)<386 := by decide
theorem starLows : (26 : Nat)*8>172 := by decide

#print axioms starCount
#print axioms centerQuota
#print axioms triangleGap
#print axioms starLows
end OddStarArithmetic
