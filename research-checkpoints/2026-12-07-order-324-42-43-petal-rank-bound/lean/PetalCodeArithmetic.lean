import Init.Omega

namespace PetalCodeArithmetic

theorem petal_lower (q : Int) (h : 13*4≤8+q) : 44≤q := by omega

theorem pair_combination (m s t : Int)
    (a : 0≤66*m+2*s-6*t) (b : 0≤220*m-12*s) :
    9*(s+t) ≤319*m := by omega

theorem impossible_large_code (m s t : Int) (hm : 44≤m)
    (hdis : s+t=m*(m-1)) (a : 0≤66*m+2*s-6*t)
    (b : 0≤220*m-12*s) : False := by
  have h : 9*(s+t)≤319*m := pair_combination m s t a b
  have k : m*43≤m*(m-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

theorem half_budget (r : Int) (h : 13≤r) : r>4*3 := by omega

#print axioms petal_lower
#print axioms pair_combination
#print axioms impossible_large_code
#print axioms half_budget
end PetalCodeArithmetic
