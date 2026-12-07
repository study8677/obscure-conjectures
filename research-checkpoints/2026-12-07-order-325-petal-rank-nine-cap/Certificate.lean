import Std

theorem combine (h n4 n6 : Int)
    (j2 : 0 ≤ 55*h-n4-5*n6) (j3 : 0 ≤ 165*h-11*n4+5*n6) :
    15*(n4+n6) ≤ 385*h := by omega

theorem no_large_code (h n4 n6 : Int) (large : 28 ≤ h)
    (pairs : n4+n6 = h*(h-1)) (j2 : 0 ≤ 55*h-n4-5*n6)
    (j3 : 0 ≤ 165*h-11*n4+5*n6) : False := by
  have nonneg : 0 ≤ h := by omega
  have h27 : (27 : Int) ≤ h-1 := by omega
  have scale := Int.mul_le_mul_of_nonneg_left h27 nonneg
  have cap := combine h n4 n6 j2 j3
  omega

#print axioms combine
#print axioms no_large_code
