import Init.Omega
namespace HubCapArithmetic

theorem hubUpper (d D A b : Int) (ha : 0≤A)
    (hl : 9*d-D≤b) (hu : b≤d*(45-d)-D-(d-6)*A) : d≤36 := by
  by_cases h : d≤36
  · exact h
  have hA : 0≤(d-6)*A := Int.mul_nonneg (by omega) ha
  have hD : d*(45-d)≤d*8 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

theorem equalityConsequences (D A b : Int) (ha : 0≤A)
    (hl : 324-D≤b) (hu : b≤324-D-30*A) : A=0 ∧ b=324-D := by omega

theorem degreeNeed (D : Int) (h : 324-D≤152) : 172≤D := by omega

theorem smallSide : (4 : Nat)*36<172 := by decide

#print axioms hubUpper
#print axioms equalityConsequences
#print axioms degreeNeed
#print axioms smallSide
end HubCapArithmetic
