import Std

theorem momentGap (h p : Int) (large : 28 ≤ h)
    (pairs : p=h*(h-1)) (kernel : 45*p ≤ 1155*h) : False := by
  have h0 : 0 ≤ h := by omega
  have h27 : (27 : Int) ≤ h-1 := by omega
  have scale := Int.mul_le_mul_of_nonneg_left h27 h0
  omega

theorem noBase (a b k : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (owners : a ≤ k) (rank : a+b+k ≤ 8) :
    a*(2*(b/2))+2*k < 8*a := by
  have h : a=2 ∨ a=3 := by omega
  rcases h with h | h <;> subst a <;> omega

theorem singletonBounds (k : Nat) (rank : k+1 ≤ 8) (degree : 8 ≤ 2*k) :
    4 ≤ k ∧ k ≤ 7 := by omega

#print axioms momentGap
#print axioms noBase
#print axioms singletonBounds
