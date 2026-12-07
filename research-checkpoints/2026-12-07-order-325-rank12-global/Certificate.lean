import Std

theorem site_lower (h n m : Int)
    (site : 4*h - 2*n ≥ 4*(m - 16)) (incidence : n ≥ h + 3) :
    h ≥ 2*(m - 16) + 3 := by omega

theorem gram_upper (h : Nat) (positive : 0 < h)
    (positiveSemidefinite : h * (16 * (h-1)) ≤ h * 336) :
    h ≤ 22 := by
  have bound := Nat.le_of_mul_le_mul_left positiveSemidefinite positive
  omega

theorem pair_constants :
    (110*0 - 99*1 + 72 : Int) = -27 ∧
    (110*1 - 99*2 + 72 : Int) = -16 ∧
    (110*6 - 99*4 + 72 : Int) = 336 := by decide

theorem exclude_both (h : Nat) (n m : Int) (row : m = 35 ∨ m = 39)
    (positive : 0 < h) (site : 4*(h : Int) - 2*n ≥ 4*(m - 16))
    (incidence : n ≥ (h : Int) + 3)
    (positiveSemidefinite : h * (16 * (h-1)) ≤ h * 336) : False := by
  have lo := site_lower (h : Int) n m site incidence
  have hi := gram_upper h positive positiveSemidefinite
  rcases row with r | r <;> omega

#print axioms site_lower
#print axioms gram_upper
#print axioms pair_constants
#print axioms exclude_both
