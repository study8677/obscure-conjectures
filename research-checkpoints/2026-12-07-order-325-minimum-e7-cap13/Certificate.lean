import Std

theorem scalar_gap (m : Int) (h : m = 35 ∨ m = 39) :
    3*m - 2*14 > 4*(27-14) + 12 := by
  rcases h with h | h <;> omega

#print axioms scalar_gap
