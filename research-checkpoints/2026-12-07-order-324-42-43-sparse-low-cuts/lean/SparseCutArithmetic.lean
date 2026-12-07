import Init.Omega

namespace SparseCutArithmetic

theorem at_most_six (v m : Int) (hv : 27≤v) (h : v*m≤6*v) : m≤6 := by
  by_cases hm : m≤6
  · exact hm
  · have b : v*7≤v*m := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

theorem at_most_three (v m : Int) (hv : 27≤v) (hm : m≤6)
    (h : m*(v-m)≤3*v) : m≤3 := by
  by_cases hs : m≤3
  · exact hs
  · have hm' : m=4 ∨ m=5 ∨ m=6 := by omega
    rcases hm' with rfl|rfl|rfl
    all_goals rw [Int.mul_sub] at h; omega

theorem no_size_two_jump (v m : Int) (hv : 27≤v) (hm : m≤3) :
    3*v < 4*(v-m) := by omega

#print axioms at_most_six
#print axioms at_most_three
#print axioms no_size_two_jump
end SparseCutArithmetic
