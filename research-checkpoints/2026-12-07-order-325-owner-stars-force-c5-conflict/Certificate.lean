import Std

theorem requiresTwoStars (n : Nat) (h : 20 ≤ n) : ¬ n ≤ 3*6 := by omega

theorem parityCapacity (n : Nat) (lo : 16 ≤ n) (hi : n ≤ 2^4) : n = 16 := by omega

theorem halvesNeeded (n : Nat) (frame : 36 ≤ 8+n) : 28 ≤ n := by omega

#print axioms requiresTwoStars
#print axioms parityCapacity
#print axioms halvesNeeded
