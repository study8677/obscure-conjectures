import Lean

namespace DirectionBounds

theorem chord_upper (l u x : Int) (hl : l ≤ x) (hu : x ≤ u) :
    x*x ≤ (l+u)*x-l*u := by
  have h := Int.mul_nonneg (show 0 ≤ x-l by omega) (show 0 ≤ u-x by omega)
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul] at h ⊢
  rw [Int.mul_comm x u] at h
  omega

theorem chord_lower (a b x : Int) (hab : a ≤ b) (hx : x ≤ a ∨ b ≤ x) :
    (a+b)*x-a*b ≤ x*x := by
  rcases hx with hx | hx
  · have h := Int.mul_nonneg (show 0 ≤ a-x by omega) (show 0 ≤ b-x by omega)
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul] at h ⊢
    rw [Int.mul_comm x b] at h
    omega
  · have h := Int.mul_nonneg (show 0 ≤ x-a by omega) (show 0 ≤ x-b by omega)
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul] at h ⊢
    rw [Int.mul_comm x b] at h
    omega

theorem upper_sum (l u : Int) (xs : List Int)
    (h : ∀ x ∈ xs, l ≤ x ∧ x ≤ u) :
    (xs.map (fun x => x*x)).sum ≤ (l+u)*xs.sum - Int.ofNat xs.length * (l*u) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hr : ∀ y ∈ xs, l ≤ y ∧ y ≤ u := by
      intro y hy
      exact h y (by simp [hy])
    have h1 := chord_upper l u x hx.1 hx.2
    have h2 := ih hr
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hs : Int.ofNat (xs.length + 1) = Int.ofNat xs.length + 1 := rfl
    rw [hs, Int.mul_add, Int.add_mul (Int.ofNat xs.length) 1]
    simp only [Int.one_mul]
    omega

theorem lower_sum (a b : Int) (xs : List Int) (hab : a ≤ b)
    (h : ∀ x ∈ xs, x ≤ a ∨ b ≤ x) :
    (a+b)*xs.sum - Int.ofNat xs.length * (a*b) ≤ (xs.map (fun x => x*x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hr : ∀ y ∈ xs, y ≤ a ∨ b ≤ y := by
      intro y hy
      exact h y (by simp [hy])
    have h1 := chord_lower a b x hab hx
    have h2 := ih hr
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hs : Int.ofNat (xs.length + 1) = Int.ofNat xs.length + 1 := rfl
    rw [hs, Int.mul_add, Int.add_mul (Int.ofNat xs.length) 1]
    simp only [Int.one_mul]
    omega

theorem affine_max (a b l u x : Int) (hl : l ≤ x) (hu : x ≤ u) :
    a*x+b ≤ max (a*l+b) (a*u+b) := by
  by_cases ha : 0 ≤ a
  · have h1 := Int.mul_le_mul_of_nonneg_left hu ha
    have h2 := Int.le_max_right (a*l+b) (a*u+b)
    omega
  · have h1 := Int.mul_le_mul_of_nonpos_left (show a ≤ 0 by omega) hl
    have h2 := Int.le_max_left (a*l+b) (a*u+b)
    omega

end DirectionBounds

#print axioms DirectionBounds.upper_sum
#print axioms DirectionBounds.lower_sum
#print axioms DirectionBounds.affine_max
