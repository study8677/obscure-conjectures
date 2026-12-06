import Lean

namespace SmallHubArithmetic

theorem small_mask_cost :
    (4433 : Nat) * 29671785 < 98333194 * 1431 := by decide

theorem middle_mask_cost :
    (4433 : Nat) * 39 < (4 * 39 - 16) * 1431 := by decide

theorem strict_ratio :
    ∀ m : Fin 50, 39 ≤ m.val →
      (m.val - 1) * (54 - m.val) < (m.val - 4) * (59 - m.val) := by decide

theorem term (m r : Nat) (hr : r = 0 ∨ m - 3 ≤ r) :
    (m - 4) * r ≤ r * (r - 1) := by
  rcases hr with rfl | h
  · simp
  · have h0 : m - 4 ≤ r - 1 := by omega
    rw [Nat.mul_comm (m-4) r]
    exact Nat.mul_le_mul_left r h0

theorem sum_masks (m : Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, x = 0 ∨ m - 3 ≤ x) :
    (m-4) * xs.sum ≤ (xs.map fun x => x*(x-1)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h0 := term m x (h x (by simp))
    have ht := ih (by intro y hy; exact h y (by simp [hy]))
    simp only [List.sum_cons, List.map_cons, Nat.mul_add]
    omega

theorem no_small_hub_masks (m : Nat) (xs : List Nat)
    (h0 : 39 ≤ m) (h1 : m < 50)
    (mask : ∀ x ∈ xs, x = 0 ∨ m - 3 ≤ x)
    (incidence : xs.sum = m*(59-m))
    (coact : (xs.map fun x => x*(x-1)).sum = m*(m-1)*(54-m)) : False := by
  have h := sum_masks m xs mask
  rw [incidence, coact] at h
  have hgood : (m-1)*(54-m) < (m-4)*(59-m) := strict_ratio ⟨m,h1⟩ h0
  have hbad := Nat.mul_lt_mul_of_pos_left hgood (show 0 < m by omega)
  have e1 : (m-4)*(m*(59-m)) = m*((m-4)*(59-m)) := by ac_rfl
  rw [e1, Nat.mul_assoc] at h
  omega

end SmallHubArithmetic

#print axioms SmallHubArithmetic.strict_ratio
#print axioms SmallHubArithmetic.no_small_hub_masks
