import Lean

namespace SignNeighborhoods

def num {n : Nat} (p : Fin n → Bool) := (List.finRange n).countP p

theorem overlap_aux {α : Type} (xs : List α) (p q : α → Bool)
    (h : xs.length < xs.countP p + xs.countP q) :
    ∃ x ∈ xs, p x = true ∧ q x = true := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hp : p x = true <;> by_cases hq : q x = true
    · exact ⟨x, by simp, hp, hq⟩
    all_goals
      have h0 : xs.length < xs.countP p + xs.countP q := by
        simp [hp, hq] at h
        omega
      obtain ⟨y,hy,hp',hq'⟩ := ih h0
      exact ⟨y, by simp [hy], hp',hq'⟩

theorem all_count {α : Type} (xs : List α) (p : α → Bool)
    (h : ∀ x ∈ xs, p x = true) : xs.countP p = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hr : ∀ y ∈ xs, p y = true := by
      intro y hy
      exact h y (by simp [hy])
    simp [hx, ih hr]

theorem zero_count {α : Type} (xs : List α) (p : α → Bool)
    (h : ∀ x ∈ xs, p x = false) : xs.countP p = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hr : ∀ y ∈ xs, p y = false := by
      intro y hy
      exact h y (by simp [hy])
    simp [hx, ih hr]

theorem exists_of_num_pos {n : Nat} (p : Fin n → Bool) (h : 0 < num p) :
    ∃ i, p i = true := by
  obtain ⟨i, _, hi⟩ := List.countP_pos_iff.mp h
  exact ⟨i, hi⟩

theorem pos_of_value {n : Nat} {p : Fin n → Bool} (i : Fin n) (hi : p i = true) :
    0 < num p := by
  have h := List.countP_pos_iff.mpr ⟨i, List.mem_finRange i, hi⟩
  exact h

theorem no_sign_configuration
    (same cross : Fin 105 → Fin 105 → Bool)
    (lowPos lowNeg : Fin 114 → Fin 105 → Bool)
    (dense : ∀ p, 57 ≤ num (same p))
    (oppositeCap : ∀ n, num (fun p => cross p n) ≤ 6)
    (transfer : ∀ p q n, same p q = true → cross p n = cross q n)
    (mixedNeedsCross : ∀ l p n, lowPos l p = true → lowNeg l n = true → cross p n = true)
    (lowBalance : ∀ l, num (lowPos l) = num (lowNeg l))
    (positiveBudget : ∀ p, 2 * num (cross p) + num (fun l => lowPos l p) = 12) :
    False := by
  have eqCol : ∀ p q n, cross p n = cross q n := by
    intro p q n
    have h : (List.finRange 105).length <
        (List.finRange 105).countP (same p) + (List.finRange 105).countP (same q) := by
      have hp := dense p
      have hq := dense q
      unfold num at hp hq
      simp
      omega
    obtain ⟨r,_,hp,hq⟩ := overlap_aux _ _ _ h
    exact (transfer p r n hp).trans (transfer q r n hq).symm
  have noCross : ∀ p n, cross p n = false := by
    intro p n
    by_cases h : cross p n = true
    · have hc : ∀ q ∈ List.finRange 105, cross q n = true :=
        fun q _ => (eqCol q p n).trans h
      have hz := all_count (List.finRange 105) (fun q => cross q n) hc
      have hn := oppositeCap n
      unfold num at hn
      simp at hz
      omega
    · simpa using h
  let p : Fin 105 := ⟨0, by decide⟩
  have hCross : num (cross p) = 0 := zero_count _ _ (fun n _ => noCross p n)
  have hBudget := positiveBudget p
  have hLow : 0 < num (fun l => lowPos l p) := by omega
  obtain ⟨l,hl⟩ := exists_of_num_pos _ hLow
  have hp := pos_of_value p hl
  have hn : 0 < num (lowNeg l) := by rw [← lowBalance l]; exact hp
  obtain ⟨n,hn⟩ := exists_of_num_pos _ hn
  have bad := mixedNeedsCross l p n hl hn
  rw [noCross p n] at bad
  contradiction

theorem no_sign_configuration_of_degrees
    (same cross : Fin 105 → Fin 105 → Bool)
    (lowPos lowNeg : Fin 114 → Fin 105 → Bool)
    (symmetric : ∀ p q, same p q = same q p)
    (posDegree : ∀ p, num (same p) + num (cross p) + num (fun l => lowPos l p) = 69)
    (posBudget : ∀ p, 2 * num (cross p) + num (fun l => lowPos l p) = 12)
    (negBudget : ∀ n, 2 * num (fun p => cross p n) + num (fun l => lowNeg l n) = 12)
    (sameNeedsCross : ∀ p q n, same p q = true → cross q n = true → cross p n = true)
    (mixedNeedsCross : ∀ l p n, lowPos l p = true → lowNeg l n = true → cross p n = true)
    (lowBalance : ∀ l, num (lowPos l) = num (lowNeg l)) : False := by
  apply no_sign_configuration same cross lowPos lowNeg _ _ _
    mixedNeedsCross lowBalance posBudget
  · intro p
    have hd := posDegree p
    have hb := posBudget p
    omega
  · intro n
    have hb := negBudget n
    omega
  · intro p q n hpq
    have hqp : same q p = true := by rw [← symmetric p q]; exact hpq
    cases hp : cross p n <;> cases hq : cross q n
    · rfl
    · have hf := sameNeedsCross p q n hpq hq
      simp_all
    · have hf := sameNeedsCross q p n hqp hp
      simp_all
    · rfl

end SignNeighborhoods

#print axioms SignNeighborhoods.overlap_aux
#print axioms SignNeighborhoods.no_sign_configuration_of_degrees
