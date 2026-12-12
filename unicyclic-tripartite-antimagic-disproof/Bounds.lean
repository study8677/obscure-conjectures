import Lower

namespace AntimagicTriangle

theorem complement_sum (m : Nat) (l : List Nat) (h : ∀ x ∈ l, x ≤ m+1) :
    (l.map (fun x => m+1-x)).sum + l.sum = l.length*(m+1) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem upper_distinct {m : Nat} {l : List Nat} (hd : l.Nodup)
    (h : ∀ x ∈ l, x ≤ m) :
    floorSum 1 l.length + l.sum ≤ l.length*(m+1) := by
  have hm : (l.map (fun x => m+1-x)).Nodup := by
    change List.Pairwise (· ≠ ·) (l.map (fun x => m+1-x))
    rw [List.pairwise_map]
    exact hd.imp_of_mem (by
      intro x y hx hy hxy heq
      have h1 := h x hx
      have h2 := h y hy
      omega)
  have hb := distinct_sum_bound 1 hm (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have h1 := h y hy
    omega)
  rw [List.length_map] at hb
  have hc := complement_sum m l (fun x hx => Nat.le_succ_of_le (h x hx))
  omega

theorem eighteen_labels {l : List Nat} (hl : l.length=18) (hd : l.Nodup)
    (h : ∀ x ∈ l, x≤24) : l.sum ≤ 279 := by
  have h' := upper_distinct hd h
  rw [hl] at h'
  change 171+l.sum ≤ 450 at h'
  omega

theorem excludes_three_leaves_numbers {A B : Nat}
    (hAB : 67 ≤ A+B) (hW : 3*(2*A+B) ≤ 279)
    (hPendant : 3*(B-24) ≤ A) : False := by omega

end AntimagicTriangle
