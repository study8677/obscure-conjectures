/-
  Remoteness/Segment.lean

  Exact definitions of segments, segment decompositions, and segment sequences for finite trees,
  plus the universal structural lower bounds for:
  - Starlike trees (`numBranchVertices G = 1`)
  - Double-branch trees (`numBranchVertices G = 2`, i.e., `(Δ, 2)`-trees)
-/

import Remoteness.Graph

namespace Remoteness

/-! ### Basic Arithmetic & List Helpers -/

def tri (m : Nat) : Nat := m * (m + 1) / 2

theorem tri_zero : tri 0 = 0 := rfl

theorem tri_succ (m : Nat) : tri (m + 1) = tri m + (m + 1) := by
  unfold tri
  have h : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by
    simp [Nat.add_mul, Nat.mul_add]; omega
  rw [h, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

theorem perm_sum_eq {l₁ l₂ : List Nat} (h : List.Perm l₁ l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem perm_flatMap {α β : Type} {l₁ l₂ : List α} (h : List.Perm l₁ l₂) (f : α → List β) :
    List.Perm (l₁.flatMap f) (l₂.flatMap f) := by
  induction h with
  | nil => simp
  | cons x _ ih => simpa [List.flatMap_cons] using ih.append_left (f x)
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem nodup_reverse_of {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup :=
  (List.reverse_perm l).symm.nodup_iff.mp h

theorem dropLast_append_getLast' {α : Type} (l : List α) (hne : l ≠ []) :
    l.dropLast ++ [l.getLast hne] = l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      have hne' : b :: bs ≠ [] := List.cons_ne_nil b bs
      simp only [List.dropLast_cons_of_ne_nil hne', List.getLast_cons hne', List.cons_append]
      rw [ih hne']

theorem map_get_finRange' {α : Type} (l : List α) :
    (List.finRange l.length).map l.get = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.get_eq_getElem]

theorem nodup_count_le_one {α : Type} [BEq α] [LawfulBEq α] (l : List α) (hnd : l.Nodup) (x : α) :
    l.count x ≤ 1 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd'⟩
    by_cases hax : a = x
    · subst hax
      have h0 : as.count a = 0 := List.count_eq_zero.mpr ha_not
      simp [h0]
    · have hne : (a == x) = false := beq_false_of_ne hax
      simp [List.count_cons, hne, ih hnd']

def segConst (D : List Nat) : Nat := (D.map tri).sum

theorem segConst_perm {D₁ D₂ : List Nat} (h : List.Perm D₁ D₂) :
    segConst D₁ = segConst D₂ :=
  perm_sum_eq (h.map tri)

theorem perm_finRange_of_nodup_mem {n : Nat} (l : List (Fin n))
    (hnd : l.Nodup) (hmem : ∀ x : Fin n, x ∈ l) :
    List.Perm l (List.finRange n) := by
  rw [List.perm_iff_count]
  intro x
  have hc1 : l.count x = 1 := by
    have hle := nodup_count_le_one l hnd x
    have hpos : 0 < l.count x := List.count_pos_iff.mpr (hmem x)
    omega
  have hc2 : (List.finRange n).count x = 1 := by
    have hle := nodup_count_le_one (List.finRange n) (List.nodup_finRange n) x
    have hpos : 0 < (List.finRange n).count x := List.count_pos_iff.mpr (List.mem_finRange x)
    omega
  rw [hc1, hc2]

theorem sum_map_eq_of_perm_finRange {n : Nat} (l : List (Fin n)) (f : Fin n → Nat)
    (hnd : l.Nodup) (hmem : ∀ x : Fin n, x ∈ l) :
    ((List.finRange n).map f).sum = (l.map f).sum :=
  perm_sum_eq ((perm_finRange_of_nodup_mem l hnd hmem).symm.map f)

theorem length_eq_of_perm_finRange {n : Nat} (l : List (Fin n))
    (hnd : l.Nodup) (hmem : ∀ x : Fin n, x ∈ l) :
    l.length = n := by
  have := (perm_finRange_of_nodup_mem l hnd hmem).length_eq
  simpa [List.length_finRange] using this

theorem nodup_flatMap_of_disjoint {α β : Type} (l : List α) (f : α → List β)
    (hnd_each : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ (i j : Fin l.length), i ≠ j →
      ∀ x, x ∈ f (l.get i) → x ∈ f (l.get j) → False) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hnd_each a List.mem_cons_self, ?_, ?_⟩
    · apply ih (fun x hx => hnd_each x (List.mem_cons_of_mem a hx))
      intro i j hij x hxi hxj
      have hne : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (a :: as).length) ≠
                 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
        intro h; apply hij; exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
      exact hdisj _ _ hne x hxi hxj
    · intro x hxa y hyas hxy
      subst hxy
      rw [List.mem_flatMap] at hyas
      rcases hyas with ⟨b, hb, hxb⟩
      rcases List.get_of_mem hb with ⟨j, rfl⟩
      have hne : (⟨0, Nat.zero_lt_succ as.length⟩ : Fin (a :: as).length) ≠
                 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
        intro h; exact Nat.noConfusion (congrArg Fin.val h)
      exact hdisj _ _ hne x hxa hxb

theorem sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → Nat) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem length_flatMap {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map (fun a => (f a).length)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.length_append, ih]

theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]; omega

theorem sum_map_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    (l.map (fun a => f a * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih, Nat.add_mul]

theorem countP_eq_one_iff {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = 1 ↔
      ∃ i : Fin l.length, p (l.get i) = true ∧ ∀ j : Fin l.length, p (l.get j) = true → j = i := by
  induction l with
  | nil =>
    constructor
    · intro h; simp at h
    · rintro ⟨i, _⟩; exact Fin.elim0 i
  | cons a as ih =>
    constructor
    · intro h
      cases hpa : p a with
      | true =>
        simp [hpa] at h
        refine ⟨⟨0, Nat.zero_lt_succ _⟩, by simpa [List.get_eq_getElem] using hpa, ?_⟩
        intro j hj
        cases hjv : j.val with
        | zero => exact Fin.ext hjv
        | succ k =>
          have hlt : k + 1 < (a :: as).length := hjv ▸ j.isLt
          have hk : k < as.length := by rw [List.length_cons] at hlt; omega
          have hmem : as[k]'hk ∈ as := List.getElem_mem hk
          have hpk : p (as[k]'hk) = true := by simpa [List.get_eq_getElem, hjv] using hj
          have hpos : 0 < as.countP p := List.countP_pos_iff.mpr ⟨as[k]'hk, hmem, hpk⟩
          have hz : as.countP p = 0 := List.countP_eq_zero.mpr (by simpa using h)
          omega
      | false =>
        simp [hpa] at h
        rcases ih.mp h with ⟨i, hi, huniq⟩
        refine ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, by simpa [List.get_eq_getElem] using hi, ?_⟩
        intro j hj
        cases hjv : j.val with
        | zero =>
          have : p a = true := by simpa [List.get_eq_getElem, hjv] using hj
          rw [hpa] at this; cases this
        | succ k =>
          have hlt : k + 1 < (a :: as).length := hjv ▸ j.isLt
          have hk : k < as.length := by rw [List.length_cons] at hlt; omega
          have hjk : p (as.get ⟨k, hk⟩) = true := by simpa [List.get_eq_getElem, hjv] using hj
          have heq := huniq ⟨k, hk⟩ hjk
          exact Fin.ext (by rw [hjv]; exact congrArg (· + 1) (congrArg Fin.val heq))
    · rintro ⟨i, hi, huniq⟩
      cases hiv : i.val with
      | zero =>
        have hpa : p a = true := by simpa [List.get_eq_getElem, hiv] using hi
        have hzero : as.countP p = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          rcases List.get_of_mem hx with ⟨k, rfl⟩
          intro hpx
          have h1 : p ((a :: as).get ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) = true := by
            simpa [List.get_eq_getElem] using hpx
          have heq := huniq ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ h1
          have hval := congrArg Fin.val heq
          simp only [hiv] at hval
          omega
        simp [hpa, hzero]
      | succ k =>
        have hpa : p a = false := by
          cases h : p a
          · rfl
          · have h0 : p ((a :: as).get ⟨0, Nat.zero_lt_succ _⟩) = true := by
              simpa [List.get_eq_getElem] using h
            have heq := huniq ⟨0, Nat.zero_lt_succ _⟩ h0
            have hval := congrArg Fin.val heq
            simp only [hiv] at hval
            omega
        have hlt : k + 1 < (a :: as).length := hiv ▸ i.isLt
        have hk : k < as.length := by rw [List.length_cons] at hlt; omega
        have has1 : as.countP p = 1 := by
          rw [ih]
          refine ⟨⟨k, hk⟩, by simpa [List.get_eq_getElem, hiv] using hi, ?_⟩
          intro j hj
          have h1 : p ((a :: as).get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) = true := by
            simpa [List.get_eq_getElem] using hj
          have heq := huniq ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ h1
          have hval : j.val + 1 = i.val := congrArg Fin.val heq
          exact Fin.ext (by show j.val = k; omega)
        simp [hpa, has1]

theorem perm_partition_two {α : Type} (l : List α) (p : α → Bool) :
    List.Perm l (l.filter p ++ l.filter (fun x => !p x)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hpx : p x with
    | true =>
      simp only [List.filter_cons, hpx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact ih.cons x
    | false =>
      simp only [List.filter_cons, hpx, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      exact (ih.cons x).trans List.perm_middle.symm

/-! ### Walk Edge List and Concatenation Helpers -/

namespace Walk

def castEnd {n : Nat} {G : SimpleGraph n} {u v v' : Fin n}
    (h : v = v') (w : Walk G u v) : Walk G u v' := h ▸ w

theorem castEnd_verts {n : Nat} {G : SimpleGraph n} {u v v' : Fin n}
    (h : v = v') (w : Walk G u v) : (w.castEnd h).verts = w.verts := by
  cases h; rfl

theorem castEnd_len {n : Nat} {G : SimpleGraph n} {u v v' : Fin n}
    (h : v = v') (w : Walk G u v) : (w.castEnd h).len = w.len := by
  cases h; rfl

def castBoth {n : Nat} {G : SimpleGraph n} {u u' v v' : Fin n}
    (hu : u = u') (hv : v = v') (w : Walk G u v) : Walk G u' v' :=
  hu ▸ hv ▸ w

theorem castBoth_verts {n : Nat} {G : SimpleGraph n} {u u' v v' : Fin n}
    (hu : u = u') (hv : v = v') (w : Walk G u v) :
    (w.castBoth hu hv).verts = w.verts := by
  cases hu; cases hv; rfl

def edges {n : Nat} {G : SimpleGraph n} {u v : Fin n} : Walk G u v → List (Fin n × Fin n)
  | nil _ => []
  | @cons _ _ a b _ _ rest => (a, b) :: rest.edges

def hasEdge {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v) (x y : Fin n) : Prop :=
  (x, y) ∈ w.edges ∨ (y, x) ∈ w.edges

def hasEdgeB {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v) (x y : Fin n) : Bool :=
  decide ((x, y) ∈ w.edges ∨ (y, x) ∈ w.edges)

theorem hasEdgeB_eq_true {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v) (x y : Fin n) :
    w.hasEdgeB x y = true ↔ w.hasEdge x y :=
  decide_eq_true_iff

theorem edges_adj {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v)
    {x y : Fin n} (h : (x, y) ∈ w.edges) : G.adj x y = true := by
  induction w with
  | nil _ => simp [edges] at h
  | @cons a b _ hab rest ih =>
    simp [edges] at h
    rcases h with ⟨rfl, rfl⟩ | h'
    · exact hab
    · exact ih h'

theorem hasEdge_symm {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v)
    {x y : Fin n} (h : w.hasEdge x y) : w.hasEdge y x :=
  h.symm

theorem hasEdge_mem_verts_left {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v)
    {x y : Fin n} (h : w.hasEdge x y) : x ∈ w.verts := by
  induction w with
  | nil _ => rcases h with h | h <;> simp [edges] at h
  | @cons a b _ hab rest ih =>
    rcases h with h | h
    · simp [edges] at h
      rcases h with ⟨rfl, rfl⟩ | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih (Or.inl h'))
    · simp [edges] at h
      rcases h with ⟨rfl, rfl⟩ | h'
      · exact List.mem_cons_of_mem _ rest.start_mem_verts
      · exact List.mem_cons_of_mem _ (ih (Or.inr h'))

theorem hasEdge_mem_verts_right {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v)
    {x y : Fin n} (h : w.hasEdge x y) : y ∈ w.verts :=
  w.hasEdge_mem_verts_left h.symm

theorem edges_append {n : Nat} {G : SimpleGraph n} {u v w : Fin n}
    (p : Walk G u v) (q : Walk G v w) :
    (p.append q).edges = p.edges ++ q.edges := by
  induction p with
  | nil _ => rfl
  | cons _ rest ih => simp [append, edges, ih]

theorem hasEdge_reverse_iff {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (w : Walk G u v) (x y : Fin n) :
    w.reverse.hasEdge x y ↔ w.hasEdge x y := by
  induction w with
  | nil _ => simp [reverse, hasEdge, edges]
  | @cons a b _ hab rest ih =>
    simp only [reverse, hasEdge, edges_append, List.mem_append, edges, List.mem_cons,
               List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro ((h | ⟨rfl, rfl⟩) | (h | ⟨rfl, rfl⟩))
      · rcases ih.mp (Or.inl h) with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · rcases ih.mp (Or.inr h) with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr (Or.inr h')
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · rintro ((⟨rfl, rfl⟩ | h) | (⟨rfl, rfl⟩ | h))
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · rcases ih.mpr (Or.inl h) with h' | h'
        · exact Or.inl (Or.inl h')
        · exact Or.inr (Or.inl h')
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · rcases ih.mpr (Or.inr h) with h' | h'
        · exact Or.inl (Or.inl h')
        · exact Or.inr (Or.inl h')

theorem append_verts_eq {n : Nat} {G : SimpleGraph n} {u v w : Fin n}
    (p : Walk G u v) (q : Walk G v w) :
    (p.append q).verts = p.verts.dropLast ++ q.verts := by
  induction p with
  | nil _ => simp [append, verts]
  | @cons a b _ _ rest ih =>
    cases rest with
    | nil _ => simp [append, verts]
    | cons hbc r =>
      have hne : (Walk.cons hbc r).verts ≠ [] := by simp [verts]
      show a :: ((Walk.cons hbc r).append q).verts =
           (a :: (Walk.cons hbc r).verts).dropLast ++ q.verts
      rw [ih, List.dropLast_cons_of_ne_nil hne, List.cons_append]

theorem reverse_verts {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v) :
    w.reverse.verts = w.verts.reverse := by
  induction w with
  | nil _ => rfl
  | @cons a b _ hab rest ih =>
    simp only [reverse, append_verts_eq, ih, verts, List.reverse_cons]
    have hne : rest.verts.reverse ≠ [] := by
      cases rest <;> simp [verts]
    have hlast : rest.verts.reverse.getLast hne = b := by
      cases rest with
      | nil _ => simp [verts]
      | cons _ _ => simp [verts]
    have hdl : rest.verts.reverse.dropLast ++ [b] = rest.verts.reverse := by
      have := dropLast_append_getLast' rest.verts.reverse hne
      simpa [hlast] using this
    calc rest.verts.reverse.dropLast ++ [b, a]
        = (rest.verts.reverse.dropLast ++ [b]) ++ [a] := by simp [List.append_assoc]
      _ = rest.verts.reverse ++ [a] := by rw [hdl]

theorem reverse_nodup {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v)
    (h : w.verts.Nodup) : w.reverse.verts.Nodup := by
  rw [reverse_verts]
  exact nodup_reverse_of h

theorem verts_eq_cons_tail {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v) :
    w.verts = u :: w.verts.tail := by
  cases w <;> rfl

theorem tail_length {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v) :
    w.verts.tail.length = w.len := by
  have h := w.verts_length
  rw [w.verts_eq_cons_tail, List.length_cons] at h
  omega

theorem tail_nodup {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v)
    (h : w.verts.Nodup) : w.verts.tail.Nodup := by
  rw [w.verts_eq_cons_tail] at h
  exact (List.nodup_cons.mp h).2

theorem start_not_mem_tail {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v)
    (h : w.verts.Nodup) : u ∉ w.verts.tail := by
  rw [w.verts_eq_cons_tail] at h
  exact (List.nodup_cons.mp h).1

theorem end_mem_tail {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v)
    (hlen : 0 < w.len) : v ∈ w.verts.tail := by
  cases w with
  | nil _ => simp [len] at hlen
  | cons _ rest => exact rest.end_mem_verts

theorem start_ne_end {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v)
    (hnd : w.verts.Nodup) (hlen : 0 < w.len) : u ≠ v := by
  intro heq
  subst heq
  exact w.start_not_mem_tail hnd (w.end_mem_tail hlen)

theorem internal_two_edges {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (w : Walk G u v) (hnd : w.verts.Nodup) {x : Fin n}
    (hx : x ∈ w.verts) (hxu : x ≠ u) (hxv : x ≠ v) :
    ∃ a b : Fin n, a ≠ b ∧ w.hasEdge x a ∧ w.hasEdge x b := by
  induction w with
  | nil u =>
    simp [verts] at hx
    exact absurd hx hxu
  | @cons p q r hpq rest ih =>
    by_cases hxq : x = q
    · subst hxq
      cases rest with
      | nil _ => exact absurd rfl hxv
      | @cons _ s _ hqs rest' =>
        have hps : p ≠ s := by
          intro h; subst h
          have h1 := (List.nodup_cons.mp hnd).1
          simp [verts] at h1
          exact h1.2 rest'.start_mem_verts
        refine ⟨p, s, hps, ?_, ?_⟩
        · exact Or.inr (by simp [edges])
        · exact Or.inl (by simp [edges])
    · have hx' : x ∈ rest.verts := by
        simp [verts] at hx
        exact hx.resolve_left hxu
      rcases ih (List.nodup_cons.mp hnd).2 hx' hxq hxv with ⟨a, b, hab, ha, hb⟩
      refine ⟨a, b, hab, ?_, ?_⟩
      · rcases ha with ha | ha
        · exact Or.inl (List.mem_cons_of_mem _ ha)
        · exact Or.inr (List.mem_cons_of_mem _ ha)
      · rcases hb with hb | hb
        · exact Or.inl (List.mem_cons_of_mem _ hb)
        · exact Or.inr (List.mem_cons_of_mem _ hb)

theorem mem_verts_hasEdge {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (w : Walk G u v) (hlen : 0 < w.len) {x : Fin n} (hx : x ∈ w.verts) :
    ∃ y : Fin n, w.hasEdge x y := by
  induction w with
  | nil _ => simp [len] at hlen
  | @cons a b c hab rest ih =>
    simp [verts] at hx
    rcases hx with rfl | hx'
    · exact ⟨b, Or.inl (by simp [edges])⟩
    · cases rest with
      | nil _ =>
        simp [verts] at hx'
        subst hx'
        exact ⟨a, Or.inr (by simp [edges])⟩
      | cons hbc rest' =>
        rcases ih (by simp [len]) hx' with ⟨y, hy⟩
        rcases hy with hy | hy
        · exact ⟨y, Or.inl (List.mem_cons_of_mem _ hy)⟩
        · exact ⟨y, Or.inr (List.mem_cons_of_mem _ hy)⟩

theorem start_hasEdge {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (w : Walk G u v) (hlen : 0 < w.len) :
    ∃ y : Fin n, (u, y) ∈ w.edges := by
  cases w with
  | nil _ => simp [len] at hlen
  | @cons _ b _ _ _ => exact ⟨b, List.mem_cons_self⟩

theorem verts_getLast {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v) :
    ∀ hne : w.verts ≠ [], w.verts.getLast hne = v := by
  induction w with
  | nil _ => intro _; rfl
  | cons _ rest ih =>
    intro hne
    have hne' : rest.verts ≠ [] := by cases rest <;> simp [verts]
    simpa [verts, List.getLast_cons hne'] using ih hne'

theorem append_nodup {n : Nat} {G : SimpleGraph n} {u v w : Fin n}
    (p : Walk G u v) (q : Walk G v w)
    (hp : p.verts.Nodup) (hq : q.verts.Nodup)
    (hdisj : ∀ x, x ∈ p.verts → x ∈ q.verts → x = v) :
    (p.append q).verts.Nodup := by
  rw [append_verts_eq, List.nodup_append]
  refine ⟨(List.dropLast_sublist p.verts).nodup hp, hq, ?_⟩
  intro x hx_p y hy_q hxy
  subst hxy
  have hx_p' : x ∈ p.verts := (List.dropLast_sublist p.verts).subset hx_p
  have hxv : x = v := hdisj x hx_p' hy_q
  subst hxv
  have hne : p.verts ≠ [] := by cases p <;> simp [verts]
  have hlast : p.verts.getLast hne = x := p.verts_getLast hne
  have heq := dropLast_append_getLast' p.verts hne
  rw [hlast] at heq
  rw [← heq] at hp
  exact (List.nodup_append.mp hp).2.2 x hx_p x List.mem_cons_self rfl

theorem sum_tail_linear {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (w : Walk G u v) (hT : IsTree G) (hnd : w.verts.Nodup)
    (x : Fin n) (base : Nat) (p0 : Walk G x u) (hp0_nd : p0.verts.Nodup)
    (hp0_len : p0.len = base)
    (hdisj : ∀ z, z ∈ p0.verts → z ∈ w.verts → z = u) :
    (w.verts.tail.map (graphDist G x)).sum = w.len * base + tri w.len := by
  induction w generalizing base with
  | nil _ => simp [verts, len, tri]
  | @cons a b c hab rest ih =>
    have hb_not_p0 : b ∉ p0.verts := by
      intro hmem
      have hba : b = a := hdisj b hmem (List.mem_cons_of_mem a rest.start_mem_verts)
      subst hba
      rw [G.loopless] at hab; cases hab
    let step : Walk G a b := Walk.cons hab (Walk.nil b)
    have hstep_nd : step.verts.Nodup := by
      simp [step, verts]
      intro h; subst h; rw [G.loopless] at hab; cases hab
    have hp1_nd : (p0.append step).verts.Nodup := by
      apply append_nodup p0 step hp0_nd hstep_nd
      intro z hz1 hz2
      simp [step, verts] at hz2
      rcases hz2 with rfl | rfl
      · rfl
      · exact absurd hz1 hb_not_p0
    have hdist_b : graphDist G x b = base + 1 := by
      rw [graphDist_eq_simple_walk_len hT (p0.append step) hp1_nd, append_len, hp0_len]
      rfl
    have hdisj_rest : ∀ z, z ∈ (p0.append step).verts → z ∈ rest.verts → z = b := by
      intro z hz1 hz2
      rw [append_verts_eq] at hz1
      simp only [List.mem_append, step, verts, List.mem_cons, List.not_mem_nil, or_false] at hz1
      rcases hz1 with hz_p0 | (rfl | rfl)
      · have hz_p0' : z ∈ p0.verts := (List.dropLast_sublist p0.verts).subset hz_p0
        have hza : z = a := hdisj z hz_p0' (List.mem_cons_of_mem a hz2)
        subst hza
        exact absurd hz2 (List.nodup_cons.mp hnd).1
      · exact absurd hz2 (List.nodup_cons.mp hnd).1
      · rfl
    have hih := ih (List.nodup_cons.mp hnd).2 (base + 1) (p0.append step) hp1_nd
      (by rw [append_len, hp0_len]; rfl) hdisj_rest
    have htail : (Walk.cons hab rest).verts.tail = b :: rest.verts.tail := by
      cases rest <;> rfl
    rw [htail, List.map_cons, List.sum_cons, hdist_b, hih]
    simp only [len]
    rw [tri_succ]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

theorem sum_verts_from_end {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (w : Walk G u v) (hT : IsTree G) (hnd : w.verts.Nodup) :
    (w.verts.map (graphDist G v)).sum = tri w.len := by
  have hrev := sum_tail_linear w.reverse hT (reverse_nodup w hnd) v 0 (Walk.nil v)
    (by simp [verts]) rfl (fun z hz _ => by simpa [verts] using hz)
  rw [reverse_len, Nat.mul_zero, Nat.zero_add] at hrev
  have hverts : w.reverse.verts = v :: w.reverse.verts.tail := w.reverse.verts_eq_cons_tail
  have hsum_rev : (w.reverse.verts.map (graphDist G v)).sum = tri w.len := by
    rw [hverts, List.map_cons, List.sum_cons, graphDist_self G hT.1 v, Nat.zero_add, hrev]
  rw [reverse_verts] at hsum_rev
  have hperm : List.Perm w.verts w.verts.reverse := (List.reverse_perm w.verts).symm
  rw [perm_sum_eq (hperm.map (graphDist G v))]
  exact hsum_rev

end Walk

/-! ### Segments and Segment Decompositions -/

structure Seg {n : Nat} (G : SimpleGraph n) where
  startVert : Fin n
  endVert : Fin n
  walk : Walk G startVert endVert
  nodup : walk.verts.Nodup
  len_pos : 0 < walk.len
  start_term : deg G startVert ≠ 2
  end_term : deg G endVert ≠ 2
  internal_deg2 : ∀ x ∈ walk.verts, x ≠ startVert → x ≠ endVert → deg G x = 2

namespace Seg

def len {n : Nat} {G : SimpleGraph n} (s : Seg G) : Nat := s.walk.len
def verts {n : Nat} {G : SimpleGraph n} (s : Seg G) : List (Fin n) := s.walk.verts
def nonStartVerts {n : Nat} {G : SimpleGraph n} (s : Seg G) : List (Fin n) := s.walk.verts.tail
def hasEdge {n : Nat} {G : SimpleGraph n} (s : Seg G) (x y : Fin n) : Prop := s.walk.hasEdge x y
def hasEdgeB {n : Nat} {G : SimpleGraph n} (s : Seg G) (x y : Fin n) : Bool := s.walk.hasEdgeB x y

theorem hasEdgeB_eq_true {n : Nat} {G : SimpleGraph n} (s : Seg G) (x y : Fin n) :
    s.hasEdgeB x y = true ↔ s.hasEdge x y :=
  Walk.hasEdgeB_eq_true s.walk x y

theorem start_ne_end {n : Nat} {G : SimpleGraph n} (s : Seg G) :
    s.startVert ≠ s.endVert :=
  s.walk.start_ne_end s.nodup s.len_pos

theorem nonStartVerts_length {n : Nat} {G : SimpleGraph n} (s : Seg G) :
    s.nonStartVerts.length = s.len :=
  s.walk.tail_length

theorem nonStartVerts_nodup {n : Nat} {G : SimpleGraph n} (s : Seg G) :
    s.nonStartVerts.Nodup :=
  s.walk.tail_nodup s.nodup

theorem start_not_mem_nonStartVerts {n : Nat} {G : SimpleGraph n} (s : Seg G) :
    s.startVert ∉ s.nonStartVerts :=
  s.walk.start_not_mem_tail s.nodup

theorem end_mem_nonStartVerts {n : Nat} {G : SimpleGraph n} (s : Seg G) :
    s.endVert ∈ s.nonStartVerts :=
  s.walk.end_mem_tail s.len_pos

theorem verts_eq_cons_nonStartVerts {n : Nat} {G : SimpleGraph n} (s : Seg G) :
    s.verts = s.startVert :: s.nonStartVerts :=
  s.walk.verts_eq_cons_tail

theorem mem_nonStartVerts_ne_start {n : Nat} {G : SimpleGraph n} (s : Seg G)
    {x : Fin n} (hx : x ∈ s.nonStartVerts) : x ≠ s.startVert :=
  fun h => s.start_not_mem_nonStartVerts (h ▸ hx)

theorem mem_nonStartVerts_mem_verts {n : Nat} {G : SimpleGraph n} (s : Seg G)
    {x : Fin n} (hx : x ∈ s.nonStartVerts) : x ∈ s.verts := by
  rw [s.verts_eq_cons_nonStartVerts]
  exact List.mem_cons_of_mem _ hx

def reverse {n : Nat} {G : SimpleGraph n} (s : Seg G) : Seg G where
  startVert := s.endVert
  endVert := s.startVert
  walk := s.walk.reverse
  nodup := Walk.reverse_nodup s.walk s.nodup
  len_pos := by rw [Walk.reverse_len]; exact s.len_pos
  start_term := s.end_term
  end_term := s.start_term
  internal_deg2 := fun x hx h1 h2 =>
    s.internal_deg2 x (by rw [Walk.reverse_verts] at hx; exact List.mem_reverse.mp hx) h2 h1

theorem reverse_len {n : Nat} {G : SimpleGraph n} (s : Seg G) :
    s.reverse.len = s.len := Walk.reverse_len s.walk

theorem reverse_hasEdge_iff {n : Nat} {G : SimpleGraph n} (s : Seg G) (x y : Fin n) :
    s.reverse.hasEdge x y ↔ s.hasEdge x y := Walk.hasEdge_reverse_iff s.walk x y

theorem reverse_hasEdgeB {n : Nat} {G : SimpleGraph n} (s : Seg G) (x y : Fin n) :
    s.reverse.hasEdgeB x y = s.hasEdgeB x y := by
  unfold hasEdgeB Walk.hasEdgeB
  exact decide_eq_decide.mpr (s.reverse_hasEdge_iff x y)

theorem reverse_verts {n : Nat} {G : SimpleGraph n} (s : Seg G) :
    s.reverse.verts = s.verts.reverse := Walk.reverse_verts s.walk

end Seg

/-- Every undirected edge of `G` belongs to a unique segment in `segs`. -/
def IsSegmentDecomp {n : Nat} (G : SimpleGraph n) (segs : List (Seg G)) : Prop :=
  ∀ u v : Fin n, G.adj u v = true → segs.countP (fun s => s.hasEdgeB u v) = 1

/-- Exact definition of segment sequence of a tree (matching arXiv:2611.27685). -/
def HasSegmentSequence {n : Nat} (G : SimpleGraph n) (D : List Nat) : Prop :=
  List.Pairwise (· ≥ ·) D ∧
  ∃ segs : List (Seg G), IsSegmentDecomp G segs ∧ List.Perm (segs.map Seg.len) D

theorem IsSegmentDecomp.unique_idx {n : Nat} {G : SimpleGraph n} {segs : List (Seg G)}
    (hD : IsSegmentDecomp G segs) {u v : Fin n} (hadj : G.adj u v = true) :
    ∃ i : Fin segs.length,
      (segs.get i).hasEdge u v ∧
      ∀ j : Fin segs.length, (segs.get j).hasEdge u v → j = i := by
  rcases (countP_eq_one_iff segs (fun s => s.hasEdgeB u v)).mp (hD u v hadj) with ⟨i, hi, huniq⟩
  exact ⟨i, (Seg.hasEdgeB_eq_true _ _ _).mp hi, fun j hj => huniq j ((Seg.hasEdgeB_eq_true _ _ _).mpr hj)⟩

theorem IsSegmentDecomp.perm {n : Nat} {G : SimpleGraph n} {segs₁ segs₂ : List (Seg G)}
    (hperm : List.Perm segs₁ segs₂) (hD : IsSegmentDecomp G segs₁) :
    IsSegmentDecomp G segs₂ := by
  intro u v hadj
  rw [← hperm.countP_eq]
  exact hD u v hadj

theorem IsSegmentDecomp.map_reorient {n : Nat} {G : SimpleGraph n} {segs : List (Seg G)}
    (f : Seg G → Seg G) (hf : ∀ s u v, (f s).hasEdgeB u v = s.hasEdgeB u v)
    (hD : IsSegmentDecomp G segs) :
    IsSegmentDecomp G (segs.map f) := by
  intro u v hadj
  rw [List.countP_map]
  have heq : (fun s => (f s).hasEdgeB u v) = (fun s => s.hasEdgeB u v) := by
    funext s; exact hf s u v
  simp only [Function.comp_def]
  rw [heq]
  exact hD u v hadj

/-! ### Disjointness & Degree Lemmas for Segment Decompositions -/

theorem seg_deg2_unique {n : Nat} {G : SimpleGraph n} {segs : List (Seg G)}
    (hD : IsSegmentDecomp G segs) {i j : Fin segs.length} {x : Fin n}
    (hx_i : x ∈ (segs.get i).verts) (hdeg2 : deg G x = 2)
    (hx_j : x ∈ (segs.get j).verts) : i = j := by
  have hne1 : x ≠ (segs.get i).startVert := fun h => (segs.get i).start_term (h ▸ hdeg2)
  have hne2 : x ≠ (segs.get i).endVert := fun h => (segs.get i).end_term (h ▸ hdeg2)
  rcases Walk.internal_two_edges (segs.get i).walk (segs.get i).nodup hx_i hne1 hne2 with
    ⟨a, b, hab, hxa, hxb⟩
  rcases Walk.mem_verts_hasEdge (segs.get j).walk (segs.get j).len_pos hx_j with ⟨y, hxy⟩
  have hadj_y : G.adj x y = true := by
    rcases hxy with h | h
    · exact Walk.edges_adj _ h
    · exact G.symm y x ▸ Walk.edges_adj _ h
  have hadj_a : G.adj x a = true := by
    rcases hxa with h | h
    · exact Walk.edges_adj _ h
    · exact G.symm a x ▸ Walk.edges_adj _ h
  have hadj_b : G.adj x b = true := by
    rcases hxb with h | h
    · exact Walk.edges_adj _ h
    · exact G.symm b x ▸ Walk.edges_adj _ h
  have hy_ab : y = a ∨ y = b := by
    have ha_mem : a ∈ neighbors G x := (mem_neighbors_iff G x a).mpr hadj_a
    have hb_mem : b ∈ neighbors G x := (mem_neighbors_iff G x b).mpr hadj_b
    have hy_mem : y ∈ neighbors G x := (mem_neighbors_iff G x y).mpr hadj_y
    have hlen : (neighbors G x).length = 2 := hdeg2
    cases hn : neighbors G x with
    | nil => rw [hn] at hlen; simp at hlen
    | cons p rest =>
      cases rest with
      | nil => rw [hn] at hlen; simp at hlen
      | cons q rest' =>
        cases rest' with
        | cons _ _ => rw [hn] at hlen; simp at hlen
        | nil =>
          rw [hn] at ha_mem hb_mem hy_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_mem hb_mem hy_mem
          rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
          · exact absurd rfl hab
          · exact hy_mem
          · exact hy_mem.symm
          · exact absurd rfl hab
  rcases hy_ab with rfl | rfl
  · rcases hD.unique_idx hadj_a with ⟨k, _, hk⟩
    rw [hk i hxa, hk j hxy]
  · rcases hD.unique_idx hadj_b with ⟨k, _, hk⟩
    rw [hk i hxb, hk j hxy]

theorem seg_leaf_unique {n : Nat} {G : SimpleGraph n} {segs : List (Seg G)}
    (hD : IsSegmentDecomp G segs) {i j : Fin segs.length} {x : Fin n}
    (hx_i : x ∈ (segs.get i).verts) (hleaf : deg G x = 1)
    (hx_j : x ∈ (segs.get j).verts) : i = j := by
  rcases Walk.mem_verts_hasEdge (segs.get i).walk (segs.get i).len_pos hx_i with ⟨a, hxa⟩
  rcases Walk.mem_verts_hasEdge (segs.get j).walk (segs.get j).len_pos hx_j with ⟨b, hxb⟩
  have hadj_a : G.adj x a = true := by
    rcases hxa with h | h
    · exact Walk.edges_adj _ h
    · exact G.symm a x ▸ Walk.edges_adj _ h
  have hadj_b : G.adj x b = true := by
    rcases hxb with h | h
    · exact Walk.edges_adj _ h
    · exact G.symm b x ▸ Walk.edges_adj _ h
  have hab : a = b := by
    have ha_mem : a ∈ neighbors G x := (mem_neighbors_iff G x a).mpr hadj_a
    have hb_mem : b ∈ neighbors G x := (mem_neighbors_iff G x b).mpr hadj_b
    have hlen : (neighbors G x).length = 1 := hleaf
    cases hn : neighbors G x with
    | nil => rw [hn] at hlen; simp at hlen
    | cons p rest =>
      cases rest with
      | cons _ _ => rw [hn] at hlen; simp at hlen
      | nil =>
        rw [hn] at ha_mem hb_mem
        simp only [List.mem_singleton] at ha_mem hb_mem
        rw [ha_mem, hb_mem]
  subst hab
  rcases hD.unique_idx hadj_a with ⟨k, _, hk⟩
  rw [hk i hxa, hk j hxb]

theorem seg_nonbranch_unique {n : Nat} {G : SimpleGraph n} {segs : List (Seg G)}
    (hD : IsSegmentDecomp G segs) {i j : Fin segs.length} {x : Fin n}
    (hx_i : x ∈ (segs.get i).verts) (hx_j : x ∈ (segs.get j).verts)
    (hnb : deg G x < 3) : i = j := by
  have hpos : 0 < deg G x := by
    rcases Walk.mem_verts_hasEdge (segs.get i).walk (segs.get i).len_pos hx_i with ⟨a, hxa⟩
    have hadj : G.adj x a = true := by
      rcases hxa with h | h
      · exact Walk.edges_adj _ h
      · exact G.symm a x ▸ Walk.edges_adj _ h
    exact List.length_pos_of_mem ((mem_neighbors_iff G x a).mpr hadj)
  have h12 : deg G x = 1 ∨ deg G x = 2 := by omega
  rcases h12 with h1 | h2
  · exact seg_leaf_unique hD hx_i h1 hx_j
  · exact seg_deg2_unique hD hx_i h2 hx_j

private theorem walk_closed_mem {n : Nat} {G : SimpleGraph n} {P : Fin n → Prop}
    (hclosed : ∀ x, P x → ∀ y, G.adj x y = true → P y)
    {u v : Fin n} (w : Walk G u v) (hu : P u) : P v := by
  induction w with
  | nil _ => exact hu
  | @cons p q _ hpq _ ih => exact ih (hclosed p hu q hpq)

theorem seg_not_both_leaves {n : Nat} {G : SimpleGraph n} (hConn : IsConnected G)
    (b : Fin n) (hb : deg G b ≥ 3) (s : Seg G)
    (h1 : deg G s.startVert = 1) (h2 : deg G s.endVert = 1) : False := by
  have hclosed : ∀ x, x ∈ s.verts → ∀ y, G.adj x y = true → y ∈ s.verts := by
    intro x hx y hadj
    by_cases hxs : x = s.startVert
    · subst hxs
      rcases Walk.start_hasEdge s.walk s.len_pos with ⟨z, hz⟩
      have hadj_z : G.adj s.startVert z = true := Walk.edges_adj _ hz
      have hyz : y = z := by
        have hy_m : y ∈ neighbors G s.startVert := (mem_neighbors_iff G _ _).mpr hadj
        have hz_m : z ∈ neighbors G s.startVert := (mem_neighbors_iff G _ _).mpr hadj_z
        have hlen : (neighbors G s.startVert).length = 1 := h1
        cases hn : neighbors G s.startVert with
        | nil => rw [hn] at hlen; simp at hlen
        | cons p rest =>
          cases rest with
          | cons _ _ => rw [hn] at hlen; simp at hlen
          | nil =>
            rw [hn] at hy_m hz_m
            simp only [List.mem_singleton] at hy_m hz_m
            rw [hy_m, hz_m]
      subst hyz
      exact Walk.hasEdge_mem_verts_right s.walk (Or.inl hz)
    · by_cases hxe : x = s.endVert
      · subst hxe
        rcases Walk.start_hasEdge s.walk.reverse (by rw [Walk.reverse_len]; exact s.len_pos) with ⟨z, hz⟩
        have hadj_z : G.adj s.endVert z = true := Walk.edges_adj _ hz
        have hyz : y = z := by
          have hy_m : y ∈ neighbors G s.endVert := (mem_neighbors_iff G _ _).mpr hadj
          have hz_m : z ∈ neighbors G s.endVert := (mem_neighbors_iff G _ _).mpr hadj_z
          have hlen : (neighbors G s.endVert).length = 1 := h2
          cases hn : neighbors G s.endVert with
          | nil => rw [hn] at hlen; simp at hlen
          | cons p rest =>
            cases rest with
            | cons _ _ => rw [hn] at hlen; simp at hlen
            | nil =>
              rw [hn] at hy_m hz_m
              simp only [List.mem_singleton] at hy_m hz_m
              rw [hy_m, hz_m]
        subst hyz
        have hmem := Walk.hasEdge_mem_verts_right s.walk.reverse (Or.inl hz)
        rw [Walk.reverse_verts] at hmem
        exact List.mem_reverse.mp hmem
      · have hdeg2 := s.internal_deg2 x hx hxs hxe
        rcases Walk.internal_two_edges s.walk s.nodup hx hxs hxe with ⟨p, q, hpq, hxp, hxq⟩
        have hadj_p : G.adj x p = true := by
          rcases hxp with h | h
          · exact Walk.edges_adj _ h
          · exact G.symm p x ▸ Walk.edges_adj _ h
        have hadj_q : G.adj x q = true := by
          rcases hxq with h | h
          · exact Walk.edges_adj _ h
          · exact G.symm q x ▸ Walk.edges_adj _ h
        have hypq : y = p ∨ y = q := by
          have hp_m : p ∈ neighbors G x := (mem_neighbors_iff G _ _).mpr hadj_p
          have hq_m : q ∈ neighbors G x := (mem_neighbors_iff G _ _).mpr hadj_q
          have hy_m : y ∈ neighbors G x := (mem_neighbors_iff G _ _).mpr hadj
          have hlen : (neighbors G x).length = 2 := hdeg2
          cases hn : neighbors G x with
          | nil => rw [hn] at hlen; simp at hlen
          | cons r rest =>
            cases rest with
            | nil => rw [hn] at hlen; simp at hlen
            | cons t rest' =>
              cases rest' with
              | cons _ _ => rw [hn] at hlen; simp at hlen
              | nil =>
                rw [hn] at hp_m hq_m hy_m
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_m hq_m hy_m
                rcases hp_m with rfl | rfl <;> rcases hq_m with rfl | rfl
                · exact absurd rfl hpq
                · exact hy_m
                · exact hy_m.symm
                · exact absurd rfl hpq
        rcases hypq with rfl | rfl
        · exact Walk.hasEdge_mem_verts_right s.walk hxp
        · exact Walk.hasEdge_mem_verts_right s.walk hxq
  rcases hConn s.startVert b with ⟨w⟩
  have hb_in : b ∈ s.verts := walk_closed_mem hclosed w s.walk.start_mem_verts
  by_cases hbs : b = s.startVert
  · subst hbs; omega
  · by_cases hbe : b = s.endVert
    · subst hbe; omega
    · have := s.internal_deg2 b hb_in hbs hbe; omega

theorem deg_pos_of_connected_branch {n : Nat} {G : SimpleGraph n} (hConn : IsConnected G)
    (b : Fin n) (hb : deg G b ≥ 3) (v : Fin n) : 0 < deg G v := by
  by_cases hvb : v = b
  · subst hvb; omega
  · rcases hConn v b with ⟨w⟩
    cases w with
    | nil _ => exact absurd rfl hvb
    | @cons _ nb _ hadj _ =>
      exact List.length_pos_of_mem ((mem_neighbors_iff G v nb).mpr hadj)

theorem deg_le_incident_segments {n : Nat} {G : SimpleGraph n} {segs : List (Seg G)}
    (hD : IsSegmentDecomp G segs) (v : Fin n) (hv : deg G v ≠ 2) :
    deg G v ≤ (segs.filter (fun s => decide (s.startVert = v ∨ s.endVert = v))).length := by
  have h_one_edge : ∀ (s : Seg G) (u₁ u₂ : Fin n),
      s.hasEdge v u₁ → s.hasEdge v u₂ → u₁ = u₂ := by
    intro s u₁ u₂ h1 h2
    have hv_in : v ∈ s.verts := Walk.hasEdge_mem_verts_left s.walk h1
    have hv_end : v = s.startVert ∨ v = s.endVert := by
      by_cases h1s : v = s.startVert
      · exact Or.inl h1s
      · by_cases h2e : v = s.endVert
        · exact Or.inr h2e
        · exact absurd (s.internal_deg2 v hv_in h1s h2e) hv
    have hstart_uniq : ∀ {a b : Fin n} (w : Walk G a b), w.verts.Nodup →
        ∀ x y, w.hasEdge a x → w.hasEdge a y → x = y := by
      intro a b w hnd x y hx hy
      cases w with
      | nil _ => rcases hx with h | h <;> simp [Walk.edges] at h
      | @cons _ q _ haq rest =>
        have ha_not : a ∉ rest.verts := (List.nodup_cons.mp hnd).1
        have hxq : x = q := by
          rcases hx with hx | hx
          · simp [Walk.edges] at hx
            rcases hx with ⟨_, rfl⟩ | hx'
            · rfl
            · exact absurd (Walk.hasEdge_mem_verts_left rest (Or.inl hx')) ha_not
          · simp [Walk.edges] at hx
            rcases hx with ⟨hqa, rfl⟩ | hx'
            · subst hqa; simp [G.loopless] at haq
            · exact absurd (Walk.hasEdge_mem_verts_left rest (Or.inr hx')) ha_not
        have hyq : y = q := by
          rcases hy with hy | hy
          · simp [Walk.edges] at hy
            rcases hy with ⟨_, rfl⟩ | hy'
            · rfl
            · exact absurd (Walk.hasEdge_mem_verts_left rest (Or.inl hy')) ha_not
          · simp [Walk.edges] at hy
            rcases hy with ⟨hqa, rfl⟩ | hy'
            · subst hqa; simp [G.loopless] at haq
            · exact absurd (Walk.hasEdge_mem_verts_left rest (Or.inr hy')) ha_not
        rw [hxq, hyq]
    rcases hv_end with h1s | h2e
    · rw [h1s] at h1 h2
      exact hstart_uniq s.walk s.nodup u₁ u₂ h1 h2
    · rw [h2e] at h1 h2
      exact hstart_uniq s.reverse.walk s.reverse.nodup u₁ u₂
        ((s.reverse_hasEdge_iff _ _).mpr h1) ((s.reverse_hasEdge_iff _ _).mpr h2)
  let idxList := (List.finRange segs.length).filter (fun i =>
    decide ((segs.get i).startVert = v ∨ (segs.get i).endVert = v))
  have hlen_idx : idxList.length =
      (segs.filter (fun s => decide (s.startVert = v ∨ s.endVert = v))).length := by
    have hf : (segs.filter (fun s => decide (s.startVert = v ∨ s.endVert = v))) =
        idxList.map segs.get := by
      have h1 : ((List.finRange segs.length).map segs.get).filter
          (fun s => decide (s.startVert = v ∨ s.endVert = v)) = idxList.map segs.get := by
        rw [List.filter_map]; rfl
      rw [map_get_finRange' segs] at h1
      exact h1
    rw [hf, List.length_map]
  rw [← hlen_idx]
  have hinj : ∀ (l : List (Fin n)), l.Nodup → (∀ u ∈ l, G.adj v u = true) →
      ∃ js : List (Fin segs.length),
        js.Nodup ∧ js.length = l.length ∧
        (∀ j ∈ js, j ∈ idxList ∧ ∃ u ∈ l, (segs.get j).hasEdge v u) := by
    intro l hnd hadj_all
    induction l with
    | nil => exact ⟨[], List.nodup_nil, rfl, fun _ h => by simp at h⟩
    | cons u us ih =>
      rcases List.nodup_cons.mp hnd with ⟨hu_not, hnd'⟩
      rcases ih hnd' (fun x hx => hadj_all x (List.mem_cons_of_mem u hx)) with
        ⟨js, hjs_nd, hjs_len, hjs_prop⟩
      have hadj_u : G.adj v u = true := hadj_all u List.mem_cons_self
      rcases hD.unique_idx hadj_u with ⟨i, hi_edge, _⟩
      have hi_mem : i ∈ idxList := by
        simp only [idxList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        have hv_in : v ∈ (segs.get i).verts := Walk.hasEdge_mem_verts_left (segs.get i).walk hi_edge
        by_cases h1s : (segs.get i).startVert = v
        · exact Or.inl h1s
        · by_cases h2e : (segs.get i).endVert = v
          · exact Or.inr h2e
          · exact absurd ((segs.get i).internal_deg2 v hv_in (Ne.symm h1s) (Ne.symm h2e)) hv
      have hi_not_js : i ∉ js := by
        intro hmem
        rcases (hjs_prop i hmem).2 with ⟨x, hx_us, hx_edge⟩
        have hux : u = x := h_one_edge (segs.get i) u x hi_edge hx_edge
        exact hu_not (hux ▸ hx_us)
      refine ⟨i :: js, List.nodup_cons.mpr ⟨hi_not_js, hjs_nd⟩, by simp [hjs_len], ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact ⟨hi_mem, u, List.mem_cons_self, hi_edge⟩
      · rcases hjs_prop j hj' with ⟨hj_idx, x, hx_us, hx_edge⟩
        exact ⟨hj_idx, x, List.mem_cons_of_mem u hx_us, hx_edge⟩
  rcases hinj (neighbors G v) (neighbors_nodup G v) (fun u hu => (mem_neighbors_iff G v u).mp hu) with
    ⟨js, hjs_nd, hjs_len, hjs_prop⟩
  unfold deg
  rw [← hjs_len]
  exact List.Nodup.length_le_of_subset hjs_nd (fun j hj => (hjs_prop j hj).1)

/-! ### Universal Theorem 1: Starlike Trees (`numBranchVertices G = 1`) -/

theorem starlike_maxTransmission_ge {n : Nat} {G : SimpleGraph n} {D : List Nat}
    (hT : IsTree G) (hSeq : HasSegmentSequence G D) (hB1 : numBranchVertices G = 1) :
    n = 1 + D.sum ∧
    ∀ ℓ ∈ D, segConst D + ℓ * (D.sum - ℓ) ≤ maxTransmission G := by
  rcases hSeq with ⟨_, segs, hDecomp, hPermD⟩
  have hb_list : ∃ b : Fin n, branchVertices G = [b] := by
    unfold numBranchVertices at hB1
    cases h : branchVertices G with
    | nil => rw [h] at hB1; simp at hB1
    | cons b rest =>
      cases rest with
      | nil => exact ⟨b, rfl⟩
      | cons _ _ => rw [h] at hB1; simp at hB1
  rcases hb_list with ⟨b, hb_eq⟩
  have hb_deg : deg G b ≥ 3 := by
    have hmem : b ∈ branchVertices G := by rw [hb_eq]; simp
    simp only [branchVertices, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
    exact hmem
  have hother_deg : ∀ v : Fin n, v ≠ b → deg G v < 3 := by
    intro v hvb
    by_cases hlt : deg G v < 3
    · exact hlt
    · exfalso
      have hv_ge : deg G v ≥ 3 := by omega
      have hmem : v ∈ branchVertices G := by
        simp only [branchVertices, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact hv_ge
      rw [hb_eq] at hmem
      simp at hmem
      exact hvb hmem
  let orient : Seg G → Seg G := fun s => if s.startVert = b then s else s.reverse
  let osegs := segs.map orient
  have hDecompO : IsSegmentDecomp G osegs := by
    apply hDecomp.map_reorient orient
    intro s u v
    simp only [orient]
    split
    · rfl
    · exact s.reverse_hasEdgeB u v
  have hPermO : List.Perm (osegs.map Seg.len) D := by
    have hlen_eq : osegs.map Seg.len = segs.map Seg.len := by
      simp only [osegs, List.map_map]
      congr 1; funext s
      simp only [Function.comp_def, orient]
      split
      · rfl
      · exact s.reverse_len
    rw [hlen_eq]; exact hPermD
  have hoseg_prop : ∀ s ∈ osegs, s.startVert = b ∧ deg G s.endVert = 1 := by
    intro s hs
    rw [List.mem_map] at hs
    rcases hs with ⟨s0, _, rfl⟩
    have h0_pos1 := deg_pos_of_connected_branch hT.1 b hb_deg s0.startVert
    have h0_pos2 := deg_pos_of_connected_branch hT.1 b hb_deg s0.endVert
    have hs0_s : s0.startVert = b ∨ deg G s0.startVert = 1 := by
      by_cases h : s0.startVert = b
      · exact Or.inl h
      · have := hother_deg s0.startVert h; have := s0.start_term; right; omega
    have hs0_e : s0.endVert = b ∨ deg G s0.endVert = 1 := by
      by_cases h : s0.endVert = b
      · exact Or.inl h
      · have := hother_deg s0.endVert h; have := s0.end_term; right; omega
    simp only [orient]
    split
    · next hsb =>
      rcases hs0_e with heb | he1
      · exact absurd (hsb.trans heb.symm) s0.start_ne_end
      · exact ⟨hsb, he1⟩
    · next hnsb =>
      rcases hs0_s with hsb | hs1
      · exact absurd hsb hnsb
      · rcases hs0_e with heb | he1
        · exact ⟨heb, hs1⟩
        · exact absurd (seg_not_both_leaves hT.1 b hb_deg s0 hs1 he1) False.elim
  let allVerts : List (Fin n) := b :: osegs.flatMap Seg.nonStartVerts
  have hall_nd : allVerts.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨s, hs, hbs⟩
      have hsb := (hoseg_prop s hs).1
      exact s.start_not_mem_nonStartVerts (hsb ▸ hbs)
    · apply nodup_flatMap_of_disjoint osegs Seg.nonStartVerts
      · intro s _; exact s.nonStartVerts_nodup
      · intro i j hij x hxi hxj
        have hsi : (osegs.get i).startVert = b := (hoseg_prop _ (List.get_mem _ _)).1
        have hxb : x ≠ b := hsi ▸ (osegs.get i).mem_nonStartVerts_ne_start hxi
        have heq := seg_nonbranch_unique hDecompO
          ((osegs.get i).mem_nonStartVerts_mem_verts hxi)
          ((osegs.get j).mem_nonStartVerts_mem_verts hxj)
          (hother_deg x hxb)
        exact hij heq
  have hall_mem : ∀ x : Fin n, x ∈ allVerts := by
    intro x
    by_cases hxb : x = b
    · subst hxb; exact List.mem_cons_self
    · have hpos := deg_pos_of_connected_branch hT.1 b hb_deg x
      cases hnbs : neighbors G x with
      | nil => rw [deg, hnbs] at hpos; simp at hpos
      | cons nb _ =>
        have hadj : G.adj x nb = true := (mem_neighbors_iff G x nb).mp (by rw [hnbs]; simp)
        rcases hDecompO.unique_idx hadj with ⟨i, hi_edge, _⟩
        have hx_in : x ∈ (osegs.get i).verts := Walk.hasEdge_mem_verts_left (osegs.get i).walk hi_edge
        rw [(osegs.get i).verts_eq_cons_nonStartVerts, (hoseg_prop _ (List.get_mem _ _)).1] at hx_in
        have hx_ns : x ∈ (osegs.get i).nonStartVerts := (List.mem_cons.mp hx_in).resolve_left hxb
        exact List.mem_cons_of_mem b (List.mem_flatMap.mpr ⟨osegs.get i, List.get_mem _ _, hx_ns⟩)
  have hn_eq : n = 1 + D.sum := by
    have hlen := length_eq_of_perm_finRange allVerts hall_nd hall_mem
    simp only [allVerts, List.length_cons, length_flatMap] at hlen
    have hmap : osegs.map (fun s => s.nonStartVerts.length) = osegs.map Seg.len := by
      congr 1; funext s; exact s.nonStartVerts_length
    rw [hmap, perm_sum_eq hPermO] at hlen
    omega
  refine ⟨hn_eq, ?_⟩
  intro ℓ hℓ
  have hℓ_mem : ℓ ∈ osegs.map Seg.len := hPermO.mem_iff.mpr hℓ
  rw [List.mem_map] at hℓ_mem
  rcases hℓ_mem with ⟨s0, hs0_mem, hs0_len⟩
  rcases List.get_of_mem hs0_mem with ⟨i0, rfl⟩
  let s0 := osegs.get i0
  let pref := osegs.take i0.val
  let suff := osegs.drop (i0.val + 1)
  have hosegs_eq : osegs = pref ++ s0 :: suff := by
    have h1 := List.take_append_drop i0.val osegs
    have h2 : osegs.drop i0.val = s0 :: suff := by
      rw [List.drop_eq_getElem_cons i0.isLt]
      rfl
    rw [h2] at h1
    exact h1.symm
  let rest := pref ++ suff
  have hperm_rest : List.Perm osegs (s0 :: rest) := by
    rw [hosegs_eq]
    exact List.perm_middle
  have hDecompR : IsSegmentDecomp G (s0 :: rest) := hDecompO.perm hperm_rest
  have hs0_start : s0.startVert = b := (hoseg_prop s0 (List.get_mem _ _)).1
  let allVerts' : List (Fin n) := s0.verts ++ rest.flatMap Seg.nonStartVerts
  have hperm_all : List.Perm allVerts allVerts' := by
    have h1 : List.Perm (osegs.flatMap Seg.nonStartVerts)
        (s0.nonStartVerts ++ rest.flatMap Seg.nonStartVerts) := by
      simpa [List.flatMap_cons] using perm_flatMap hperm_rest Seg.nonStartVerts
    have h2 := h1.cons b
    have h3 : b :: (s0.nonStartVerts ++ rest.flatMap Seg.nonStartVerts) = allVerts' := by
      simp only [allVerts', s0.verts_eq_cons_nonStartVerts, hs0_start, List.cons_append]
    rw [← h3]; exact h2
  have hall'_nd : allVerts'.Nodup := (hperm_all.nodup_iff).mp hall_nd
  have hall'_mem : ∀ x, x ∈ allVerts' := fun x => hperm_all.mem_iff.mp (hall_mem x)
  let u0 := s0.endVert
  have htr : transmission G u0 = (allVerts'.map (graphDist G u0)).sum :=
    sum_map_eq_of_perm_finRange allVerts' (graphDist G u0) hall'_nd hall'_mem
  simp only [allVerts', List.map_append, List.sum_append, sum_map_flatMap] at htr
  have hsum_s0 : (s0.verts.map (graphDist G u0)).sum = tri s0.len :=
    Walk.sum_verts_from_end s0.walk hT s0.nodup
  have hsum_each : ∀ s ∈ rest, (s.nonStartVerts.map (graphDist G u0)).sum = s.len * s0.len + tri s.len := by
    intro s hs_rest
    rcases List.get_of_mem hs_rest with ⟨j, rfl⟩
    have hs_mem_o : rest.get j ∈ osegs := hperm_rest.mem_iff.mpr (List.mem_cons_of_mem _ (List.get_mem _ _))
    have hs_start : (rest.get j).startVert = b := (hoseg_prop _ hs_mem_o).1
    let p0 : Walk G u0 (rest.get j).startVert :=
      s0.walk.reverse.castEnd (hs0_start.trans hs_start.symm)
    have hp0_verts : p0.verts = s0.walk.reverse.verts := Walk.castEnd_verts _ _
    have hp0_len : p0.len = s0.len := (Walk.castEnd_len _ _).trans s0.reverse_len
    have hp0_nd : p0.verts.Nodup := by
      rw [hp0_verts]; exact Walk.reverse_nodup s0.walk s0.nodup
    have hdisj : ∀ z, z ∈ p0.verts → z ∈ (rest.get j).walk.verts → z = (rest.get j).startVert := by
      intro z hz1 hz2
      rw [hp0_verts, Walk.reverse_verts, List.mem_reverse] at hz1
      by_cases hzeq : z = (rest.get j).startVert
      · exact hzeq
      · exfalso
        have hzb : z ≠ b := hs_start ▸ hzeq
        have hz1' : z ∈ ((s0 :: rest).get ⟨0, Nat.zero_lt_succ _⟩).verts := hz1
        have hz2' : z ∈ ((s0 :: rest).get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).verts := hz2
        have heq := seg_nonbranch_unique hDecompR hz1' hz2' (hother_deg z hzb)
        exact Nat.noConfusion (congrArg Fin.val heq)
    exact Walk.sum_tail_linear (rest.get j).walk hT (rest.get j).nodup u0 s0.len p0 hp0_nd hp0_len hdisj
  have hmap_rest : rest.map (fun s => (s.nonStartVerts.map (graphDist G u0)).sum) =
      rest.map (fun s => s.len * s0.len + tri s.len) := by
    apply List.map_congr_left
    exact hsum_each
  rw [hsum_s0, hmap_rest, sum_map_add, sum_map_mul_right] at htr
  have hperm_len : List.Perm (s0.len :: rest.map Seg.len) D :=
    (hperm_rest.symm.map Seg.len).trans hPermO
  have hD_sum : D.sum = s0.len + (rest.map Seg.len).sum := by
    have := perm_sum_eq hperm_len
    simpa using this.symm
  have hD_const : segConst D = tri s0.len + (rest.map (fun s => tri s.len)).sum := by
    have h1 := segConst_perm hperm_len
    simp only [segConst, List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at h1
    exact h1.symm
  have htr_eq : transmission G u0 = segConst D + ℓ * (D.sum - ℓ) := by
    have hlen0 : s0.len = ℓ := hs0_len
    rw [htr, hD_const, hD_sum, hlen0]
    have hsub : ℓ + (rest.map Seg.len).sum - ℓ = (rest.map Seg.len).sum := by omega
    rw [hsub, Nat.mul_comm (rest.map Seg.len).sum ℓ]
    omega
  rw [← htr_eq]
  exact transmission_le_maxTransmission G u0

/-! ### Universal Theorem 2: Double-Branch Trees (`numBranchVertices G = 2`) -/

private theorem two_branch_one_side_ge {n : Nat} {G : SimpleGraph n} {D : List Nat}
    (hT : IsTree G) (b₁ b₂ : Fin n)
    (sbr : Seg G) (hsbr_s : sbr.startVert = b₁) (hsbr_e : sbr.endVert = b₂)
    (segsA segsB : List (Seg G))
    (hA_s : ∀ s ∈ segsA, s.startVert = b₁ ∧ s.endVert ≠ b₂)
    (hB_s : ∀ s ∈ segsB, s.startVert = b₂ ∧ s.endVert ≠ b₁)
    (hPermD : List.Perm ((sbr :: (segsA ++ segsB)).map Seg.len) D)
    (hAllMem : ∀ x : Fin n, x ∈ b₁ :: (sbr.nonStartVerts ++ segsA.flatMap Seg.nonStartVerts ++ segsB.flatMap Seg.nonStartVerts))
    (hAllNd : (b₁ :: (sbr.nonStartVerts ++ segsA.flatMap Seg.nonStartVerts ++ segsB.flatMap Seg.nonStartVerts)).Nodup) :
    ∀ pA ∈ segsA.map Seg.len,
      segConst D + sbr.len * (segsB.map Seg.len).sum + pA * (D.sum - pA) ≤ maxTransmission G := by
  intro pA hpA
  rw [List.mem_map] at hpA
  rcases hpA with ⟨s0, hs0_mem, hs0_len⟩
  rcases List.get_of_mem hs0_mem with ⟨i0, rfl⟩
  let s0 := segsA.get i0
  let pref := segsA.take i0.val
  let suff := segsA.drop (i0.val + 1)
  have hsegsA_eq : segsA = pref ++ s0 :: suff := by
    have h1 := List.take_append_drop i0.val segsA
    have h2 : segsA.drop i0.val = s0 :: suff := by
      rw [List.drop_eq_getElem_cons i0.isLt]; rfl
    rw [h2] at h1; exact h1.symm
  let restA := pref ++ suff
  have hpermA : List.Perm segsA (s0 :: restA) := by
    rw [hsegsA_eq]; exact List.perm_middle
  have hperm_all_segs : List.Perm (sbr :: (segsA ++ segsB)) (s0 :: sbr :: (restA ++ segsB)) := by
    have h1 : List.Perm (segsA ++ segsB) (s0 :: (restA ++ segsB)) := by
      simpa [List.cons_append] using hpermA.append_right segsB
    exact (h1.cons sbr).trans (List.Perm.swap s0 sbr (restA ++ segsB))
  have hs0_start : s0.startVert = b₁ := (hA_s s0 (List.get_mem _ _)).1
  let allVerts := b₁ :: (sbr.nonStartVerts ++ segsA.flatMap Seg.nonStartVerts ++ segsB.flatMap Seg.nonStartVerts)
  let allVerts' := s0.verts ++ sbr.nonStartVerts ++ restA.flatMap Seg.nonStartVerts ++ segsB.flatMap Seg.nonStartVerts
  have hperm_v : List.Perm allVerts allVerts' := by
    have h1 : List.Perm (segsA.flatMap Seg.nonStartVerts) (s0.nonStartVerts ++ restA.flatMap Seg.nonStartVerts) := by
      simpa [List.flatMap_cons] using perm_flatMap hpermA Seg.nonStartVerts
    have h2 : List.Perm (sbr.nonStartVerts ++ segsA.flatMap Seg.nonStartVerts)
        (s0.nonStartVerts ++ sbr.nonStartVerts ++ restA.flatMap Seg.nonStartVerts) := by
      have ha : List.Perm (sbr.nonStartVerts ++ segsA.flatMap Seg.nonStartVerts)
          (sbr.nonStartVerts ++ (s0.nonStartVerts ++ restA.flatMap Seg.nonStartVerts)) :=
        h1.append_left sbr.nonStartVerts
      rw [← List.append_assoc] at ha
      exact ha.trans (List.perm_append_comm.append_right _)
    have h3 : List.Perm (sbr.nonStartVerts ++ segsA.flatMap Seg.nonStartVerts ++ segsB.flatMap Seg.nonStartVerts)
        (s0.nonStartVerts ++ sbr.nonStartVerts ++ restA.flatMap Seg.nonStartVerts ++ segsB.flatMap Seg.nonStartVerts) :=
      h2.append_right _
    have h4 := h3.cons b₁
    have h5 : b₁ :: (s0.nonStartVerts ++ sbr.nonStartVerts ++ restA.flatMap Seg.nonStartVerts ++ segsB.flatMap Seg.nonStartVerts) = allVerts' := by
      simp only [allVerts', s0.verts_eq_cons_nonStartVerts, hs0_start, List.cons_append]
    rw [← h5]; exact h4
  have hall'_nd : allVerts'.Nodup := (hperm_v.nodup_iff).mp hAllNd
  have hall'_mem : ∀ x, x ∈ allVerts' := fun x => hperm_v.mem_iff.mp (hAllMem x)
  let u0 := s0.endVert
  have htr : transmission G u0 = (allVerts'.map (graphDist G u0)).sum :=
    sum_map_eq_of_perm_finRange allVerts' (graphDist G u0) hall'_nd hall'_mem
  simp only [allVerts', List.map_append, List.sum_append, sum_map_flatMap] at htr
  have hsum_s0 : (s0.verts.map (graphDist G u0)).sum = tri s0.len :=
    Walk.sum_verts_from_end s0.walk hT s0.nodup
  have hs0_disj_sbr : ∀ z, z ∈ s0.verts → z ∈ sbr.verts → z = b₁ := by
    intro z hz1 hz2
    by_cases hzb1 : z = b₁
    · exact hzb1
    · exfalso
      rw [s0.verts_eq_cons_nonStartVerts, hs0_start] at hz1
      rw [sbr.verts_eq_cons_nonStartVerts, hsbr_s] at hz2
      have h1 : z ∈ s0.nonStartVerts := (List.mem_cons.mp hz1).resolve_left hzb1
      have h2 : z ∈ sbr.nonStartVerts := (List.mem_cons.mp hz2).resolve_left hzb1
      have hnd12 : (s0.verts ++ sbr.nonStartVerts).Nodup := by
        have hsub := ((List.nodup_append.mp hall'_nd).1)
        exact (List.nodup_append.mp hsub).1
      have h1' : z ∈ s0.verts := s0.mem_nonStartVerts_mem_verts h1
      exact (List.nodup_append.mp hnd12).2.2 z h1' z h2 rfl
  let p_to_b1 : Walk G u0 sbr.startVert := s0.walk.reverse.castEnd (hs0_start.trans hsbr_s.symm)
  have hp1_verts : p_to_b1.verts = s0.walk.reverse.verts := Walk.castEnd_verts _ _
  have hp1_len : p_to_b1.len = s0.len := (Walk.castEnd_len _ _).trans s0.reverse_len
  have hp1_nd : p_to_b1.verts.Nodup := by
    rw [hp1_verts]; exact Walk.reverse_nodup s0.walk s0.nodup
  have hsum_sbr : (sbr.nonStartVerts.map (graphDist G u0)).sum = sbr.len * s0.len + tri sbr.len := by
    apply Walk.sum_tail_linear sbr.walk hT sbr.nodup u0 s0.len p_to_b1 hp1_nd hp1_len
    intro z hz1 hz2
    rw [hp1_verts, Walk.reverse_verts, List.mem_reverse] at hz1
    rw [hsbr_s]
    exact hs0_disj_sbr z hz1 hz2
  have hsum_restA : ∀ s ∈ restA, (s.nonStartVerts.map (graphDist G u0)).sum = s.len * s0.len + tri s.len := by
    intro s hs_in
    have hs_start : s.startVert = b₁ := (hA_s s (hpermA.mem_iff.mpr (List.mem_cons_of_mem _ hs_in))).1
    let p_a : Walk G u0 s.startVert := s0.walk.reverse.castEnd (hs0_start.trans hs_start.symm)
    have hpa_verts : p_a.verts = s0.walk.reverse.verts := Walk.castEnd_verts _ _
    have hpa_len : p_a.len = s0.len := (Walk.castEnd_len _ _).trans s0.reverse_len
    have hpa_nd : p_a.verts.Nodup := by
      rw [hpa_verts]; exact Walk.reverse_nodup s0.walk s0.nodup
    apply Walk.sum_tail_linear s.walk hT s.nodup u0 s0.len p_a hpa_nd hpa_len
    intro z hz1 hz2
    rw [hpa_verts, Walk.reverse_verts, List.mem_reverse] at hz1
    by_cases hzeq : z = s.startVert
    · exact hzeq
    · exfalso
      have hzb1 : z ≠ b₁ := hs_start ▸ hzeq
      have hz2' : z ∈ s.verts := hz2
      rw [s.verts_eq_cons_nonStartVerts, hs_start] at hz2'
      have hz_ns : z ∈ s.nonStartVerts := (List.mem_cons.mp hz2').resolve_left hzb1
      have hnd_top : ((s0.verts ++ sbr.nonStartVerts) ++ restA.flatMap Seg.nonStartVerts).Nodup :=
        (List.nodup_append.mp hall'_nd).1
      have hz_left : z ∈ s0.verts ++ sbr.nonStartVerts := List.mem_append_left _ hz1
      have hz_right : z ∈ restA.flatMap Seg.nonStartVerts := List.mem_flatMap.mpr ⟨s, hs_in, hz_ns⟩
      exact (List.nodup_append.mp hnd_top).2.2 z hz_left z hz_right rfl
  let p_to_b2 : Walk G u0 sbr.endVert := p_to_b1.append sbr.walk
  have hp2_len : p_to_b2.len = s0.len + sbr.len := by
    rw [Walk.append_len, hp1_len]; rfl
  have hp2_nd : p_to_b2.verts.Nodup := by
    apply Walk.append_nodup p_to_b1 sbr.walk hp1_nd sbr.nodup
    intro z hz1 hz2
    rw [hp1_verts, Walk.reverse_verts, List.mem_reverse] at hz1
    rw [hsbr_s]
    exact hs0_disj_sbr z hz1 hz2
  have hp2_verts_sub : ∀ z ∈ p_to_b2.verts, z ∈ s0.verts ++ sbr.nonStartVerts := by
    intro z hz
    rw [Walk.append_verts_eq, List.mem_append] at hz
    rcases hz with hz1 | hz2
    · have hz1' : z ∈ p_to_b1.verts := (List.dropLast_sublist _).subset hz1
      rw [hp1_verts, Walk.reverse_verts, List.mem_reverse] at hz1'
      exact List.mem_append_left _ hz1'
    · have hz2' : z ∈ sbr.verts := hz2
      rw [sbr.verts_eq_cons_nonStartVerts, hsbr_s] at hz2'
      rcases List.mem_cons.mp hz2' with rfl | hz_ns
      · exact List.mem_append_left _ (hs0_start ▸ s0.walk.start_mem_verts)
      · exact List.mem_append_right _ hz_ns
  have hsum_segsB : ∀ s ∈ segsB,
      (s.nonStartVerts.map (graphDist G u0)).sum = s.len * (s0.len + sbr.len) + tri s.len := by
    intro s hs_in
    have hs_start : s.startVert = b₂ := (hB_s s hs_in).1
    let p_b : Walk G u0 s.startVert := p_to_b2.castEnd (hsbr_e.trans hs_start.symm)
    have hpb_verts : p_b.verts = p_to_b2.verts := Walk.castEnd_verts _ _
    have hpb_len : p_b.len = s0.len + sbr.len := (Walk.castEnd_len _ _).trans hp2_len
    have hpb_nd : p_b.verts.Nodup := by rw [hpb_verts]; exact hp2_nd
    apply Walk.sum_tail_linear s.walk hT s.nodup u0 (s0.len + sbr.len) p_b hpb_nd hpb_len
    intro z hz1 hz2
    rw [hpb_verts] at hz1
    by_cases hzeq : z = s.startVert
    · exact hzeq
    · exfalso
      have hzb2 : z ≠ b₂ := hs_start ▸ hzeq
      have hz2' : z ∈ s.verts := hz2
      rw [s.verts_eq_cons_nonStartVerts, hs_start] at hz2'
      have hz_ns : z ∈ s.nonStartVerts := (List.mem_cons.mp hz2').resolve_left hzb2
      have hz_left : z ∈ s0.verts ++ sbr.nonStartVerts ++ restA.flatMap Seg.nonStartVerts :=
        List.mem_append_left _ (hp2_verts_sub z hz1)
      have hz_right : z ∈ segsB.flatMap Seg.nonStartVerts := List.mem_flatMap.mpr ⟨s, hs_in, hz_ns⟩
      exact (List.nodup_append.mp hall'_nd).2.2 z hz_left z hz_right rfl
  have hmap_restA : restA.map (fun s => (s.nonStartVerts.map (graphDist G u0)).sum) =
      restA.map (fun s => s.len * s0.len + tri s.len) :=
    List.map_congr_left hsum_restA
  have hmap_segsB : segsB.map (fun s => (s.nonStartVerts.map (graphDist G u0)).sum) =
      segsB.map (fun s => s.len * (s0.len + sbr.len) + tri s.len) :=
    List.map_congr_left hsum_segsB
  rw [hsum_s0, hsum_sbr, hmap_restA, hmap_segsB, sum_map_add, sum_map_add,
      sum_map_mul_right, sum_map_mul_right] at htr
  have hperm_len : List.Perm (s0.len :: sbr.len :: (restA.map Seg.len ++ segsB.map Seg.len)) D := by
    have h1 := (hperm_all_segs.symm.map Seg.len).trans hPermD
    simpa [List.map_append] using h1
  have hD_sum : D.sum = s0.len + sbr.len + (restA.map Seg.len).sum + (segsB.map Seg.len).sum := by
    have := perm_sum_eq hperm_len
    simp only [List.sum_cons, List.sum_append] at this
    omega
  have hD_const : segConst D = tri s0.len + tri sbr.len +
      (restA.map (fun s => tri s.len)).sum + (segsB.map (fun s => tri s.len)).sum := by
    have h1 := segConst_perm hperm_len
    simp only [segConst, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
               List.map_map, Function.comp_def] at h1
    change (D.map tri).sum = _
    omega
  have htr_eq : transmission G u0 =
      segConst D + sbr.len * (segsB.map Seg.len).sum + pA * (D.sum - pA) := by
    have hlen0 : s0.len = pA := hs0_len
    rw [htr, hD_const, hD_sum, hlen0]
    have h1 : (segsB.map Seg.len).sum * (pA + sbr.len) =
              (segsB.map Seg.len).sum * pA + (segsB.map Seg.len).sum * sbr.len :=
      Nat.mul_add _ _ _
    have h2 : pA * (sbr.len + (restA.map Seg.len).sum + (segsB.map Seg.len).sum) =
              pA * sbr.len + pA * (restA.map Seg.len).sum + pA * (segsB.map Seg.len).sum := by
      rw [Nat.mul_add, Nat.mul_add]
    have hsub : pA + sbr.len + (restA.map Seg.len).sum + (segsB.map Seg.len).sum - pA =
                sbr.len + (restA.map Seg.len).sum + (segsB.map Seg.len).sum := by omega
    rw [hsub, h1, h2]
    have c1 : sbr.len * pA = pA * sbr.len := Nat.mul_comm _ _
    have c2 : (restA.map Seg.len).sum * pA = pA * (restA.map Seg.len).sum := Nat.mul_comm _ _
    have c3 : (segsB.map Seg.len).sum * pA = pA * (segsB.map Seg.len).sum := Nat.mul_comm _ _
    have c4 : (segsB.map Seg.len).sum * sbr.len = sbr.len * (segsB.map Seg.len).sum := Nat.mul_comm _ _
    omega
  rw [← htr_eq]
  exact transmission_le_maxTransmission G u0

theorem two_branch_maxTransmission_ge {n : Nat} {G : SimpleGraph n} {D : List Nat}
    (hT : IsTree G) (hSeq : HasSegmentSequence G D) (hB2 : numBranchVertices G = 2) :
    n = 1 + D.sum ∧
    ∃ (L : Nat) (A B : List Nat),
      List.Perm D (L :: (A ++ B)) ∧
      A.length ≥ 2 ∧ B.length ≥ 2 ∧
      (∀ pA ∈ A, segConst D + L * B.sum + pA * (D.sum - pA) ≤ maxTransmission G) ∧
      (∀ pB ∈ B, segConst D + L * A.sum + pB * (D.sum - pB) ≤ maxTransmission G) := by
  rcases hSeq with ⟨_, segs, hDecomp, hPermD⟩
  have hb_list : ∃ b₁ b₂ : Fin n, b₁ ≠ b₂ ∧ branchVertices G = [b₁, b₂] := by
    unfold numBranchVertices at hB2
    have hnd : (branchVertices G).Nodup := (List.nodup_finRange n).filter _
    cases h : branchVertices G with
    | nil => rw [h] at hB2; simp at hB2
    | cons b₁ rest =>
      cases rest with
      | nil => rw [h] at hB2; simp at hB2
      | cons b₂ rest' =>
        cases rest' with
        | cons _ _ => rw [h] at hB2; simp at hB2
        | nil =>
          rw [h] at hnd
          have hne : b₁ ≠ b₂ := by
            intro heq; subst heq; exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
          exact ⟨b₁, b₂, hne, rfl⟩
  rcases hb_list with ⟨b₁, b₂, hb_ne, hb_eq⟩
  have hb1_deg : deg G b₁ ≥ 3 := by
    have hmem : b₁ ∈ branchVertices G := by rw [hb_eq]; simp
    simp only [branchVertices, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
    exact hmem
  have hb2_deg : deg G b₂ ≥ 3 := by
    have hmem : b₂ ∈ branchVertices G := by rw [hb_eq]; simp
    simp only [branchVertices, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
    exact hmem
  have hother_deg : ∀ v : Fin n, v ≠ b₁ → v ≠ b₂ → deg G v < 3 := by
    intro v hv1 hv2
    by_cases hlt : deg G v < 3
    · exact hlt
    · exfalso
      have hv_ge : deg G v ≥ 3 := by omega
      have hmem : v ∈ branchVertices G := by
        simp only [branchVertices, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact hv_ge
      rw [hb_eq] at hmem
      simp at hmem
      rcases hmem with rfl | rfl
      · exact hv1 rfl
      · exact hv2 rfl
  let isBridge : Seg G → Bool := fun s =>
    decide ((s.startVert = b₁ ∧ s.endVert = b₂) ∨ (s.startVert = b₂ ∧ s.endVert = b₁))
  let isPendA : Seg G → Bool := fun s =>
    decide ((s.startVert = b₁ ∧ s.endVert ≠ b₂) ∨ (s.endVert = b₁ ∧ s.startVert ≠ b₂))
  let orientB : Seg G → Seg G := fun s => if s.startVert = b₁ then s else s.reverse
  let orient2 : Seg G → Seg G := fun s => if s.startVert = b₂ then s else s.reverse
  let bridgesRaw := segs.filter isBridge
  let nonBridges := segs.filter (fun s => !isBridge s)
  let segsARaw := nonBridges.filter isPendA
  let segsBRaw := nonBridges.filter (fun s => !isPendA s)
  let bridges := bridgesRaw.map orientB
  let segsA := segsARaw.map orientB
  let segsB := segsBRaw.map orient2
  have hperm_raw : List.Perm segs (bridgesRaw ++ (segsARaw ++ segsBRaw)) :=
    (perm_partition_two segs isBridge).trans
      ((perm_partition_two nonBridges isPendA).append_left bridgesRaw)
  have hDecomp_raw : IsSegmentDecomp G (bridgesRaw ++ (segsARaw ++ segsBRaw)) :=
    hDecomp.perm hperm_raw
  have hDecomp_ori : IsSegmentDecomp G (bridges ++ (segsA ++ segsB)) := by
    intro u v hadj
    have h0 := hDecomp_raw u v hadj
    simp only [List.countP_append] at h0 ⊢
    have h1 : bridges.countP (fun s => s.hasEdgeB u v) = bridgesRaw.countP (fun s => s.hasEdgeB u v) := by
      simp only [bridges, List.countP_map, Function.comp_def]
      congr 1; funext s; simp only [orientB]; split; rfl; exact s.reverse_hasEdgeB u v
    have h2 : segsA.countP (fun s => s.hasEdgeB u v) = segsARaw.countP (fun s => s.hasEdgeB u v) := by
      simp only [segsA, List.countP_map, Function.comp_def]
      congr 1; funext s; simp only [orientB]; split; rfl; exact s.reverse_hasEdgeB u v
    have h3 : segsB.countP (fun s => s.hasEdgeB u v) = segsBRaw.countP (fun s => s.hasEdgeB u v) := by
      simp only [segsB, List.countP_map, Function.comp_def]
      congr 1; funext s; simp only [orient2]; split; rfl; exact s.reverse_hasEdgeB u v
    rw [h1, h2, h3]; exact h0
  have hlen_ori : (bridges ++ (segsA ++ segsB)).map Seg.len =
                  (bridgesRaw ++ (segsARaw ++ segsBRaw)).map Seg.len := by
    simp only [List.map_append, bridges, segsA, segsB, List.map_map]
    congr 1
    · congr 1; funext s; simp only [Function.comp_def, orientB]; split; rfl; exact s.reverse_len
    · congr 1
      · congr 1; funext s; simp only [Function.comp_def, orientB]; split; rfl; exact s.reverse_len
      · congr 1; funext s; simp only [Function.comp_def, orient2]; split; rfl; exact s.reverse_len
  have hPerm_ori : List.Perm ((bridges ++ (segsA ++ segsB)).map Seg.len) D := by
    rw [hlen_ori]; exact (hperm_raw.symm.map Seg.len).trans hPermD
  have hbr_prop : ∀ s ∈ bridges, s.startVert = b₁ ∧ s.endVert = b₂ := by
    intro s hs
    rw [List.mem_map] at hs
    rcases hs with ⟨s0, hs0, rfl⟩
    have hfb := (List.mem_filter.mp hs0).2
    simp only [isBridge, decide_eq_true_eq] at hfb
    simp only [orientB]
    rcases hfb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · simp [h1, hb_ne.symm, Seg.reverse, h2]
  have hA_prop : ∀ s ∈ segsA, s.startVert = b₁ ∧ s.endVert ≠ b₂ := by
    intro s hs
    rw [List.mem_map] at hs
    rcases hs with ⟨s0, hs0, rfl⟩
    have hfa := (List.mem_filter.mp hs0).2
    simp only [isPendA, decide_eq_true_eq] at hfa
    simp only [orientB]
    rcases hfa with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · have hne : s0.startVert ≠ b₁ := fun heq => s0.start_ne_end (heq.trans h1.symm)
      simp [hne, Seg.reverse, h1, h2]
  have hB_prop : ∀ s ∈ segsB, s.startVert = b₂ ∧ s.endVert ≠ b₁ := by
    intro s hs
    rw [List.mem_map] at hs
    rcases hs with ⟨s0, hs0, rfl⟩
    have hnb := (List.mem_filter.mp (List.mem_filter.mp hs0).1).2
    have hna := (List.mem_filter.mp hs0).2
    simp only [Bool.not_eq_true', isBridge, isPendA, decide_eq_false_iff_not] at hnb hna
    have hs0_ne_b1 : s0.startVert ≠ b₁ := by
      intro h; by_cases he : s0.endVert = b₂
      · exact hnb (Or.inl ⟨h, he⟩)
      · exact hna (Or.inl ⟨h, he⟩)
    have he0_ne_b1 : s0.endVert ≠ b₁ := by
      intro h; by_cases hs' : s0.startVert = b₂
      · exact hnb (Or.inr ⟨hs', h⟩)
      · exact hna (Or.inr ⟨h, hs'⟩)
    have hpos1 := deg_pos_of_connected_branch hT.1 b₁ hb1_deg s0.startVert
    have hpos2 := deg_pos_of_connected_branch hT.1 b₁ hb1_deg s0.endVert
    have h_or : s0.startVert = b₂ ∨ s0.endVert = b₂ := by
      by_cases h1 : s0.startVert = b₂
      · exact Or.inl h1
      · by_cases h2 : s0.endVert = b₂
        · exact Or.inr h2
        · exfalso
          have hd1 : deg G s0.startVert = 1 := by
            have := hother_deg s0.startVert hs0_ne_b1 h1
            have := s0.start_term; omega
          have hd2 : deg G s0.endVert = 1 := by
            have := hother_deg s0.endVert he0_ne_b1 h2
            have := s0.end_term; omega
          exact seg_not_both_leaves hT.1 b₁ hb1_deg s0 hd1 hd2
    simp only [orient2]
    rcases h_or with h1 | h2
    · simp [h1, he0_ne_b1]
    · have hne : s0.startVert ≠ b₂ := fun heq => s0.start_ne_end (heq.trans h2.symm)
      simp [hne, Seg.reverse, h2, hs0_ne_b1]
  have hbr_one : ∃ sbr : Seg G, bridges = [sbr] := by
    cases hbr_cases : bridges with
    | nil =>
      rw [hbr_cases, List.nil_append] at hDecomp_ori
      let inA : Fin n → Prop := fun x => x = b₁ ∨ ∃ s ∈ segsA, x ∈ s.verts
      have hclosed : ∀ x, inA x → ∀ y, G.adj x y = true → inA y := by
        intro x hx y hadj
        rcases hDecomp_ori.unique_idx hadj with ⟨i, hi_edge, _⟩
        have hmem_i : (segsA ++ segsB).get i ∈ segsA ++ segsB := List.get_mem _ _
        rcases List.mem_append.mp hmem_i with h_inA | h_inB
        · exact Or.inr ⟨_, h_inA, Walk.hasEdge_mem_verts_right _ hi_edge⟩
        · exfalso
          have hx_sB : x ∈ ((segsA ++ segsB).get i).verts := Walk.hasEdge_mem_verts_left _ hi_edge
          have hsB_p := hB_prop _ h_inB
          rcases hx with rfl | ⟨sA, hsA_in, hx_sA⟩
          · have := ((segsA ++ segsB).get i).internal_deg2 x hx_sB (hsB_p.1.symm ▸ hb_ne) hsB_p.2.symm
            omega
          · have hx_ne_b1 : x ≠ b₁ := by
              intro h; subst h
              have := ((segsA ++ segsB).get i).internal_deg2 x hx_sB (hsB_p.1.symm ▸ hb_ne) hsB_p.2.symm
              omega
            have hx_ne_b2 : x ≠ b₂ := by
              intro h; subst h
              have hsA_p := hA_prop sA hsA_in
              have := sA.internal_deg2 x hx_sA (hsA_p.1.symm ▸ hb_ne.symm) hsA_p.2.symm
              omega
            rcases List.get_of_mem hsA_in with ⟨jA, hjA⟩
            have hjA_lt : jA.val < (segsA ++ segsB).length := by simp; omega
            have hjA_eq : (segsA ++ segsB).get ⟨jA.val, hjA_lt⟩ = sA := by
              simp [List.get_eq_getElem, List.getElem_append_left jA.isLt, ← hjA]
            have heq := seg_nonbranch_unique hDecomp_ori
              (i := ⟨jA.val, hjA_lt⟩) (j := i) (hjA_eq ▸ hx_sA) hx_sB (hother_deg x hx_ne_b1 hx_ne_b2)
            have hstart_eq : sA.startVert = ((segsA ++ segsB).get i).startVert := by
              rw [← hjA_eq, heq]
            rw [(hA_prop sA hsA_in).1, hsB_p.1] at hstart_eq
            exact hb_ne hstart_eq
      rcases hT.1 b₁ b₂ with ⟨w⟩
      have hb2_inA : inA b₂ := walk_closed_mem hclosed w (Or.inl rfl)
      rcases hb2_inA with h | ⟨sA, hsA_in, hb2_sA⟩
      · exact absurd h.symm hb_ne
      · have hsA_p := hA_prop sA hsA_in
        have := sA.internal_deg2 b₂ hb2_sA (hsA_p.1.symm ▸ hb_ne.symm) hsA_p.2.symm
        omega
    | cons sbr rest =>
      cases rest with
      | nil => exact ⟨sbr, rfl⟩
      | cons sbr2 rest' =>
        exfalso
        have hp1 := hbr_prop sbr (by rw [hbr_cases]; simp)
        have hp2 := hbr_prop sbr2 (by rw [hbr_cases]; simp)
        let w1 : Walk G b₁ b₂ := sbr.walk.castBoth hp1.1 hp1.2
        let w2 : Walk G b₁ b₂ := sbr2.walk.castBoth hp2.1 hp2.2
        have hw1_v : w1.verts = sbr.verts := Walk.castBoth_verts _ _ _
        have hw2_v : w2.verts = sbr2.verts := Walk.castBoth_verts _ _ _
        have heq_v : sbr.verts = sbr2.verts := by
          rw [← hw1_v, ← hw2_v]
          exact hT.2 b₁ b₂ w1 w2 (hw1_v ▸ sbr.nodup) (hw2_v ▸ sbr2.nodup)
        have hwalk_first : ∀ {u v : Fin n} (w : Walk G u v), 0 < w.len →
            ∃ y, G.adj u y = true ∧ w.hasEdge u y ∧ ∃ tl, w.verts = u :: y :: tl := by
          intro u v w hlen
          cases w with
          | nil _ => simp [Walk.len] at hlen
          | @cons _ y _ hadj r =>
            exact ⟨y, hadj, Or.inl List.mem_cons_self, r.verts.tail,
              by rw [Walk.verts]; exact congrArg (u :: ·) r.verts_eq_cons_tail⟩
        rcases hwalk_first sbr.walk sbr.len_pos with ⟨y1, hadj1, hedge1, tl1, hv1⟩
        rcases hwalk_first sbr2.walk sbr2.len_pos with ⟨y2, hadj2, hedge2, tl2, hv2⟩
        change sbr.walk.verts = sbr2.walk.verts at heq_v
        rw [hv1, hv2] at heq_v
        injection heq_v with _ heq2
        injection heq2 with hy _
        subst hy
        have hadj : G.adj b₁ y1 = true := hp1.1 ▸ hadj1
        rw [hbr_cases] at hDecomp_ori
        rcases hDecomp_ori.unique_idx hadj with ⟨k, _, hk⟩
        have h0 : ((sbr :: sbr2 :: rest' ++ (segsA ++ segsB)).get ⟨0, by simp⟩).hasEdge b₁ y1 :=
          hp1.1 ▸ hedge1
        have h1 : ((sbr :: sbr2 :: rest' ++ (segsA ++ segsB)).get ⟨1, by simp⟩).hasEdge b₁ y1 :=
          hp2.1 ▸ hedge2
        have := (hk ⟨0, by simp⟩ h0).trans (hk ⟨1, by simp⟩ h1).symm
        exact Nat.noConfusion (congrArg Fin.val this)
  rcases hbr_one with ⟨sbr, hbr_eq⟩
  rw [hbr_eq, List.singleton_append] at hDecomp_ori hPerm_ori
  have hsbr_p := hbr_prop sbr (by rw [hbr_eq]; simp)
  have hA_len : segsA.length ≥ 2 := by
    have hle := deg_le_incident_segments hDecomp_ori b₁ (by omega)
    have hB_none : segsB.filter (fun s => decide (s.startVert = b₁ ∨ s.endVert = b₁)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro s hs
      have hp := hB_prop s hs
      simp [hp.1, hb_ne.symm, hp.2]
    simp only [List.filter_cons, List.filter_append, hB_none, List.append_nil,
               hsbr_p.1, true_or, decide_true, ↓reduceIte, List.length_cons] at hle
    have hfilt_le : (segsA.filter (fun s => decide (s.startVert = b₁ ∨ s.endVert = b₁))).length ≤ segsA.length :=
      List.length_filter_le _ _
    omega
  have hB_len : segsB.length ≥ 2 := by
    have hle := deg_le_incident_segments hDecomp_ori b₂ (by omega)
    have hA_none : segsA.filter (fun s => decide (s.startVert = b₂ ∨ s.endVert = b₂)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro s hs
      have hp := hA_prop s hs
      simp [hp.1, hb_ne, hp.2]
    simp only [List.filter_cons, List.filter_append, hA_none, List.nil_append,
               hsbr_p.2, or_true, decide_true, ↓reduceIte, List.length_cons] at hle
    have hfilt_le : (segsB.filter (fun s => decide (s.startVert = b₂ ∨ s.endVert = b₂))).length ≤ segsB.length :=
      List.length_filter_le _ _
    omega
  let allVerts := b₁ :: (sbr.nonStartVerts ++ segsA.flatMap Seg.nonStartVerts ++ segsB.flatMap Seg.nonStartVerts)
  have h_ns_b1 : ∀ s ∈ sbr :: (segsA ++ segsB), b₁ ∉ s.nonStartVerts := by
    intro s hs hb1_in
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact s.start_not_mem_nonStartVerts (hsbr_p.1 ▸ hb1_in)
    · rcases List.mem_append.mp hs' with hA | hB
      · exact s.start_not_mem_nonStartVerts ((hA_prop s hA).1 ▸ hb1_in)
      · have hp := hB_prop s hB
        have hdeg2 := s.internal_deg2 b₁ (s.mem_nonStartVerts_mem_verts hb1_in) (hp.1.symm ▸ hb_ne) hp.2.symm
        omega
  have h_ns_b2_A : ∀ s ∈ segsA, b₂ ∉ s.nonStartVerts := by
    intro s hs hb2_in
    have hp := hA_prop s hs
    have hdeg2 := s.internal_deg2 b₂ (s.mem_nonStartVerts_mem_verts hb2_in) (hp.1.symm ▸ hb_ne.symm) hp.2.symm
    omega
  have hall_nd : allVerts.Nodup := by
    have hflat_eq : (sbr :: (segsA ++ segsB)).flatMap Seg.nonStartVerts =
        sbr.nonStartVerts ++ segsA.flatMap Seg.nonStartVerts ++ segsB.flatMap Seg.nonStartVerts := by
      simp [List.flatMap_cons, List.flatMap_append, List.append_assoc]
    change (b₁ :: (sbr.nonStartVerts ++ segsA.flatMap Seg.nonStartVerts ++ segsB.flatMap Seg.nonStartVerts)).Nodup
    rw [← hflat_eq, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨s, hs, hns⟩
      exact h_ns_b1 s hs hns
    · apply nodup_flatMap_of_disjoint (sbr :: (segsA ++ segsB)) Seg.nonStartVerts
      · intro s _; exact s.nonStartVerts_nodup
      · intro i j hij x hxi hxj
        have hxb1 : x ≠ b₁ := fun h => h_ns_b1 _ (List.get_mem _ _) (h ▸ hxi)
        have hxb2 : x ≠ b₂ := by
          intro h; subst h
          have h_only_zero : ∀ k : Fin (sbr :: (segsA ++ segsB)).length,
              x ∈ ((sbr :: (segsA ++ segsB)).get k).nonStartVerts → k.val = 0 := by
            intro k hk
            cases hkv : k.val with
            | zero => rfl
            | succ m =>
              exfalso
              have hlt : m + 1 < (sbr :: (segsA ++ segsB)).length := hkv ▸ k.isLt
              have hm : m < (segsA ++ segsB).length := by rw [List.length_cons] at hlt; omega
              have hmem_k : ((sbr :: (segsA ++ segsB)).get k) ∈ segsA ++ segsB := by
                have : (sbr :: (segsA ++ segsB)).get k = (segsA ++ segsB)[m]'hm := by
                  simp [List.get_eq_getElem, hkv]
                rw [this]; exact List.getElem_mem hm
              rcases List.mem_append.mp hmem_k with hA | hB
              · exact h_ns_b2_A _ hA hk
              · exact ((sbr :: (segsA ++ segsB)).get k).start_not_mem_nonStartVerts ((hB_prop _ hB).1 ▸ hk)
          exact hij (Fin.ext ((h_only_zero i hxi).trans (h_only_zero j hxj).symm))
        exact hij (seg_nonbranch_unique hDecomp_ori
          (((sbr :: (segsA ++ segsB)).get i).mem_nonStartVerts_mem_verts hxi)
          (((sbr :: (segsA ++ segsB)).get j).mem_nonStartVerts_mem_verts hxj)
          (hother_deg x hxb1 hxb2))
  have hall_mem : ∀ x : Fin n, x ∈ allVerts := by
    intro x
    by_cases hxb1 : x = b₁
    · subst hxb1; exact List.mem_cons_self
    · by_cases hxb2 : x = b₂
      · subst hxb2
        exact List.mem_cons_of_mem b₁ (List.mem_append_left _ (List.mem_append_left _ (hsbr_p.2 ▸ sbr.end_mem_nonStartVerts)))
      · have hpos := deg_pos_of_connected_branch hT.1 b₁ hb1_deg x
        cases hnbs : neighbors G x with
        | nil => rw [deg, hnbs] at hpos; simp at hpos
        | cons nb _ =>
          have hadj : G.adj x nb = true := (mem_neighbors_iff G x nb).mp (by rw [hnbs]; simp)
          rcases hDecomp_ori.unique_idx hadj with ⟨i, hi_edge, _⟩
          have hx_in : x ∈ ((sbr :: (segsA ++ segsB)).get i).verts :=
            Walk.hasEdge_mem_verts_left _ hi_edge
          have hmem_i : (sbr :: (segsA ++ segsB)).get i ∈ sbr :: (segsA ++ segsB) := List.get_mem _ _
          rcases List.mem_cons.mp hmem_i with heq_sbr | hAB
          · rw [heq_sbr, sbr.verts_eq_cons_nonStartVerts, hsbr_p.1] at hx_in
            have hns := (List.mem_cons.mp hx_in).resolve_left hxb1
            exact List.mem_cons_of_mem b₁ (List.mem_append_left _ (List.mem_append_left _ hns))
          · rcases List.mem_append.mp hAB with hA | hB
            · rw [((sbr :: (segsA ++ segsB)).get i).verts_eq_cons_nonStartVerts, (hA_prop _ hA).1] at hx_in
              have hns := (List.mem_cons.mp hx_in).resolve_left hxb1
              exact List.mem_cons_of_mem b₁ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hA, hns⟩)))
            · rw [((sbr :: (segsA ++ segsB)).get i).verts_eq_cons_nonStartVerts, (hB_prop _ hB).1] at hx_in
              have hns := (List.mem_cons.mp hx_in).resolve_left hxb2
              exact List.mem_cons_of_mem b₁ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hB, hns⟩))
  have hn_eq : n = 1 + D.sum := by
    have hlen := length_eq_of_perm_finRange allVerts hall_nd hall_mem
    simp only [allVerts, List.length_cons, List.length_append, length_flatMap,
               sbr.nonStartVerts_length] at hlen
    have hmA : segsA.map (fun s => s.nonStartVerts.length) = segsA.map Seg.len := by
      congr 1; funext s; exact s.nonStartVerts_length
    have hmB : segsB.map (fun s => s.nonStartVerts.length) = segsB.map Seg.len := by
      congr 1; funext s; exact s.nonStartVerts_length
    rw [hmA, hmB] at hlen
    have hD_sum := perm_sum_eq hPerm_ori
    simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append] at hD_sum
    omega
  have hSideA := two_branch_one_side_ge hT b₁ b₂ sbr hsbr_p.1 hsbr_p.2
    segsA segsB hA_prop hB_prop hPerm_ori hall_mem hall_nd
  have hPerm_rev : List.Perm ((sbr.reverse :: (segsB ++ segsA)).map Seg.len) D := by
    have h1 : List.Perm ((sbr :: (segsB ++ segsA)).map Seg.len) D :=
      (((List.perm_append_comm (l₁ := segsB) (l₂ := segsA)).cons sbr).map Seg.len).trans hPerm_ori
    simpa [sbr.reverse_len] using h1
  let allVertsB := b₂ :: (sbr.reverse.nonStartVerts ++ segsB.flatMap Seg.nonStartVerts ++ segsA.flatMap Seg.nonStartVerts)
  have hperm_sbr_v : List.Perm (b₁ :: sbr.nonStartVerts) (b₂ :: sbr.reverse.nonStartVerts) := by
    have h1 : b₁ :: sbr.nonStartVerts = sbr.verts := by
      rw [sbr.verts_eq_cons_nonStartVerts, hsbr_p.1]
    have h2 : b₂ :: sbr.reverse.nonStartVerts = sbr.reverse.verts := by
      rw [sbr.reverse.verts_eq_cons_nonStartVerts]; simp [Seg.reverse, hsbr_p.2]
    rw [h1, h2, sbr.reverse_verts]
    exact (List.reverse_perm sbr.verts).symm
  have hperm_allB : List.Perm allVerts allVertsB := by
    have h1 : allVerts = (b₁ :: sbr.nonStartVerts) ++ (segsA.flatMap Seg.nonStartVerts ++ segsB.flatMap Seg.nonStartVerts) := by
      simp only [allVerts, List.cons_append, List.append_assoc]
    have h2 : allVertsB = (b₂ :: sbr.reverse.nonStartVerts) ++ (segsB.flatMap Seg.nonStartVerts ++ segsA.flatMap Seg.nonStartVerts) := by
      simp only [allVertsB, List.cons_append, List.append_assoc]
    rw [h1, h2]
    exact hperm_sbr_v.append List.perm_append_comm
  have hallB_nd : allVertsB.Nodup := (hperm_allB.nodup_iff).mp hall_nd
  have hallB_mem : ∀ x, x ∈ allVertsB := fun x => hperm_allB.mem_iff.mp (hall_mem x)
  have hSideB := two_branch_one_side_ge hT b₂ b₁
    sbr.reverse hsbr_p.2 hsbr_p.1 segsB segsA hB_prop hA_prop hPerm_rev hallB_mem hallB_nd
  rw [sbr.reverse_len] at hSideB
  refine ⟨hn_eq, sbr.len, segsA.map Seg.len, segsB.map Seg.len, ?_, by simpa using hA_len, by simpa using hB_len, hSideA, hSideB⟩
  simpa [List.map_append] using hPerm_ori.symm

end Remoteness
