import CallanPermutationCode

namespace PoweredCatalan.CallanGrowth

def suppressed (c : Nat) (u : List Nat) : Nat := u.countP (fun x => decide (x≤c))

mutual
  theorem Tree.threshold_split (t : Tree) (c : Nat) :
      t.score none = t.score (some c) + suppressed c t.unaryFirst := by
    cases t with
    | node x f =>
      have hh := Forest.threshold_split f c
      cases f with
      | nil =>
        simp [Tree.score,Forest.score,Tree.unaryFirst,Forest.len,markHead,suppressed]
      | cons a u =>
        cases u with
        | nil =>
          have he : (Forest.cons a .nil).unaryFirst=a.unaryFirst := rfl
          rw [he] at hh
          simp only [Tree.score,Forest.len,markHead,Tree.unaryFirst,suppressed,Forest.score,
            Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
            Bool.toNat_true,List.countP_cons] at *
          by_cases lt : c<x
          · have hn : ¬x≤c := by omega
            simp [lt,hn]
            omega
          · have hl : x≤c := by omega
            simp [lt,hl]
            omega
        | cons b u =>
          change (Forest.cons a (Forest.cons b u)).score none =
            (Forest.cons a (Forest.cons b u)).score (some c) + suppressed c a.unaryFirst at hh
          simp only [Tree.score,Tree.unaryFirst,Forest.len,markHead]
          have hge : 2≤u.len+1+1 := by omega
          simp [hge,hh]
          omega
  theorem Forest.threshold_split (f : Forest) (c : Nat) :
      f.score none = f.score (some c) + suppressed c f.unaryFirst := by
    cases f with
    | nil => rfl
    | cons a u =>
      have h := Tree.threshold_split a c
      simp only [Forest.score,Forest.unaryFirst]
      omega
end

mutual
  theorem Tree.last_relabel (g : Nat → Nat) (a : Tree) :
      (a.relabel g).lastLeaf=g a.lastLeaf := by
    cases a with
    | node x C =>
      have hh := Forest.after_relabel g C none
      change (C.relabel g).after none = (C.after none).map g at hh
      simp only [Tree.relabel,Tree.lastLeaf,hh]
      cases C.after none <;> rfl
  theorem Forest.after_relabel (g : Nat → Nat) (f : Forest) (p : Option Nat) :
      (f.relabel g).after (p.map g)=(f.after p).map g := by
    cases f with
    | nil => rfl
    | cons a t =>
      simp only [Forest.relabel,Forest.after,Tree.last_relabel]
      exact Forest.after_relabel g t (some a.lastLeaf)
end

def IncludesBefore (prev : Option Nat) (labels : List Nat) : List Nat :=
  prev.toList ++ labels

theorem order_restrict_labels (g : Nat → Nat) (before : Option Nat)
    (L R : List Nat)
    (h : ∀ x∈IncludesBefore before (L++R), ∀ y∈IncludesBefore before (L++R),
      g x< g y ↔ x<y) :
    ∀ x∈IncludesBefore before L, ∀ y∈IncludesBefore before L, g x<g y ↔ x<y := by
  intro x hx y hy
  have emb : ∀ z∈IncludesBefore before L, z∈IncludesBefore before (L++R) := by
    intro z hz
    simp only [IncludesBefore,List.mem_append] at *
    exact hz.elim Or.inl (fun hx => Or.inr (Or.inl hx))
  exact h x (emb x hx) y (emb y hy)

mutual
  theorem Tree.score_relabel (t : Tree) (g : Nat → Nat) (p : Option Nat)
      (h : ∀ x∈IncludesBefore p t.labels, ∀ y∈IncludesBefore p t.labels,
        g x<g y ↔ x<y) :
      (t.relabel g).score (p.map g) = t.score p := by
    cases t with
    | node x C =>
      have he : markHead C.len (g x) (p.map g)=markHead C.len x p := by
        cases p with
        | none => rfl
        | some y =>
          have hh := h y (by simp [IncludesBefore]) x (by simp [IncludesBefore,Tree.labels])
          have eq : decide (g y<g x) = decide (y<x) := by
            by_cases hy : y<x
            · simp [hy,hh.mpr hy]
            · have hn : ¬g y<g x := fun h => hy (hh.mp h)
              simp [hy,hn]
          simp [markHead,eq]
      have em : ∀ z∈IncludesBefore p C.labels, z∈IncludesBefore p (Tree.node x C).labels := by
        intro z hz
        simp only [IncludesBefore,Tree.labels,List.mem_append,List.mem_cons] at *
        exact hz.elim Or.inl (fun hh => Or.inr (Or.inr hh))
      have hh := Forest.score_relabel C g p (fun a ha b hb => h a (em a ha) b (em b hb))
      simp [Tree.relabel,Tree.score,he,hh]
  theorem Forest.score_relabel (f : Forest) (g : Nat → Nat) (p : Option Nat)
      (h : ∀ x∈IncludesBefore p f.labels, ∀ y∈IncludesBefore p f.labels,
        g x<g y ↔ x<y) :
      (f.relabel g).score (p.map g) = f.score p := by
    cases f with
    | nil => rfl
    | cons a t =>
      have ha : ∀ x∈IncludesBefore p a.labels, ∀ y∈IncludesBefore p a.labels,
          g x<g y ↔ x<y := order_restrict_labels g p a.labels t.labels h
      have ht0 : a.lastLeaf∈a.labels := a.leaf_mem_labels _ a.lastLeaf_mem
      have embed : ∀ x∈IncludesBefore (some a.lastLeaf) t.labels,
          x∈IncludesBefore p (Forest.cons a t).labels := by
        intro x hx
        unfold IncludesBefore at *
        simp only [Option.toList_some,List.singleton_append,List.mem_cons] at hx
        rcases hx with rfl|hx
        · simp [Forest.labels,ht0]
        · simp [Forest.labels,hx]
      have ht : (t.relabel g).score ((some a.lastLeaf).map g) = t.score (some a.lastLeaf) :=
        Forest.score_relabel t g (some a.lastLeaf) (fun x hx y hy => h x (embed x hx) y (embed y hy))
      simp only [Forest.relabel,Forest.score,Tree.last_relabel]
      rw [Tree.score_relabel a g p ha]
      exact congrArg (Nat.add (a.score p)) ht
end

mutual
  theorem Tree.unaryFirst_relabel (g : Nat → Nat) (t : Tree) :
      (t.relabel g).unaryFirst=t.unaryFirst.map g := by
    cases t with
    | node x f =>
      cases f with
      | nil => rfl
      | cons a f =>
        cases f with
        | nil => simp [Tree.relabel,Forest.relabel,Tree.unaryFirst,Tree.unaryFirst_relabel g a]
        | cons b f => exact Tree.unaryFirst_relabel g a
  theorem Forest.unaryFirst_relabel (g : Nat → Nat) (f : Forest) :
      (f.relabel g).unaryFirst=f.unaryFirst.map g := by
    cases f with
    | nil => rfl
    | cons a t => exact Tree.unaryFirst_relabel g a
end

theorem attached_cutoff_score (f : Forest) (g : Nat → Nat) (before d : Nat)
    (order : ∀ x∈f.labels, ∀ y∈f.labels, g x<g y ↔ x<y)
    (cut : ∀ x∈f.unaryFirst, g x≤before ↔ x+1≤d) :
    f.score none =
      (f.relabel g).score (some before) +
        (f.unaryFirst.map Nat.succ).countP (fun x => decide (x≤d)) := by
  have a := Forest.threshold_split (f.relabel g) before
  have b := Forest.score_relabel f g none (by simpa [IncludesBefore] using order)
  change (f.relabel g).score none = f.score none at b
  rw [b,Forest.unaryFirst_relabel] at a
  rw [a]
  congr 1
  simp only [suppressed,List.countP_map]
  apply List.countP_congr
  intro x hx
  change decide (g x≤before) = true ↔ decide (x+1≤d) = true
  simp only [decide_eq_true_eq]
  exact cut x hx

end PoweredCatalan.CallanGrowth
