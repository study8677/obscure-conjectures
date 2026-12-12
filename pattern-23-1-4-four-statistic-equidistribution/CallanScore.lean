import CallanRightPath

namespace PoweredCatalan.CallanGrowth
open PoweredCatalan.InversionGrowth

def markHead (k x : Nat) (prev : Option Nat) : Nat :=
  if 2≤k then 1 else
  if k=1 then ((prev.map (fun y => decide (y<x))).getD true).toNat else 0

mutual
  def Tree.lastLeaf : Tree → Nat
  | .node x f => (f.after none).getD x
  def Forest.after (prev : Option Nat) : Forest → Option Nat
  | .nil => prev
  | .cons a t => t.after (some a.lastLeaf)
end

mutual
  def Tree.score (prev : Option Nat) : Tree → Nat
  | .node x f => markHead f.len x prev + f.score prev
  def Forest.score (prev : Option Nat) : Forest → Nat
  | .nil => 0
  | .cons a t => a.score prev + t.score (some a.lastLeaf)
end

theorem Forest.after_app (prev : Option Nat) (u v : Forest) :
    (u.app v).after prev = v.after (u.after prev) := by
  cases u with
  | nil => rfl
  | cons a t =>
    exact Forest.after_app (some a.lastLeaf) t v
termination_by structural u

theorem Forest.score_app (prev : Option Nat) (u v : Forest) :
    (u.app v).score prev = u.score prev + v.score (u.after prev) := by
  cases u with
  | nil => simp [Forest.app,Forest.score,Forest.after]
  | cons a t =>
    simp only [Forest.app,Forest.score,Forest.after]
    rw [Forest.score_app (some a.lastLeaf) t v]
    omega
termination_by structural u

theorem Forest.after_irrel (u : Forest) (hu : u≠.nil) (p q : Option Nat) :
    u.after p=u.after q := by cases u <;> simp_all [Forest.after]

mutual
  theorem Tree.lastLeaf_mem (a : Tree) : a.lastLeaf∈a.leaves := by
    cases a with
    | node x f =>
      cases f with
      | nil => simp [Tree.lastLeaf,Tree.leaves,Forest.after]
      | cons b w =>
        obtain ⟨v,hv,he⟩ := Forest.after_some (.cons b w) (by intro h; cases h) none
        change (Forest.after none (.cons b w)).getD x ∈ _
        rw [he]
        exact hv
  theorem Forest.after_some (u : Forest) (hu : u≠.nil) (p : Option Nat) :
      ∃ x∈u.leaves, u.after p = some x := by
    cases u with
    | nil => contradiction
    | cons a t =>
      cases t with
      | nil => exact ⟨a.lastLeaf,by simp [Forest.leaves,Tree.lastLeaf_mem a],rfl⟩
      | cons b t =>
        obtain ⟨x,hx,he⟩ := Forest.after_some (.cons b t) (by intro h; cases h) (some a.lastLeaf)
        exact ⟨x,List.mem_append.mpr (Or.inr hx),he⟩
end

mutual
  theorem Tree.last_shift (a : Tree) : a.shift.lastLeaf=a.lastLeaf+1 := by
    cases a with
    | node x f =>
      have hh := Forest.after_shift f none
      simp only [Tree.shift,Tree.lastLeaf]
      change f.shift.after none = (f.after none).map Nat.succ at hh
      rw [hh]
      cases f.after none <;> rfl
  theorem Forest.after_shift (f : Forest) (p : Option Nat) :
      f.shift.after (p.map Nat.succ) = (f.after p).map Nat.succ := by
    cases f with
    | nil => rfl
    | cons a t =>
      simp only [Forest.shift,Forest.after,Tree.last_shift]
      exact Forest.after_shift t (some a.lastLeaf)
end

theorem markHead_shift (k x : Nat) (p : Option Nat) :
    markHead k (x+1) (p.map Nat.succ)=markHead k x p := by
  cases p <;> simp [markHead]

mutual
  theorem Tree.score_shift (a : Tree) (p : Option Nat) :
      a.shift.score (p.map Nat.succ)=a.score p := by
    cases a with
    | node x f => simp [Tree.shift,Tree.score,markHead_shift,Forest.score_shift f p]
  theorem Forest.score_shift (f : Forest) (p : Option Nat) :
      f.shift.score (p.map Nat.succ)=f.score p := by
    cases f with
    | nil => rfl
    | cons a t =>
      simp only [Forest.shift,Forest.score,Tree.score_shift a p,Tree.last_shift]
      have hh := Forest.score_shift t (some a.lastLeaf)
      exact congrArg (Nat.add (a.score p)) hh
end

mutual
  theorem Tree.score_zero_none (f : Tree) (pos : ∀ x∈f.labels,0<x) :
      f.score (some 0)=f.score none := by
    cases f with
    | node x C =>
      have hx := pos x (by simp [Tree.labels])
      have hC : ∀ y∈C.labels,0<y := fun y hy => pos y (by simp [Tree.labels,hy])
      simp [Tree.score,markHead,hx,Forest.score_zero_none C hC]
  theorem Forest.score_zero_none (f : Forest) (pos : ∀ x∈f.labels,0<x) :
      f.score (some 0)=f.score none := by
    cases f with
    | nil => rfl
    | cons a t =>
      have hA : ∀ y∈a.labels,0<y := fun y hy => pos y (by simp [Forest.labels,hy])
      simp [Forest.score,Tree.score_zero_none a hA]
end

theorem addLeaf_score (f : Forest) (pos : ∀ x∈f.labels,0<x) :
    (addLeaf f).score none=f.score none := by
  have h := Forest.score_shift f (some 0)
  change f.shift.score (some 1) = f.score (some 0) at h
  simpa [addLeaf,Tree.score,Tree.lastLeaf,Forest.len,Forest.score,Forest.after,markHead] using
    h.trans (Forest.score_zero_none f pos)

theorem addInternal_score (f : Forest) (i c : Nat)
    (hi : i+c≤f.len) (hc : 0<c) (pos : ∀ x∈f.labels,0<x) :
    (addInternal f i c).score none=f.score none+(if 2≤c ∨ i=0 then 1 else 0) := by
  let g:=f.shift
  let L:=g.take i
  let C:=(g.drop i).take c
  let R:=(g.drop i).drop c
  have split : g=L.app (C.app R) := by dsimp [L,C,R]; rw [Forest.take_drop,Forest.take_drop]
  have hL : L.len=i := by
    have hif : i≤f.len := by omega
    simp [L,g,Nat.min_eq_left hif]
  have hC : C.len=c := by
    have hb : c≤f.len-i := by omega
    simp [C,g,Nat.min_eq_left hb]
  have nonC : C≠.nil := by intro h; rw [h,Forest.len] at hC; omega
  let prior:=L.after none
  have sameLast : some (Tree.node 1 C).lastLeaf = C.after prior := by
    obtain ⟨x,hx,he⟩ := Forest.after_some C nonC none
    rw [Forest.after_irrel C nonC prior none,he]
    simp [Tree.lastLeaf,he]
  have localPoint : markHead C.len 1 prior=(if 2≤c ∨ i=0 then 1 else 0) := by
    rw [hC]
    by_cases h : 2≤c
    · simp [h,markHead]
    · have hh : c=1 := by omega
      by_cases h0 : i=0
      · have hl : L=.nil := (Forest.len_eq_zero L).mp (hL.trans h0)
        simp [hh,h0,prior,hl,Forest.after,markHead]
      · have hl : L≠.nil := fun hh => h0 (hL.symm.trans ((Forest.len_eq_zero L).mpr hh))
        obtain ⟨v,hv,he⟩ := Forest.after_some L hl none
        have hv' : v∈g.labels := by
          rw [split,Forest.labels_app]
          exact List.mem_append.mpr (Or.inl (Forest.leaf_mem_labels L v hv))
        have hV : 1<v := by
          change v∈f.shift.labels at hv'
          rw [Forest.shift_labels] at hv'
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv'
          have hh := pos a ha
          omega
        simp [hh,h0,prior,he,markHead,show v≠0 by omega]
  have sh : g.score none=f.score none := Forest.score_shift f none
  rw [split,Forest.score_app,Forest.score_app] at sh
  change (L.app (.cons (.node 1 C) R)).score none = _
  rw [Forest.score_app]
  simp only [Forest.score,Tree.score]
  rw [sameLast,localPoint]
  change L.score none + (_ + C.score prior + R.score (C.after prior)) = _
  dsimp [prior]
  omega

/-- Exact concrete score transport for all histories, with no size bounds. -/
theorem history_forest_score {n k : Nat} (t : History n k) :
    t.score = (History.forest t).score none + if n=0 then 0 else 1 := by
  induction t with
  | empty => simp [History.score,History.forest,Forest.score]
  | @leaf n k p ih =>
    have pos : ∀ x∈(History.forest p).labels,0<x := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ((history_labels p).mem_iff.mp hx)
      omega
    simp only [History.score,History.forest,addLeaf_score _ pos, Nat.succ_ne_zero,ite_false]
    by_cases z : n=0
    · subst n
      cases p
      simp [History.forest,Forest.score]
    · simpa [z] using ih
  | @wrap n k p a b hab hb ih =>
    have pos : ∀ x∈(History.forest p).labels,0<x := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ((history_labels p).mem_iff.mp hx)
      omega
    have hv : b-1-a+(k-b+1)≤(History.forest p).len := by
      rw [history_forest_degree p]; omega
    have hc : 0<k-b+1 := by omega
    have nz : n≠0 := by intro h; subst n; cases p; omega
    have hpt : (2≤k-b+1 ∨ b-1-a=0) ↔ (b<k ∨ a+1=k) := by
      -- a is the extra zero's rank, so first child is chosen in the unary case.
      omega
    simp only [History.score,History.forest,addInternal_score _ _ _ hv hc pos,nz,ite_false,
      Nat.succ_ne_zero,hpt,ih]
    omega

end PoweredCatalan.CallanGrowth
