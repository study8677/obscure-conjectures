import CallanGrowth

namespace PoweredCatalan.CallanGrowth
open PoweredCatalan.InversionGrowth

mutual
  def Tree.relabel (g : Nat → Nat) : Tree → Tree
  | .node x f => .node (g x) (f.relabel g)
  def Forest.relabel (g : Nat → Nat) : Forest → Forest
  | .nil => .nil
  | .cons a f => .cons (a.relabel g) (f.relabel g)
end

mutual
  theorem Tree.labels_relabel (g : Nat → Nat) (t : Tree) :
      (t.relabel g).labels = t.labels.map g := by
    cases t with
    | node x f => simp [Tree.relabel,Tree.labels,Forest.labels_relabel g f]
  theorem Forest.labels_relabel (g : Nat → Nat) (f : Forest) :
      (f.relabel g).labels = f.labels.map g := by
    cases f with
    | nil => rfl
    | cons a t => simp [Forest.relabel,Forest.labels,Tree.labels_relabel g a,Forest.labels_relabel g t]
end

mutual
  theorem Tree.leaves_relabel (g : Nat → Nat) (t : Tree) :
      (t.relabel g).leaves = t.leaves.map g := by
    cases t with
    | node x f =>
      cases f with
      | nil => rfl
      | cons a f =>
        simp [Tree.relabel,Tree.leaves,Forest.relabel,
          Tree.leaves_relabel g a,Forest.leaves_relabel g f]
  theorem Forest.leaves_relabel (g : Nat → Nat) (f : Forest) :
      (f.relabel g).leaves = f.leaves.map g := by
    cases f with
    | nil => rfl
    | cons a t => simp [Forest.relabel,Forest.leaves,Tree.leaves_relabel g a,Forest.leaves_relabel g t]
end

mutual
  theorem Tree.increases_relabel (g : Nat → Nat) (t : Tree) (h : t.increases)
      (ho : ∀ x∈t.labels, ∀ y∈t.labels, x<y → g x<g y) : (t.relabel g).increases := by
    cases t with
    | node x f =>
      refine ⟨?_,Forest.increases_relabel g f h.2 ?_⟩
      · intro y hy
        rw [Forest.labels_relabel] at hy
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
        exact ho x (by simp [Tree.labels]) z (by simp [Tree.labels,hz]) (h.1 z hz)
      · intro a ha b hb hlt
        exact ho a (by simp [Tree.labels,ha]) b (by simp [Tree.labels,hb]) hlt
  theorem Forest.increases_relabel (g : Nat → Nat) (f : Forest) (h : f.increases)
      (ho : ∀ x∈f.labels, ∀ y∈f.labels, x<y → g x<g y) : (f.relabel g).increases := by
    cases f with
    | nil => trivial
    | cons a t =>
      exact ⟨Tree.increases_relabel g a h.1
        (fun x hx y hy hlt => ho x (by simp [Forest.labels,hx]) y (by simp [Forest.labels,hy]) hlt),
        Forest.increases_relabel g t h.2
        (fun x hx y hy hlt => ho x (by simp [Forest.labels,hx]) y (by simp [Forest.labels,hy]) hlt)⟩
end

mutual
  theorem Tree.shift_unshift (t : Tree) (h : ∀ x∈t.labels,0<x) :
      (t.relabel (fun x => x-1)).shift=t := by
    cases t with
    | node x f =>
      have hx := h x (by simp [Tree.labels])
      have he : x-1+1=x := by omega
      simp only [Tree.relabel,Tree.shift,he]
      rw [Forest.shift_unshift f (fun y hy => h y (by simp [Tree.labels,hy]))]
  theorem Forest.shift_unshift (t : Forest) (h : ∀ x∈t.labels,0<x) :
      (t.relabel (fun x => x-1)).shift=t := by
    cases t with
    | nil => rfl
    | cons a t =>
      simp only [Forest.relabel,Forest.shift]
      rw [Tree.shift_unshift a (fun y hy => h y (by simp [Forest.labels,hy])),
        Forest.shift_unshift t (fun y hy => h y (by simp [Forest.labels,hy]))]
end

@[simp] theorem Forest.relabel_len (g : Nat → Nat) (f : Forest) :
    (f.relabel g).len=f.len := by
  cases f with
  | nil => rfl
  | cons a t => simp [Forest.relabel,Forest.len,Forest.relabel_len g t]
termination_by structural f

theorem Forest.split_root (f : Forest) (x : Nat) (hx : x∈f.roots) :
    ∃ L C R : Forest, f=L.app (.cons (.node x C) R) := by
  cases f with
  | nil => simp [Forest.roots] at hx
  | cons a t =>
    cases a with
    | node y c =>
      rcases List.mem_cons.mp hx with e|ht
      · subst y; exact ⟨.nil,c,t,rfl⟩
      · obtain ⟨L,C,R,h⟩ := Forest.split_root t x ht
        exact ⟨.cons (.node y c) L,C,R,by simp [Forest.app,← h]⟩
termination_by structural f

theorem Forest.app_assoc (a b c : Forest) :
    (a.app b).app c=a.app (b.app c) := by
  cases a with
  | nil => rfl
  | cons x t => simp [Forest.app,Forest.app_assoc t b c]
termination_by structural a

@[simp] theorem Forest.take_app_len (a b : Forest) :
    (a.app b).take a.len = a := by
  cases a with
  | nil => rfl
  | cons x t => simp [Forest.app,Forest.take,Forest.len,Forest.take_app_len t b]
termination_by structural a

@[simp] theorem Forest.drop_app_len (a b : Forest) :
    (a.app b).drop a.len = b := by
  cases a with
  | nil => rfl
  | cons x t => simp [Forest.app,Forest.drop,Forest.len,Forest.drop_app_len t b]
termination_by structural a

theorem Forest.increases_app_iff (a b : Forest) :
    (a.app b).increases ↔ a.increases ∧ b.increases := by
  cases a with
  | nil => simp [Forest.app,Forest.increases]
  | cons x t => simp [Forest.app,Forest.increases,Forest.increases_app_iff t b,and_assoc]
termination_by structural a

mutual
  theorem Tree.leaf_exists (t : Tree) : ∃ x, x∈t.leaves := by
    cases t with
    | node x f =>
      cases f with
      | nil => exact ⟨x,by simp [Tree.leaves]⟩
      | cons a t =>
        obtain ⟨y,hy⟩ := Tree.leaf_exists a
        exact ⟨y,by simp [Tree.leaves,hy]⟩
  theorem Forest.leaf_exists (f : Forest) (h : f≠.nil) : ∃ x, x∈f.leaves := by
    cases f with
    | nil => contradiction
    | cons a t =>
      obtain ⟨y,hy⟩ := Tree.leaf_exists a
      exact ⟨y,by simp [Forest.leaves,hy]⟩
end

mutual
  theorem Tree.leaf_mem_labels (t : Tree) (x : Nat) (h : x∈t.leaves) : x∈t.labels := by
    cases t with
    | node a f =>
      cases f with
      | nil => simpa [Tree.leaves,Tree.labels,Forest.labels] using h
      | cons c f =>
        exact List.mem_cons_of_mem _ (Forest.leaf_mem_labels (.cons c f) x h)
  theorem Forest.leaf_mem_labels (f : Forest) (x : Nat) (h : x∈f.leaves) : x∈f.labels := by
    cases f with
    | nil => simp [Forest.leaves] at h
    | cons a t =>
      rcases List.mem_append.mp h with h1|h2
      · exact List.mem_append.mpr (Or.inl (Tree.leaf_mem_labels a x h1))
      · exact List.mem_append.mpr (Or.inr (Forest.leaf_mem_labels t x h2))
end

/-- Retaining the ordered children is essential when contracting label 1. -/
def contract (L C R : Forest) : Forest :=
  (L.app (C.app R)).relabel (fun x => x-1)

theorem contract_raw_labels {n : Nat} (L C R : Forest)
    (h : IsCallan (n+1) (L.app (.cons (.node 1 C) R))) :
    (L.app (C.app R)).labels.Perm (((List.range n).map Nat.succ).map Nat.succ) := by
  have move := List.perm_append_comm (l₁ := L.labels) (l₂ := [1])
  have move' := move.append_right (C.labels++R.labels)
  have normalized :
      (L.app (.cons (.node 1 C) R)).labels.Perm (1 :: (L.app (C.app R)).labels) := by
    simp_all [Forest.labels,Tree.labels,List.append_assoc]
  have p := normalized.symm.trans h.1
  rw [List.range_succ_eq_map,List.map_cons] at p
  exact p.cons_inv

theorem contract_raw_min {n : Nat} (L C R : Forest)
    (h : IsCallan (n+1) (L.app (.cons (.node 1 C) R))) :
    ∀ x∈(L.app (C.app R)).labels, 1<x := by
  intro x hx
  have h1 := (contract_raw_labels L C R h).mem_iff.mp hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h1
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  omega

theorem leaf_one_first {n : Nat} (L R : Forest)
    (h : IsCallan (n+1) (L.app (.cons (.node 1 .nil) R))) : L=.nil := by
  by_cases hn : L=.nil
  · exact hn
  · obtain ⟨x,hx⟩ := Forest.leaf_exists L hn
    have xl : x∈(L.app R).labels := by
      simp [Forest.leaf_mem_labels L x hx]
    have hh := contract_raw_min L .nil R h x xl
    have ho : List.Pairwise (fun x y : Nat => x<y) (L.leaves ++ (1::R.leaves)) := by
      simpa [Forest.leaves,Tree.leaves] using h.2.2
    have hn := (List.pairwise_append.mp ho).2.2 x hx 1 (by simp)
    omega

theorem contract_callan {n : Nat} (L C R : Forest)
    (h : IsCallan (n+1) (L.app (.cons (.node 1 C) R))) : IsCallan n (contract L C R) := by
  have hm := contract_raw_min L C R h
  refine ⟨?_,?_,?_⟩
  · rw [contract,Forest.labels_relabel]
    have hp := (contract_raw_labels L C R h).map (fun x => x-1)
    simpa [List.map_map,Function.comp_def] using hp
  · have hw : L.increases ∧ C.increases ∧ R.increases := by
      have hh := (Forest.increases_app_iff _ _).mp h.2.1
      exact ⟨hh.1,hh.2.1.2,hh.2.2⟩
    exact Forest.increases_relabel _ _ (Forest.app_increases _ _ hw.1
      (Forest.app_increases _ _ hw.2.1 hw.2.2))
      (fun x hx y hy hlt => by have hxx := hm x hx; omega)
  · have hp : List.Pairwise (fun x y : Nat => x<y) (L.app (C.app R)).leaves := by
      cases C with
      | nil =>
        have he := leaf_one_first L R h
        subst L
        exact (List.pairwise_cons.mp h.2.2).2
      | cons a t =>
        simpa [Forest.leaves,Tree.leaves,List.append_assoc] using h.2.2
    rw [contract,Forest.leaves_relabel,List.pairwise_map]
    rw [List.pairwise_iff_getElem] at hp ⊢
    intro i j hi hj hij
    have hs := hp i j hi hj hij
    have hx := hm _ (Forest.leaf_mem_labels _ _ (List.getElem_mem hi))
    omega

theorem contract_len (L C R : Forest) : (contract L C R).len=L.len+C.len+R.len := by
  simp [contract, Nat.add_assoc]

theorem contract_rebuild_internal {n : Nat} (L C R : Forest)
    (h : IsCallan (n+1) (L.app (.cons (.node 1 C) R))) :
    addInternal (contract L C R) L.len C.len=L.app (.cons (.node 1 C) R) := by
  have he : (contract L C R).shift=L.app (C.app R) :=
    Forest.shift_unshift _ (fun x hx => by have hm := contract_raw_min L C R h x hx; omega)
  simp [addInternal,he]

theorem contract_rebuild_leaf {n : Nat} (R : Forest)
    (h : IsCallan (n+1) (.cons (.node 1 .nil) R)) :
    addLeaf (contract .nil .nil R)=.cons (.node 1 .nil) R := by
  have he : (contract .nil .nil R).shift=R :=
    Forest.shift_unshift _ (fun x hx => by have hm := contract_raw_min .nil .nil R h x hx; omega)
  simp [addLeaf,he]

/-- Every valid concrete Callan forest has a well-formed growth history. -/
theorem forest_complete (n : Nat) (f : Forest) (h : IsCallan n f) :
    ∃ t : History n f.len, History.forest t=f := by
  induction n generalizing f with
  | zero =>
    cases f with
    | nil => exact ⟨.empty,rfl⟩
    | cons a t =>
      cases a with
      | node x c =>
        have hm : x∈(Forest.cons (.node x c) t).labels := by simp [Forest.labels,Tree.labels]
        have hn := h.1.mem_iff.mp hm
        simp at hn
  | succ n ih =>
    obtain ⟨L,C,R,rfl⟩ := Forest.split_root f 1 (callan_smallest_is_root_child h (by omega))
    have hs := contract_callan L C R h
    obtain ⟨t,ht⟩ := ih _ hs
    cases C with
    | nil =>
      have hl := leaf_one_first L R h
      subst L
      have hp : (contract .nil .nil R).len=R.len := by simp [contract,Forest.len]
      have he : (Forest.nil.app (.cons (.node 1 .nil) R)).len = (contract .nil .nil R).len+1 := by
        simp [Forest.app,Forest.len,hp]
      rw [he]
      exact ⟨.leaf t,by simp [History.forest,ht,contract_rebuild_leaf R h,Forest.app]⟩
    | cons a C =>
      let S := Forest.cons a C
      let k := (contract L S R).len
      let b := (L.app (.cons (.node 1 S) R)).len
      let j := R.len
      have hk : k=L.len+S.len+R.len := contract_len L S R
      have hb : b=L.len+R.len+1 := by simp [b,Forest.len]; omega
      have hn : 0<S.len := by simp [S,Forest.len]
      have hp : j<b := by dsimp [j]; omega
      have hbk : b≤k := by omega
      refine ⟨History.wrap t j b hp hbk,?_⟩
      have hi : b-1-j=L.len := by dsimp [j]; omega
      have hc : k-b+1=S.len := by omega
      change addInternal (History.forest t) (b-1-j) (k-b+1) = _
      rw [ht,hi,hc,contract_rebuild_internal L S R h]

end PoweredCatalan.CallanGrowth
