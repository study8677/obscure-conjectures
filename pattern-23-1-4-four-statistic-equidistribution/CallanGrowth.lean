import InversionHistory

namespace PoweredCatalan.CallanGrowth

open PoweredCatalan.InversionGrowth

mutual
  inductive Tree where
    | node (label : Nat) (children : Forest)
  inductive Forest where
    | nil
    | cons (head : Tree) (tail : Forest)
end

def Forest.len : Forest → Nat
  | .nil => 0
  | .cons _ t => t.len+1

def Forest.app : Forest → Forest → Forest
  | .nil, r => r
  | .cons a l, r => .cons a (l.app r)

def Forest.take : Nat → Forest → Forest
  | 0,_ => .nil
  | _,.nil => .nil
  | n+1,.cons a t => .cons a (t.take n)

def Forest.drop : Nat → Forest → Forest
  | 0,x => x
  | _,.nil => .nil
  | n+1,.cons _ t => t.drop n

mutual
  def Tree.shift : Tree → Tree
  | .node x f => .node (x+1) f.shift
  def Forest.shift : Forest → Forest
  | .nil => .nil
  | .cons a t => .cons a.shift t.shift
end

mutual
  def Tree.labels : Tree → List Nat
  | .node x f => x :: f.labels
  def Forest.labels : Forest → List Nat
  | .nil => []
  | .cons a t => a.labels ++ t.labels
end

mutual
  def Tree.leaves : Tree → List Nat
  | .node x .nil => [x]
  | .node _ (.cons a t) => a.leaves ++ t.leaves
  def Forest.leaves : Forest → List Nat
  | .nil => []
  | .cons a t => a.leaves ++ t.leaves
end

@[simp] theorem Forest.len_app (v w : Forest) : (v.app w).len=v.len+w.len := by
  cases v with
  | nil => simp [Forest.app,Forest.len]
  | cons a t => simp [Forest.app,Forest.len,Forest.len_app t w]; omega
termination_by structural v

@[simp] theorem Forest.len_take (i : Nat) (f : Forest) :
    (f.take i).len=min i f.len := by
  cases f with
  | nil => cases i <;> simp [Forest.take,Forest.len]
  | cons a t =>
    cases i with
    | zero => simp [Forest.take,Forest.len]
    | succ i =>
      simp only [Forest.take,Forest.len]
      rw [Forest.len_take i t]
      omega
termination_by structural f

@[simp] theorem Forest.len_drop (i : Nat) (f : Forest) :
    (f.drop i).len=f.len-i := by
  cases f with
  | nil => cases i <;> simp [Forest.drop,Forest.len]
  | cons a t =>
    cases i with
    | zero => simp [Forest.drop]
    | succ i => simp [Forest.drop,Forest.len,Forest.len_drop i t]
termination_by structural f

@[simp] theorem Forest.shift_len (v : Forest) : v.shift.len=v.len := by
  cases v with
  | nil => rfl
  | cons a t => simp [Forest.len,Forest.shift,Forest.shift_len t]
termination_by structural v

theorem Forest.take_drop (i : Nat) (f : Forest) : (f.take i).app (f.drop i)=f := by
  cases f with
  | nil => cases i <;> rfl
  | cons a t =>
    cases i with
    | zero => rfl
    | succ i => simp [Forest.take,Forest.drop,Forest.app,Forest.take_drop i t]
termination_by structural f

@[simp] theorem Forest.labels_app (v w : Forest) :
    (v.app w).labels=v.labels++w.labels := by
  cases v with
  | nil => simp [Forest.app,Forest.labels]
  | cons a t => simp [Forest.app,Forest.labels,Forest.labels_app t w,List.append_assoc]
termination_by structural v

@[simp] theorem Forest.leaves_app (v w : Forest) :
    (v.app w).leaves=v.leaves++w.leaves := by
  cases v with
  | nil => simp [Forest.app,Forest.leaves]
  | cons a t => simp [Forest.app,Forest.leaves,Forest.leaves_app t w,List.append_assoc]
termination_by structural v

mutual
  theorem Tree.shift_labels (f : Tree) :
      f.shift.labels=f.labels.map Nat.succ := by
    cases f with
    | node x v => simp [Tree.shift,Tree.labels,Forest.shift_labels v]
  theorem Forest.shift_labels (v : Forest) :
      v.shift.labels=v.labels.map Nat.succ := by
    cases v with
    | nil => rfl
    | cons a t => simp [Forest.shift,Forest.labels,Tree.shift_labels a,Forest.shift_labels t]
end

mutual
  theorem Tree.shift_leaves (f : Tree) :
      f.shift.leaves=f.leaves.map Nat.succ := by
    cases f with
    | node x v =>
      cases v with
      | nil => rfl
      | cons a t => simp [Tree.shift,Tree.leaves,Forest.shift,Tree.shift_leaves a,Forest.shift_leaves t]
  theorem Forest.shift_leaves (v : Forest) :
      v.shift.leaves=v.leaves.map Nat.succ := by
    cases v with
    | nil => rfl
    | cons a t => simp [Forest.shift,Forest.leaves,Tree.shift_leaves a,Forest.shift_leaves t]
end

def addLeaf (f : Forest) : Forest := .cons (.node 1 .nil) f.shift

/-- Wrap i-th root child and the c-1 following ones (zero-based). -/
def addInternal (f : Forest) (i c : Nat) : Forest :=
  let g:=f.shift
  (g.take i).app (.cons (.node 1 ((g.drop i).take c)) ((g.drop i).drop c))

theorem addInternal_len (f : Forest) (i c : Nat) (valid : i+c≤f.len) :
    (addInternal f i c).len=f.len-c+1 := by
  simp [addInternal,Forest.len,Nat.min_eq_left (show i≤f.len by omega)]
  omega

theorem addInternal_leaves (f : Forest) (i c : Nat)
    (valid : i+c≤f.len) (pos : 0<c) :
    (addInternal f i c).leaves=f.leaves.map Nat.succ := by
  let g:=f.shift
  let w := (g.drop i).take c
  have hl : w.len=c := by
    simp [w,g,Nat.min_eq_left (show c≤f.len-i by omega)]
  have hn : w≠.nil := by intro h; rw [h] at hl; simp [Forest.len] at hl; omega
  change ((g.take i).app (.cons (.node 1 w) ((g.drop i).drop c))).leaves = _
  have hm : (Tree.node 1 w).leaves=w.leaves := by
    cases he : w with
    | nil => exact False.elim (hn he)
    | cons a t => rfl
  rw [Forest.leaves_app]
  simp only [Forest.leaves,hm]
  rw [← Forest.leaves_app,Forest.take_drop,← Forest.leaves_app,Forest.take_drop]
  exact Forest.shift_leaves f

theorem addInternal_labels (f : Forest) (i c : Nat) :
    (addInternal f i c).labels.Perm (1 :: f.labels.map Nat.succ) := by
  let g := f.shift
  change ((g.take i).app (.cons (.node 1 ((g.drop i).take c)) ((g.drop i).drop c))).labels.Perm _
  simp only [Forest.labels_app,Forest.labels,Tree.labels,List.cons_append]
  have eq : ((g.take i).labels ++ ((g.drop i).take c).labels ++ ((g.drop i).drop c).labels) = g.labels := by
    rw [List.append_assoc,← Forest.labels_app,Forest.take_drop,
      ← Forest.labels_app,Forest.take_drop]
  -- Move the new first label in front of the preceding forest.
  have pm := List.perm_append_comm (l₁ := (g.take i).labels) (l₂ := [1])
  have h := pm.append_right (((g.drop i).take c).labels ++ ((g.drop i).drop c).labels)
  have h2 : ((g.take i).labels ++ 1 :: (((g.drop i).take c).labels ++ ((g.drop i).drop c).labels)).Perm
      (1 :: ((g.take i).labels ++ ((g.drop i).take c).labels ++ ((g.drop i).drop c).labels)) := by
    simp_all [List.append_assoc]
  rw [eq] at h2
  have hg : g.labels=f.labels.map Nat.succ := Forest.shift_labels f
  rwa [hg] at h2

def History.forest : {n k : Nat} → History n k → Forest
  | _,_,.empty => .nil
  | _,_,.leaf p => addLeaf (History.forest p)
  | _,_,@History.wrap _ k p a b _ _ => addInternal (History.forest p) (b-1-a) (k-b+1)

theorem history_forest_degree {n k : Nat} (t : History n k) :
    (History.forest t).len=k := by
  induction t with
  | empty => rfl
  | leaf p ih => simp [History.forest,addLeaf,Forest.len,ih]
  | @wrap n k p a b hab hb ih =>
    have hv : b-1-a+(k-b+1)≤(History.forest p).len := by rw [ih]; omega
    simp only [History.forest]
    rw [addInternal_len _ _ _ hv,ih]
    omega

theorem history_labels {n k : Nat} (t : History n k) :
    (History.forest t).labels.Perm ((List.range n).map Nat.succ) := by
  induction t with
  | empty => simp [History.forest,Forest.labels]
  | leaf p ih =>
    have hp := (ih.map Nat.succ).cons 1
    simpa [History.forest,addLeaf,Forest.labels,Tree.labels,Forest.shift_labels,
      List.range_succ_eq_map,List.map_map] using hp
  | @wrap n k p a b hab hb ih =>
    have step := addInternal_labels (History.forest p) (b-1-a) (k-b+1)
    simp only [History.forest]
    refine step.trans ?_
    have hp := (ih.map Nat.succ).cons 1
    simpa [List.range_succ_eq_map,List.map_map] using hp

theorem used_one_wrap (n : Nat) (e : Seq) (a b : Nat)
    (hab : a<b) (hb : b≤(zeros n e).length) :
    Used (n+1) (grow e (markFor n e a b)) 1 := by
  apply (used_one n e _).mpr
  have ha : a<(zeros n e).length := by omega
  obtain ⟨hr,hz⟩ := (mem_zeros n e _).mp (zeroAt_in n e a ha)
  exact ⟨_,hr,hz,(markFor_ordered n e a b a ha).mpr (Or.inl rfl)⟩

theorem used_one_leaf (n : Nat) (e : Seq) :
    ¬ Used (n+1) (grow e (fun _ => false)) 1 := by
  rw [used_one]
  simp

theorem history_leaf_set {n k : Nat} (t : History n k) (x : Nat) :
    x ∈ (History.forest t).leaves ↔ 0<x ∧ x≤n ∧ ¬Used n t.code x := by
  induction t generalizing x with
  | empty => simp [History.forest,Forest.leaves]; omega
  | @leaf n k p ih =>
    rw [show (History.forest (History.leaf p)).leaves =
      1 :: (History.forest p).leaves.map Nat.succ by
        simp [History.forest,addLeaf,Forest.leaves,Tree.leaves,Forest.shift_leaves]]
    cases x with
    | zero => simp
    | succ x =>
      cases x with
      | zero => simp [History.code,used_one_leaf]
      | succ x =>
        have hr : 0<x+1 := by omega
        have hz : x+1+1≠1 := by omega
        simp only [List.mem_cons,hz,false_or,List.mem_map,History.code]
        rw [used_shift n p.code _ (x+1) hr]
        constructor
        · rintro ⟨v,hv,he⟩
          have e : v=x+1 := by omega
          subst v
          obtain ⟨_,hm,hu⟩ := (ih (x+1)).mp hv
          exact ⟨by omega,by omega,hu⟩
        · rintro ⟨_,hm,hu⟩
          exact ⟨x+1,(ih _).mpr ⟨hr,by omega,hu⟩,rfl⟩
  | @wrap n k p a b hab hb ih =>
    have hv : b-1-a+(k-b+1)≤(History.forest p).len := by
      rw [history_forest_degree p]; omega
    have hpos : 0<k-b+1 := by omega
    rw [show (History.forest (History.wrap p a b hab hb)).leaves =
      (History.forest p).leaves.map Nat.succ from addInternal_leaves _ _ _ hv hpos]
    cases x with
    | zero => simp [List.mem_map]
    | succ x =>
      cases x with
      | zero =>
        have hu := used_one_wrap n p.code a b hab (by rwa [p.degree_code])
        simp only [History.code,List.mem_map,Nat.succ_eq_add_one]
        constructor
        · rintro ⟨v,hv,he⟩
          have ff := ((ih v).mp hv).1
          omega
        · rintro ⟨_,_,hno⟩
          exact False.elim (hno hu)
      | succ x =>
        have hr : 0<x+1 := by omega
        simp only [List.mem_map,History.code]
        rw [used_shift n p.code _ (x+1) hr]
        constructor
        · rintro ⟨v,hv,he⟩
          have e : v=x+1 := by omega
          subst v
          obtain ⟨_,hm,hu⟩ := (ih (x+1)).mp hv
          exact ⟨by omega,by omega,hu⟩
        · rintro ⟨_,hm,hu⟩
          exact ⟨x+1,(ih _).mpr ⟨hr,by omega,hu⟩,rfl⟩

theorem history_leaf_order {n k : Nat} (t : History n k) :
    List.Pairwise (fun x y : Nat => x<y) (History.forest t).leaves := by
  induction t with
  | empty => simp [History.forest,Forest.leaves]
  | leaf p ih =>
    simp only [History.forest,addLeaf,Forest.leaves,Tree.leaves,
      Forest.shift_leaves,List.singleton_append,List.pairwise_cons]
    constructor
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have hp := ((history_leaf_set p y).mp hy).1
      omega
    · exact List.pairwise_map.mpr (ih.imp fun h => by omega)
  | @wrap n k p a b hab hb ih =>
    have hv : b-1-a+(k-b+1)≤(History.forest p).len := by
      rw [history_forest_degree p]; omega
    have hpos : 0<k-b+1 := by omega
    simp only [History.forest, addInternal_leaves _ _ _ hv hpos]
    exact List.pairwise_map.mpr (ih.imp fun h => by omega)

mutual
  def Tree.increases : Tree → Prop
  | .node x f => (∀ y ∈ f.labels, x<y) ∧ f.increases
  def Forest.increases : Forest → Prop
  | .nil => True
  | .cons a f => a.increases ∧ f.increases
end

mutual
  theorem Tree.shift_increases (f : Tree) (h : f.increases) : f.shift.increases := by
    cases f with
    | node x v =>
      simp only [Tree.increases,Tree.shift,Forest.shift_labels] at *
      refine ⟨?_,Forest.shift_increases v h.2⟩
      intro y hy
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
      have hh := h.1 a ha
      omega
  theorem Forest.shift_increases (v : Forest) (h : v.increases) : v.shift.increases := by
    cases v with
    | nil => trivial
    | cons a t =>
      exact ⟨Tree.shift_increases a h.1, Forest.shift_increases t h.2⟩
end

theorem Forest.app_increases (v w : Forest)
    (hv : v.increases) (hw : w.increases) : (v.app w).increases := by
  cases v with
  | nil => exact hw
  | cons a t => exact ⟨hv.1,Forest.app_increases t w hv.2 hw⟩
termination_by structural v

theorem Forest.take_increases (i : Nat) (f : Forest) (h : f.increases) :
    (f.take i).increases := by
  cases i with
  | zero => trivial
  | succ i =>
    cases f with
    | nil => trivial
    | cons a t => exact ⟨h.1,Forest.take_increases i t h.2⟩
termination_by structural f

theorem Forest.drop_increases (i : Nat) (f : Forest) (h : f.increases) :
    (f.drop i).increases := by
  cases i with
  | zero => exact h
  | succ i =>
    cases f with
    | nil => trivial
    | cons a t => exact Forest.drop_increases i t h.2
termination_by structural f

theorem growInternal_increases (f : Forest) (i c : Nat) (hs : f.increases)
    (labels : ∀ x∈f.labels, 0<x) : (addInternal f i c).increases := by
  let g:=f.shift
  have hg : g.increases := Forest.shift_increases f hs
  have spl : ∀ y∈((g.drop i).take c).labels, y∈g.labels := by
    intro y h
    rw [← Forest.take_drop i g,Forest.labels_app]
    apply List.mem_append.mpr
    right
    rw [← Forest.take_drop c (g.drop i),Forest.labels_app]
    exact List.mem_append.mpr (Or.inl h)
  unfold addInternal
  exact Forest.app_increases _ _ (Forest.take_increases i g hg)
    ⟨⟨fun y hy => by
       have hh := spl y hy
       change y∈f.shift.labels at hh
       rw [Forest.shift_labels] at hh
       obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hh
       have hpos := labels x hx
       omega,
     Forest.take_increases c (g.drop i) (Forest.drop_increases i g hg)⟩,
     Forest.drop_increases c (g.drop i) (Forest.drop_increases i g hg)⟩

theorem history_increases {n k : Nat} (t : History n k) :
    (History.forest t).increases := by
  induction t with
  | empty => trivial
  | leaf p ih =>
    exact ⟨⟨by simp [Forest.labels], trivial⟩, Forest.shift_increases _ ih⟩
  | wrap p a b ha hb ih =>
    apply growInternal_increases _ _ _ ih
    intro x hx
    have h := (history_labels p).mem_iff.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    omega

def Forest.roots : Forest → List Nat
  | .nil => []
  | .cons (.node x _) t => x :: t.roots

theorem Forest.one_at_root (f : Forest) (h : f.increases)
    (pos : ∀ x∈f.labels,0<x) (mem : 1∈f.labels) : 1∈f.roots := by
  cases f with
  | nil => simp [Forest.labels] at mem
  | cons a t =>
    cases a with
    | node x children =>
      simp only [Forest.labels,Tree.labels,List.cons_append,List.mem_cons] at mem
      simp only [Forest.roots,List.mem_cons]
      rcases mem with eq | mem
      · exact Or.inl eq
      · rcases List.mem_append.mp mem with hm | ht
        · have inx : x ∈ (Forest.cons (.node x children) t).labels := by simp [Forest.labels,Tree.labels]
          have hx := pos x inx
          have h1 := h.1.1 1 hm
          omega
        · right
          exact Forest.one_at_root t h.2
            (fun a ha => pos a (by simp [Forest.labels,Tree.labels,ha])) ht
termination_by structural f

theorem history_one_root {n k : Nat} (t : History n k) (hn : 0<n) :
    1∈(History.forest t).roots := by
  apply Forest.one_at_root _ (history_increases t)
  · intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ((history_labels t).mem_iff.mp hx)
    omega
  · exact (history_labels t).mem_iff.mpr
      (List.mem_map.mpr ⟨0,List.mem_range.mpr hn,rfl⟩)

mutual
  theorem Tree.top_leaf (t : Tree) (h : t.increases) (n : Nat)
      (bound : ∀ x∈t.labels, x≤n) (mem : n∈t.labels) : n∈t.leaves := by
    cases t with
    | node x f =>
      simp only [Tree.labels,List.mem_cons] at mem
      rcases mem with he | hf
      · subst x
        cases f with
        | nil => simp [Tree.leaves]
        | cons a v =>
          cases a with
          | node y ys =>
            have hm : y∈(Forest.cons (.node y ys) v).labels := by
              simp [Forest.labels,Tree.labels]
            have hlt := h.1 y hm
            have hb := bound y (by simp [Tree.labels,hm])
            omega
      · have hfbound : ∀ x ∈ f.labels, x≤n := fun y hy => bound y (by simp [Tree.labels,hy])
        have he := Forest.top_leaf f h.2 n hfbound hf
        cases f <;> simp_all [Tree.leaves,Forest.leaves]
  theorem Forest.top_leaf (f : Forest) (h : f.increases) (n : Nat)
      (bound : ∀ x∈f.labels, x≤n) (mem : n∈f.labels) : n∈f.leaves := by
    cases f with
    | nil => simp [Forest.labels] at mem
    | cons a t =>
      simp only [Forest.labels] at mem
      rcases List.mem_append.mp mem with ha | ht
      · have hm := Tree.top_leaf a h.1 n
          (fun x hx => bound x (by simp [Forest.labels,hx])) ha
        exact List.mem_append.mpr (Or.inl hm)
      · have hm := Forest.top_leaf t h.2 n
          (fun x hx => bound x (by simp [Forest.labels,hx])) ht
        exact List.mem_append.mpr (Or.inr hm)
end

/-- An ordered Callan forest with implicit root 0. The nonroot labels
are exactly 1,...,n, parents precede descendants by label, and leaves read
strictly increasingly from left to right. -/
def IsCallan (n : Nat) (f : Forest) : Prop :=
  f.labels.Perm ((List.range n).map Nat.succ) ∧ f.increases ∧
    List.Pairwise (fun x y : Nat => x<y) f.leaves

theorem history_callan {n k : Nat} (t : History n k) :
    IsCallan n (History.forest t) :=
  ⟨history_labels t,history_increases t,history_leaf_order t⟩

theorem callan_largest_is_leaf {n : Nat} {f : Forest} (h : IsCallan n f) (hn : 0<n) :
    n∈f.leaves := by
  apply Forest.top_leaf f h.2.1 n
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (h.1.mem_iff.mp hx)
    have ht := List.mem_range.mp hj
    omega
  · exact h.1.mem_iff.mpr (List.mem_map.mpr
      ⟨n-1,List.mem_range.mpr (by omega),by omega⟩)

theorem callan_smallest_is_root_child {n : Nat} {f : Forest}
    (h : IsCallan n f) (hn : 0<n) : 1∈f.roots := by
  apply Forest.one_at_root f h.2.1
  · intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (h.1.mem_iff.mp hx)
    omega
  · exact h.1.mem_iff.mpr (List.mem_map.mpr ⟨0,List.mem_range.mpr hn,rfl⟩)

end PoweredCatalan.CallanGrowth
