import AttachWeights

namespace PoweredCatalan.CallanGrowth
open PoweredCatalan.SwitchWords PoweredCatalan.RightRecords

theorem count_left_below_leaf (L : List Nat) (z : Nat) (V : Forest)
    (leaf : V.leaves.Perm (((ascentTops (standard L)).map (fun x=>x-1))++[L.length]))
    (cross : ∀ x∈ascentTops L,z<x) :
    ∀ x∈V.leaves, L.countP (fun y=>decide (y<z))≤x := by
  intro x hx
  have e := leaf.mem_iff.mp hx
  rw [ascentTops_standard,List.map_map] at e
  rcases List.mem_append.mp e with h|h
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    have aL := ascentTops_mem _ _ ha
    have c := cross _ ha
    have hr := sorted_rank_cut L z a aL
    have hn : ¬a<z := by omega
    have hh : ¬rankOf L a≤L.countP (fun y=>decide (y<z)) := fun e=>hn (hr.mpr e)
    simp only [Function.comp_apply]
    omega
  · simp only [List.mem_singleton] at h
    subst x
    exact List.countP_le_length

theorem Tree.leaves_nonempty_local (a : Tree) : a.leaves≠[] := by
  cases a with
  | node x c =>
    cases c with
    | nil => simp [Tree.leaves]
    | cons b t =>
      simp only [Tree.leaves]
      intro h
      exact Tree.leaves_nonempty_local b (List.append_eq_nil_iff.mp h).1
termination_by structural a

theorem Forest.leaves_nonempty_local (f : Forest) (nf : f≠.nil) : f.leaves≠[] := by
  cases f with
  | nil => contradiction
  | cons a t =>
    intro h
    exact a.leaves_nonempty_local (List.append_eq_nil_iff.mp h).1

theorem head_append_local {A : Type} (L R : List A) (h : L≠[]) :
    (L++R).head?=L.head? := by cases L <;> simp_all

theorem headD_mem_local {A : Type} (l : List A) (a : A) (ne : l≠[]) :
    l.headD a∈l := by
  cases l with
  | nil => contradiction
  | cons b t => exact List.mem_cons_self ..

theorem Tree.firstLeaf_strict (a : Tree) (inc : a.increases) (x : Nat)
    (hx : x∈a.unaryFirst) :
    x<a.leaves.headD 0 := by
  cases a with
  | node y c =>
    cases c with
    | nil => simp [Tree.unaryFirst] at hx
    | cons b t =>
      cases t with
      | nil =>
        rw [show (Tree.node y (.cons b .nil)).leaves=b.leaves by simp [Tree.leaves,Forest.leaves]]
        rcases List.mem_cons.mp hx with eq|h
        · rw [eq]
          apply inc.1 _
          have hn : b.leaves≠[] := b.leaves_nonempty_local
          have hh := headD_mem_local b.leaves 0 hn
          have h := Tree.leaf_mem_labels _ _ hh
          exact List.mem_append_left _ h
        · exact Tree.firstLeaf_strict b inc.2.1 x h
      | cons d t =>
        have hh : (b.leaves ++ (Forest.cons d t).leaves).headD 0=b.leaves.headD 0 := by
          cases e : b.leaves with
          | nil => exact False.elim (b.leaves_nonempty_local e)
          | cons z w => rfl
        change x<(b.leaves++(Forest.cons d t).leaves).headD 0
        rw [hh]
        exact Tree.firstLeaf_strict b inc.2.1 x hx
termination_by structural a

theorem Forest.firstLeaf_strict (f : Forest) (inc : f.increases) (x : Nat)
    (hx : x∈f.unaryFirst) :
    x<f.leaves.headD 0 := by
  cases f with
  | nil => simp [Forest.unaryFirst] at hx
  | cons a t =>
    have eq : (a.leaves++t.leaves).headD 0=a.leaves.headD 0 := by
      cases e : a.leaves with
      | nil => exact False.elim (a.leaves_nonempty_local e)
      | cons z w => rfl
    simpa only [Forest.leaves,eq] using Tree.firstLeaf_strict a inc.1 x hx

theorem targetSignature_full {n : Nat} (f : Forest) (v : IsCallan n f)
    (cutoff : Nat) (eq : f.leaves.headD 0=cutoff) :
    targetSignature cutoff f=(f.score none,f.unaryFirst) := by
  simp only [targetSignature,output,readState,lowMarks,Nat.add_zero]
  congr 1
  rw [show (fun x : Nat=>x)=id from rfl,List.map_id]
  apply List.filter_eq_self.mpr
  intro i hi
  have h := f.firstLeaf_strict v.2.1 i hi
  exact decide_eq_true (eq ▸ h)

theorem cutoff_least_unique (xs : List Nat) (nd : xs.Pairwise (·<·))
    (c : Nat) (hc : c∈xs) (lo : ∀ x∈xs,c≤x) :
    xs.headD 0=c := by
  cases xs with
  | nil => contradiction
  | cons x w =>
    simp only [List.headD_cons]
    rcases List.mem_cons.mp hc with e|e
    · exact e.symm
    · have z := (List.pairwise_cons.mp nd).1 c e
      have h := lo x (by simp)
      omega

theorem theta_leaf_cut_le {n : Nat} {f : Forest} (v : IsCallan (n+1) f) :
    (theta (n+1) f).leaves.headD 0≤f.leaves.headD 0+1 := by
  have q := theta_leaf_set (n+1) f v
  simp only [Nat.succ_ne_zero,ite_false] at q
  have hv := (theta_structure _ _ v).1
  have nn := Forest.leaves_nonempty_local f (callan_nonempty_of_size v (by omega))
  have nn' := Forest.leaves_nonempty_local _ (callan_nonempty_of_size hv (by omega))
  have low : ∀ x∈(theta (n+1) f).leaves,(theta (n+1) f).leaves.headD 0≤x := by
    cases e : (theta (n+1) f).leaves with
    | nil => exact False.elim (nn' e)
    | cons a t =>
      intro x hx
      have po := hv.2.2
      rw [e] at po
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.mp po).1 _ hx)
  have mem := headD_mem_local f.leaves 0 nn
  by_cases e : f.leaves.headD 0=n+1
  · have p := callan_largest_is_leaf hv (by omega)
    have t := low _ p
    omega
  · have p : f.leaves.headD 0+1∈(theta (n+1) f).leaves := by
      apply q.mem_iff.mpr
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨mem,by exact bne_iff_ne.mpr e⟩,rfl⟩)
    exact low _ p


theorem sourceSignature_full (f : Forest) (cutoff : Nat) :
    sourceSignature cutoff f =
      (f.score none,((rooted f).unaryFirst.map Nat.succ).filter (fun x=>decide (x<cutoff))) := by
  rw [rooted_marks]
  by_cases h : 1<cutoff
  · rw [sourceSignature,ite_eq_left h]
    unfold outputRoot readState lowMarks
    by_cases k : f.len=1
    · simp only [k,ite_true,List.filter_cons,decide_eq_true h]
    · simp only [k,ite_false]
  · rw [sourceSignature,ite_eq_right h]
    suffices rem : ((f.unaryFirst.map Nat.succ).filter (fun x=>decide (x<cutoff)))=[] by
      by_cases k : f.len=1
      · simp only [k,ite_true,List.filter_cons,decide_eq_false h,Bool.false_eq_true,ite_false,rem]
      · simp only [k,ite_false,rem]
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    simp only [decide_eq_true_eq]
    omega

theorem attach_firstLeaf (L R : List Nat) (n : Nat) (U V : Forest)
    (vu : IsCallan R.length U) (vv : IsCallan L.length V) (hr : R≠[]) :
    (sourceAttach L n (upperForest R U) V).leaves.headD 0 =
      liftUpper R (U.leaves.headD 0) := by
  have rn : 0<R.length := by cases R <;> simp_all
  have non := Forest.leaves_nonempty_local U (callan_nonempty_of_size vu rn)
  rw [sourceAttach_eq _ _ _ _ vv,Forest.leaves_app,upperForest,Forest.leaves_relabel]
  cases h : U.leaves with
  | nil => contradiction
  | cons a t => rfl

theorem attach_rooted_marks (L R : List Nat) (n : Nat) (U V : Forest)
    (vu : IsCallan R.length U) (vv : IsCallan L.length V)
    (pos : ∀ x∈R,1<x) (hr : R≠[]) :
    ((rooted (sourceAttach L n (upperForest R U) V)).unaryFirst.map Nat.succ) =
      U.unaryFirst.map (fun j=>valueAt R (j-1)) := by
  have rn : 0<R.length := by cases R <;> simp_all
  have nt : U≠.nil := callan_nonempty_of_size vu rn
  have nu : upperForest R U≠.nil := fun e=>nt (by cases U <;> simp_all [upperForest,Forest.relabel])
  have len : 0<(upperForest R U).len := by
    cases e : upperForest R U with
    | nil => exact False.elim (nu e)
    | cons a t => simp [Forest.len]
  rw [rooted_marks,sourceAttach_eq _ _ _ _ vv]
  have no : ((upperForest R U).app (.cons (lastTree L n V) .nil)).len≠1 := by simp [Forest.len]; omega
  rw [ite_eq_right no,Forest.unaryFirst_app _ _ nu,upperForest,Forest.unaryFirst_relabel,List.map_map]
  apply List.map_congr_left
  intro x hx
  have h := label_bounds vu x (Forest.unaryFirst_mem_labels _ _ hx)
  have xs : x-1<R.length := by omega
  have pp := pos _ (valueAt_mem R _ xs)
  simp only [Function.comp_apply,liftUpper]
  omega

theorem attach_weak_marks (L R : List Nat) (n : Nat) (U V : Forest)
    (vu : IsCallan R.length U) (vv : IsCallan L.length V)
    (norm : R.Nodup) (pos : ∀ x∈R,1<x) (hr : R≠[]) :
    (marks (L++1::R)).filter
        (fun x=>decide (x≤(sourceAttach L n (upperForest R U) V).leaves.headD 0)) =
      (((marks (standard R)).filter (fun x=>decide (x<U.leaves.headD 0))).map
        (fun j=>valueAt R (j-1))) := by
  have rn : 0<R.length := by cases R <;> simp_all
  have hx := headD_mem_local U.leaves 0 (Forest.leaves_nonempty_local U (callan_nonempty_of_size vu rn))
  have hb := label_bounds vu _ (Forest.leaf_mem_labels _ _ hx)
  rw [attach_firstLeaf L R n U V vu vv hr]
  exact marks_right_small _ _ _ _ pos norm hb

end PoweredCatalan.CallanGrowth
