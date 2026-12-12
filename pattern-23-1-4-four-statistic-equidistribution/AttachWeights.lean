import RightRecordSplit

namespace PoweredCatalan.CallanGrowth
open PoweredCatalan.RightRecords

def intrinsic : Forest → Nat
  | .nil => 0
  | .cons a u => (Forest.cons a u).score none+1

def rooted (f : Forest) : Tree := .node 0 f

theorem rooted_score (f : Forest) : (rooted f).score none=intrinsic f := by
  cases f with
  | nil => simp [rooted,intrinsic,Tree.score,Forest.score,Forest.len,markHead]
  | cons a u =>
    simp only [rooted,Tree.score,intrinsic,Forest.len]
    have e : markHead (u.len+1) 0 none=1 := by
      by_cases h : u.len=0
      · simp [markHead,h]
      · simp only [markHead,show 2≤u.len+1 by omega,ite_true]
    rw [e,Nat.add_comm]

theorem rooted_marks (f : Forest) :
    (rooted f).unaryFirst.map Nat.succ =
      if f.len=1 then 1::f.unaryFirst.map Nat.succ else f.unaryFirst.map Nat.succ := by
  cases f with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b w => simp [rooted,Tree.unaryFirst,Forest.unaryFirst,Forest.len]

theorem label_bounds {n : Nat} {f : Forest} (h : IsCallan n f) :
    ∀ i∈f.labels, 0<i ∧ i≤n := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (h.1.mem_iff.mp hi)
  have jn := List.mem_range.mp hj
  omega

theorem callan_nonempty_of_size {n : Nat} {f : Forest} (h : IsCallan n f) (hn : 0<n) :
    f≠.nil := by
  intro em
  subst f
  have g := callan_largest_is_leaf h hn
  simp [Forest.leaves] at g

mutual
  theorem Tree.lastLeaf_of_max (a : Tree)
      (ord : a.leaves.Pairwise (·<·)) (m : Nat) (hm : m∈a.leaves)
      (top : ∀ x∈a.leaves,x≤m) : a.lastLeaf=m := by
    cases a with
    | node x C =>
      cases C with
      | nil => simpa [Tree.leaves,Tree.lastLeaf,Forest.after] using (List.mem_singleton.mp (show m∈[x] from hm)).symm
      | cons a u =>
        simp only [Tree.leaves] at ord hm top
        simp only [Tree.lastLeaf]
        rw [Forest.after_mem_max (.cons a u) (by intro e; cases e) none ord m hm top]
        rfl
  theorem Forest.after_mem_max (f : Forest) (nf : f≠.nil) (prev : Option Nat)
      (ord : f.leaves.Pairwise (·<·)) (m : Nat) (hm : m∈f.leaves)
      (top : ∀ x∈f.leaves,x≤m) : f.after prev=some m := by
    cases f with
    | nil => contradiction
    | cons a u =>
      simp only [Forest.after]
      cases u with
      | nil =>
        simp only [Forest.leaves,List.append_nil] at ord hm top
        rw [Tree.lastLeaf_of_max a ord m hm top]
        rfl
      | cons b t =>
        have p := List.pairwise_append.mp (show (a.leaves++(Forest.cons b t).leaves).Pairwise (·<·) from ord)
        apply Forest.after_mem_max (.cons b t) (by intro e; cases e) _ p.2.1
        · rcases List.mem_append.mp hm with h|h
          · have q := p.2.2 m h b.lastLeaf (by simp [Forest.leaves,Tree.lastLeaf_mem])
            have e := top b.lastLeaf (by simp [Forest.leaves,Tree.lastLeaf_mem])
            omega
          · exact h
        · exact fun x hx=>top x (List.mem_append.mpr (Or.inr hx))
end

theorem upper_score (R : List Nat) (U : Forest) (v : IsCallan R.length U)
    (nd : R.Nodup) (pos : ∀ x∈R,1<x) :
    (upperForest R U).score none=U.score none :=
  Forest.score_relabel U (liftUpper R) none (by
    simpa only [IncludesBefore,Option.toList_none,List.nil_append] using
      fun a ha b hb=>liftUpper_order R nd pos a b (label_bounds v a ha) (label_bounds v b hb))

theorem after_upper_top (R : List Nat) (U : Forest) (v : IsCallan R.length U)
    (nd : R.Nodup) (pos : ∀ x∈R,1<x) (z : Nat) (hz : z∈R) (top : ∀ x∈R,x≤z) :
    (upperForest R U).after none=some (z-1) := by
  have ne : 0<R.length := by cases R <;> simp_all
  have N : U≠.nil := callan_nonempty_of_size v ne
  have hb : valueAt R (R.length-1)=z := by
    have hzr : rankOf R z = R.length := by
      have rg := rankOf_range R z hz
      by_cases eq : rankOf R z=R.length
      · exact eq
      · have a : rankOf R z<R.length := by omega
        have b := valueAt_mem R (rankOf R z) a
        have rv : rankOf R (valueAt R (rankOf R z))=rankOf R z+1 := by
          rw [valueAt_eq_get R _ a,rank_eq_position R nd]
        have c := (rank_lt R z _ hz b).mp (by omega)
        have d := top _ b
        omega
    rw [←hzr,valueAt_rank R z hz]
  have lmax : (z-1) ∈ (upperForest R U).leaves := by
    rw [upperForest,Forest.leaves_relabel]
    apply List.mem_map.mpr
    exact ⟨R.length,callan_largest_is_leaf v ne,by simp [liftUpper,hb]⟩
  apply Forest.after_mem_max _ (fun e=>N (by cases U <;> simp_all [upperForest,Forest.relabel])) _
    (upper_leaf_order R U v nd pos) _ lmax
  intro x hx
  have hl := Forest.leaf_mem_labels _ _ hx
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ((upper_labels R U v).mem_iff.mp hl)
  have hh := top r hr
  omega


theorem intrinsic_nonempty (f : Forest) (h : f≠.nil) :
    intrinsic f=f.score none+1 := by cases f <;> simp_all [intrinsic]

mutual
  theorem Tree.unaryFirst_mem_labels (t : Tree) (x : Nat) (h : x∈t.unaryFirst) : x∈t.labels := by
    cases t with
    | node y c =>
      cases c with
      | nil => simp [Tree.unaryFirst] at h
      | cons a t =>
        cases t with
        | nil =>
          rcases List.mem_cons.mp h with hy|ha
          · simp [Tree.labels,hy]
          · have h := Tree.unaryFirst_mem_labels a x ha
            simp [Tree.labels,Forest.labels,h]
        | cons b w =>
          have h := Tree.unaryFirst_mem_labels a x h
          simp [Tree.labels,Forest.labels,h]
  theorem Forest.unaryFirst_mem_labels (f : Forest) (x : Nat) (h : x∈f.unaryFirst) : x∈f.labels := by
    cases f with
    | nil => simp [Forest.unaryFirst] at h
    | cons a t =>
      have hl := Tree.unaryFirst_mem_labels a x h
      simp [Forest.labels,hl]
end

theorem Tree.unaryFirst_has_larger (t : Tree) (x : Nat) (hx : x∈t.unaryFirst)
    (ht : t.increases) : ∃ y∈t.labels,x<y := by
  cases t with
  | node m c =>
    cases c with
    | nil => simp [Tree.unaryFirst] at hx
    | cons a t =>
      cases t with
      | nil =>
        rcases List.mem_cons.mp hx with e|e
        · cases a with
          | node y c => exact ⟨y,by simp [Tree.labels,Forest.labels],e ▸ ht.1 y (by simp [Forest.labels,Tree.labels])⟩
        · obtain ⟨y,hy,gt⟩ := Tree.unaryFirst_has_larger a x e ht.2.1
          exact ⟨y,by simp [Tree.labels,Forest.labels,hy],gt⟩
      | cons b t =>
        obtain ⟨y,hy,gt⟩ := Tree.unaryFirst_has_larger a x hx ht.2.1
        exact ⟨y,by simp [Tree.labels,Forest.labels,hy],gt⟩
termination_by structural t

theorem root_unary_range {n : Nat} {f : Forest} (v : IsCallan n f) :
    ∀ x∈(rooted f).unaryFirst,x<n := by
  intro x h
  have hI : (rooted f).increases := by
    exact ⟨labels_positive v,v.2.1⟩
  have hl : x∈(rooted f).labels := Tree.unaryFirst_mem_labels _ _ h
  have xu : x≤n := by
    rcases List.mem_cons.mp hl with e|e
    · omega
    · exact (label_bounds v _ e).2
  obtain ⟨y,hy,xy⟩ := Tree.unaryFirst_has_larger _ x h hI
  rcases List.mem_cons.mp hy with e|e
  · omega
  · have q := (label_bounds v _ e).2
    omega

theorem last_occ_score (L : List Nat) (n : Nat) (V : Forest) (v : IsCallan L.length V)
    (nd : L.Nodup) (pos : ∀ x∈L,1<x ∧ x≤n) (z : Nat) (out : z∉L)
    (zp : 1<z) :
    intrinsic V = (lastTree L n V).score (some (z-1)) +
      (((rooted V).unaryFirst.map Nat.succ).filter
        (fun x=>decide (x≤L.countP (fun y=>decide (y<z))))).length := by
  have e : lastTree L n V=(rooted V).relabel (liftLeft L n) := rfl
  have ord : ∀ x∈(rooted V).labels, ∀ y∈(rooted V).labels, liftLeft L n x<liftLeft L n y ↔ x<y := by
    have b : ∀ x∈(rooted V).labels,x≤L.length := by
      intro x hx
      rcases List.mem_cons.mp hx with ex|ex
      · omega
      · exact (label_bounds v x ex).2
    exact fun x hx y hy=>liftLeft_order L nd pos x y (b x hx) (b y hy)
  have r : (lastTree L n V).score none=intrinsic V := by
    rw [e,← rooted_score]
    exact Tree.score_relabel (rooted V) (liftLeft L n) none (by simpa [IncludesBefore] using ord)
  rw [←r,Tree.threshold_split _ (z-1),e,Tree.unaryFirst_relabel,suppressed,List.countP_eq_length_filter,
    List.filter_map,List.filter_map,List.length_map,List.length_map]
  congr 1
  apply congrArg List.length
  apply List.filter_congr
  intro x hx
  have xlt := root_unary_range v x hx
  have hxL := valueAt_mem L x xlt
  have rank : rankOf L (valueAt L x)=x+1 := by rw [valueAt_eq_get L _ xlt,rank_eq_position L nd]
  have dom := sorted_rank_cut L z (valueAt L x) hxL
  rw [rank] at dom
  have nx : valueAt L x≠z := fun h=>out (h ▸ hxL)
  have px := (pos _ hxL).1
  apply Bool.eq_iff_iff.mpr
  change (decide (liftLeft L n x≤z-1)=true) ↔ (decide (x+1≤L.countP (fun y=>decide (y<z))))=true
  simp only [liftLeft,show x≠L.length by omega,ite_false,decide_eq_true_eq]
  omega

theorem intrinsic_assembly (L R : List Nat) (n z : Nat) (U V : Forest)
    (vu : IsCallan R.length U) (vv : IsCallan L.length V)
    (ndL : L.Nodup) (ndR : R.Nodup) (posL : ∀ x∈L,1<x ∧ x≤n)
    (posR : ∀ x∈R,1<x) (hz : z∈R) (top : ∀ x∈R,x≤z) (out : z∉L) :
    intrinsic (sourceAttach L n (upperForest R U) V) =
      intrinsic U + (intrinsic V - (((rooted V).unaryFirst.map Nat.succ).filter
        (fun x=>decide (x≤L.countP (fun y=>decide (y<z))))).length) := by
  have nr : 0<R.length := by cases R <;> simp_all
  have un := callan_nonempty_of_size vu nr
  have nz : sourceAttach L n (upperForest R U) V≠.nil := by
    rw [sourceAttach_eq _ _ _ _ vv]
    cases upperForest R U <;> simp [Forest.app]
  rw [intrinsic_nonempty _ nz, intrinsic_nonempty _ un,sourceAttach_eq _ _ _ _ vv,
    Forest.score_app,upper_score R U vu ndR posR,after_upper_top R U vu ndR posR z hz top]
  simp only [Forest.score,Nat.add_zero]
  have h := last_occ_score L n V vv ndL posL z out (posR z hz)
  omega

end PoweredCatalan.CallanGrowth
