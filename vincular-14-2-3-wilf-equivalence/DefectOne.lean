import DefectOneWeights

namespace VincularFrontier

def seedMatrix (k n p q : Nat) : Nat :=
  (wholeCuts (seedDesc k n)).count (p,q)

theorem row_first_axis (b : List Nat) (v : PositiveBlocks b) (q : Nat) :
    (0,q)∈rowCuts b ↔ q=b.length := by
  cases b with
  | nil =>
    simp [rowCuts,retainedCuts,retainedCutsAux]
  | cons a t =>
    unfold rowCuts retainedCuts
    simp only [retainedCutsAux,List.map_append,List.map_map,List.mem_append,List.mem_map]
    have ap := v a List.mem_cons_self
    constructor
    · rintro (⟨j,_,he⟩|⟨⟨r,s⟩,hr,he⟩)
      · have e := (Prod.mk.inj he).2
        exact e.symm
      · have R : 1≤r := by
          rw [cuts_by_offsets] at hr
          obtain ⟨j,_,e⟩ := List.mem_map.mp hr
          have h := (Prod.mk.inj e).1
          omega
        have e := (Prod.mk.inj he).1
        omega
    · intro h
      exact Or.inl ⟨0,List.mem_range.mpr ap,Prod.ext (by simp) (by simpa using h.symm)⟩

theorem row_last_axis_aux (i : Nat) (b : List Nat) (p : Nat) :
    (p,[])∈retainedCutsAux i b ↔ p=i+b.length := by
  induction b generalizing i with
  | nil => simp [retainedCutsAux]
  | cons a t ih =>
    simp only [retainedCutsAux,List.mem_append,List.mem_map]
    constructor
    · rintro (⟨j,_,e⟩|hr)
      · cases (Prod.mk.inj e).2
      · have c := (ih (i+1)).mp hr
        simp only [List.length_cons]
        omega
    · intro h
      refine Or.inr ((ih (i+1)).mpr ?_)
      simp only [List.length_cons] at h
      omega

theorem row_last_axis (b : List Nat) (q : Nat) :
    (q,0)∈rowCuts b ↔ q=b.length := by
  unfold rowCuts retainedCuts
  constructor
  · rintro m
    obtain ⟨⟨p,s⟩,h,eq⟩ := List.mem_map.mp m
    have E := Prod.mk.inj eq
    have sk : s=[] := List.length_eq_zero_iff.mp E.2
    have ep : p=q := E.1
    subst s; subst p
    simpa only [Nat.zero_add] using (row_last_axis_aux 0 b q).mp h
  · intro h
    exact List.mem_map.mpr ⟨(q,[]),(row_last_axis_aux 0 b q).mpr (by omega),rfl⟩

theorem seedMatrix_axes (k n q : Nat) : seedMatrix k n 0 q=seedMatrix k n q 0 := by
  unfold seedMatrix wholeCuts
  rw [List.count_flatMap,List.count_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  have v := (seedDesc_valid k n b hb).1
  simp only [Function.comp_apply]
  unfold retainedCuts
  rw [List.Nodup.count (cut_pairs_nodup 0 b),List.Nodup.count (cut_pairs_nodup 0 b)]
  have eq : (0,q)∈(retainedCutsAux 0 b).map (fun p=>(p.1,p.2.length)) ↔
      (q,0)∈(retainedCutsAux 0 b).map (fun p=>(p.1,p.2.length)) :=
    (row_first_axis b v q).trans (row_last_axis b q).symm
  by_cases h : (0,q)∈(retainedCutsAux 0 b).map (fun p=>(p.1,p.2.length))
  · rw [ite_eq_left h,ite_eq_left (eq.mp h)]
  · rw [ite_eq_right h,ite_eq_right (fun g=>h (eq.mpr g))]

theorem seedMatrix_step (k n p q : Nat) (hp : 0<p) (hq : 0<q) (mass : p+q=k+n) :
    seedMatrix k (n+1) p q =
      seedMatrix k n p (q-1)+seedMatrix k n (p-1) q+
      boundary k (p+1) (q-1)+boundary k p q+(boundary k (p-1) (q+1)-1) := by
  have top1 : seedMatrix k n (p+1) (q-1)=boundary k (p+1) (q-1) := by
    rw [seedMatrix,count_wholeCuts_on_boundary _ _ _ _ (by omega),diagonalSum_eq_boundary]
  have top2 : seedMatrix k n p q=boundary k p q := by
    rw [seedMatrix,count_wholeCuts_on_boundary _ _ _ _ mass,diagonalSum_eq_boundary]
  have ec := seed_excess_formula k n (p-1) q hq (by omega)
  rw [←top1,←top2,←ec]
  unfold seedMatrix wholeCuts
  rw [seedDesc,List.flatMap_assoc]
  repeat rw [List.count_flatMap]
  repeat rw [←sum_pointwise_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  have v := seedDesc_valid k n b hb
  exact row_transfer_defect_one (k+n) p q b v.1 v.2 hp hq mass

theorem seedMatrix_at_initial_lower (k p q : Nat) (h : p+q<k) :
    seedMatrix k 0 p q=0 := by
  unfold seedMatrix seedDesc wholeCuts
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,retainedCuts,cut_repeat_ones,List.map_map]
  apply List.count_eq_zero.mpr
  intro hr
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp hr
  have jk := List.mem_range.mp hj
  have e := Prod.mk.inj eq
  simp only [Nat.zero_add,List.length_replicate] at e
  omega

/-- All seeds and sizes, first inward diagonal of the actual weighted cut matrix. -/
theorem seed_cut_defect_one (k n p q : Nat) (h : p+q+1=k+n) :
    seedMatrix k n p q=seedMatrix k n q p := by
  induction n generalizing p q with
  | zero => rw [seedMatrix_at_initial_lower _ _ _ (by omega),seedMatrix_at_initial_lower _ _ _ (by omega)]
  | succ n ih =>
    by_cases p0 : p=0
    · subst p
      exact seedMatrix_axes _ _ _
    · by_cases q0 : q=0
      · subst q
        exact (seedMatrix_axes _ _ _).symm
      · have pv : 0<p := by omega
        have qv : 0<q := by omega
        have m : p+q=k+n := by omega
        rw [seedMatrix_step k n p q pv qv m,seedMatrix_step k n q p qv pv (by omega)]
        rw [ih p (q-1) (by omega),ih (p-1) q (by omega)]
        rw [boundary_symm k (q+1) (p-1),boundary_symm k (q-1) (p+1),boundary_symm k q p]
        have u := boundary_positive k (p+1) (q-1)
        have v := boundary_positive k (p-1) (q+1)
        omega


theorem seedMatrix_support (k n p q : Nat) (h : k+n<p+q) : seedMatrix k n p q=0 := by
  apply List.count_eq_zero.mpr
  intro hm
  rw [wholeCuts,List.mem_flatMap] at hm
  obtain ⟨b,hb,hr⟩ := hm
  change (p,q)∈rowCuts b at hr
  rw [rowCuts_offsets] at hr
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp hr
  have v := seedDesc_valid k n b hb
  have bound := offset_bound b v.1 j (Nat.le_of_lt_succ (List.mem_range.mp hj))
  have e := Prod.mk.inj eq
  omega

theorem previous_birth_bound (N z : Nat) (B : List (List Nat))
    (H : ∀ b∈B, PositiveBlocks b ∧ b.sum≤N) :
    ∀ k∈B.flatMap (seedLengths 0 z), k+z≤N+1 := by
  intro k hk
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hk
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp hm
  obtain ⟨q,w⟩ := List.mem_filter.mp hp
  have zle := (of_decide_eq_true w).2
  have info := H b hb
  have bound := retained_total_le _ _ _ info.1 q
  omega

theorem compositions_seed_zero (n : Nat) : compositions n=seedDesc 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [compositions,seedDesc,ih]

theorem bounded_truncate_seedPool (n z : Nat) :
    ∃ ks : List (Nat × Nat), (truncatePool z (compositions n)).Perm (seedPool ks) ∧
      ∀ p∈ks, p.1+p.2+z≤n := by
  induction n with
  | zero =>
    by_cases h : z=0
    · subst z
      refine ⟨[(0,0)],List.Perm.refl _,?_⟩
      intro p hp
      have e := List.mem_singleton.mp hp
      rw [e]
      exact Nat.le_refl _
    · refine ⟨[],?_,fun _ p=>False.elim (List.not_mem_nil p)⟩
      simp [seedPool,compositions,truncatePool,show ¬z≤0 by omega]
  | succ n ih =>
    obtain ⟨ks,he,bk⟩ := ih
    let new := ((compositions n).flatMap (seedLengths 0 z)).map (fun k=>(k,0))
    let ext := ks.map (fun p=>(p.1,p.2+1))
    refine ⟨ext++new,?_,?_⟩
    · unfold compositions
      apply (trim_children_pool z (compositions n)).trans
      rw [singleton_births_eq]
      change List.Perm _ (seedPool (ext++new))
      have ea : seedPool (ext++new) = seedPool ext++seedPool new := by simp only [seedPool,List.flatMap_append]
      rw [ea]
      change List.Perm _ (seedPool (ks.map (fun p=>(p.1,p.2+1)))++seedPool new)
      rw [←seedPool_step]
      exact (he.flatMap_right _).append_right _
    · intro r hr
      rcases List.mem_append.mp hr with a|b
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp a
        have h := bk _ hp
        change p.1+(p.2+1)+z≤n+1
        omega
      · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp b
        have e := previous_birth_bound n z (compositions n)
          (fun b hb=>by rw [compositions_seed_zero] at hb; simpa using seedDesc_valid 0 n b hb) k hk
        simpa using e

theorem jointCuts_two_outer_diagonals (n t p q : Nat) (h : n≤p+q+t+1) :
    (jointCuts t (compositions n)).count (p,q)=(jointCuts t (compositions n)).count (q,p) := by
  obtain ⟨ks,pp,bk⟩ := bounded_truncate_seedPool n t
  rw [←jointCuts_is_whole_of_trim]
  have P : (wholeCuts (truncatePool t (compositions n))).Perm (wholeCuts (seedPool ks)) :=
    pp.flatMap_right _
  rw [P.count_eq,P.count_eq]
  unfold wholeCuts seedPool
  rw [List.flatMap_assoc,List.count_flatMap,List.count_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have bound := bk a ha
  rcases a with ⟨k,d⟩
  change k+d+t≤n at bound
  change seedMatrix k d p q=seedMatrix k d q p
  by_cases e : k+d<p+q
  · rw [seedMatrix_support _ _ _ _ e,seedMatrix_support _ _ _ _ (by omega)]
  · rcases (show p+q=k+d ∨ p+q+1=k+d from by omega) with e|e
    · exact seed_cut_top_diagonal k d p q e
    · exact seed_cut_defect_one k d p q e

end VincularFrontier
