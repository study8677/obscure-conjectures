import ThetaValidity

namespace PoweredCatalan.CallanGrowth

def expandedOne (u : Forest) : Forest :=
  .cons (.node 2 .nil) (u.relabel bumpAfterOne)

theorem bump_positive_strict (x y : Nat) (hx : 0<x) (h : x<y) :
    bumpAfterOne x < bumpAfterOne y := by
  have hy : y≠1 := by omega
  by_cases he : x=1 <;> simp [bumpAfterOne,he,hy] <;> omega

theorem normalized_two (n : Nat) :
    ((List.range (n+2)).map Nat.succ)=1::2::((List.range n).map (fun x => x+3)) := by
  rw [List.range_succ_eq_map (n:=n+1), List.map_cons,List.map_map,
      List.range_succ_eq_map (n:=n),List.map_cons,List.map_map]
  rfl

theorem bump_normalized (n : Nat) :
    (((List.range (n+1)).map Nat.succ).map bumpAfterOne) =
      1::((List.range n).map (fun x => x+3)) := by
  rw [List.range_succ_eq_map (n:=n)]
  simp only [List.map_cons,List.map_map]
  have h : (bumpAfterOne ∘ Nat.succ ∘ Nat.succ) = (fun x => x+3) := by
    funext x
    simp [Function.comp_def,bumpAfterOne]
  rw [show bumpAfterOne 1=1 from rfl]
  exact congrArg (List.cons 1) (congrArg (fun f : Nat → Nat => (List.range n).map f) h)

theorem internal_no_leaf_one {n : Nat} (L C R : Forest) (hc : C≠.nil)
    (h : IsCallan (n+1) (L.app (.cons (.node 1 C) R))) :
    1∉(L.app (.cons (.node 1 C) R)).leaves := by
  intro hh
  have hm : 1∈(L.app (C.app R)).leaves := by
    cases C with
    | nil => contradiction
    | cons a t => simpa [Forest.leaves,Tree.leaves,List.append_assoc] using hh
  have ht := contract_raw_min L C R h 1 (Forest.leaf_mem_labels _ _ hm)
  omega

theorem expanded_leaves {n : Nat} (u : Forest)
    (_h : IsCallan (n+1) u) (no : 1∉u.leaves) :
    (expandedOne u).leaves=2::(u.leaves.map Nat.succ) := by
  simp only [expandedOne,Forest.leaves,Tree.leaves,Forest.leaves_relabel,List.singleton_append]
  congr 1
  apply List.map_congr_left
  intro x hx
  have ne : x≠1 := fun e => no (e ▸ hx)
  simp [bumpAfterOne,ne]

theorem expanded_callan {n : Nat} (u : Forest)
    (h : IsCallan (n+1) u) (no : 1∉u.leaves) :
    IsCallan (n+2) (expandedOne u) := by
  refine ⟨?_,?_,?_⟩
  · rw [normalized_two]
    have hh := (h.1.map bumpAfterOne).cons 2
    rw [bump_normalized] at hh
    simpa [expandedOne,Forest.labels,Tree.labels,Forest.labels_relabel] using hh.trans (List.Perm.swap 1 2 _)
  · simp [expandedOne,Forest.increases,Tree.increases,Forest.labels]
    exact Forest.increases_relabel _ _ h.2.1
      (fun x hx y hy hlt => bump_positive_strict x y (labels_positive h x hx) hlt)
  · rw [expanded_leaves u h no, List.pairwise_cons,List.pairwise_map]
    refine ⟨?_,h.2.2.imp (fun hh => by omega)⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have hp := labels_positive h y (Forest.leaf_mem_labels _ _ hy)
    have hn : y≠1 := fun e => no (e ▸ hy)
    omega

theorem rotated_callan {n : Nat} (P : Forest) (X : Tree) (C : Forest) (Y : Tree) (R : Forest)
    (h : IsCallan (n+1) (rotateBefore P X C Y R)) :
    IsCallan (n+1) (rotateAfter P X C Y R) := by
  refine ⟨(rotate_labels P X C Y R).trans h.1,?_,?_⟩
  · have hpr := (Forest.increases_app_iff _ _).mp h.2.1
    have hChild := (Forest.increases_app_iff C (.cons Y .nil)).mp hpr.2.2.1.2
    have hX : ∀ a∈X.labels, 1<a := by
      intro a ha
      have he : IsCallan (n+1)
          ((P.app (.cons X .nil)).app (.cons (.node 1 (C.app (.cons Y .nil))) R)) := by
        simpa [Forest.app_assoc,Forest.app,rotateBefore] using h
      apply contract_raw_min _ _ _ he a
      simp [Forest.labels,ha]
    refine Forest.app_increases _ _ hpr.1 ⟨⟨?_,hpr.2.1,hChild.1⟩,hChild.2.1,hpr.2.2.2⟩
    intro x hx
    rcases List.mem_append.mp hx with ha | hc
    · exact hX x ha
    · exact hpr.2.2.1.1 x (by simp [hc])
  · rw [rotate_leaf_order]
    exact h.2.2

theorem expanded_len (u : Forest) : (expandedOne u).len=u.len+1 := by
  simp [expandedOne,Forest.len]

theorem expanded_shape {n : Nat} (u L C R : Forest)
    (hu : u=L.app (.cons (.node 1 C) R)) (hc : C≠.nil)
    (valid : IsCallan (n+1) u) :
    ∃ P X V Y S, expandedOne u=rotateBefore P X V Y S ∧
      1∉(P.app (.cons X .nil)).roots ∧ P.len=L.len ∧ V.len+1=C.len := by
  let A := Forest.cons (.node 2 .nil) (L.relabel bumpAfterOne)
  let B := C.relabel bumpAfterOne
  let S := R.relabel bumpAfterOne
  have aNon : A≠.nil := by simp [A]
  have bNon : B≠.nil := by
    intro he
    have hh : B.len=C.len := Forest.relabel_len _ _
    rw [he,Forest.len] at hh
    exact hc ((Forest.len_eq_zero C).mp hh.symm)
  obtain ⟨P,X,hP⟩ := popLast_exists A aNon
  obtain ⟨V,Y,hV⟩ := popLast_exists B bNon
  have eqP := popLast_sound A P X hP
  have eqV := popLast_sound B V Y hV
  have rawValid : IsCallan (n+1) (L.app (.cons (.node 1 C) R)) := hu ▸ valid
  have ha : 1∉A.roots := by
    intro hh
    have hm := Forest.roots_subset_labels A 1 hh
    have hh' : 1∈(L.relabel bumpAfterOne).labels := by
      simpa [A,Forest.labels,Tree.labels] using hm
    rw [Forest.labels_relabel] at hh'
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hh'
    have hz' := contract_raw_min L C R rawValid z (by simp [hz])
    simp [bumpAfterOne,show z≠1 by omega] at he
    omega
  refine ⟨P,X,V,Y,S,?_,?_,?_,?_⟩
  · have shape : expandedOne u=A.app (.cons (.node 1 B) S) := by
      rw [hu]
      simp [expandedOne,A,B,S,Forest.relabel,Tree.relabel,Forest.app,bumpAfterOne]
    rw [shape,eqP,eqV,Forest.app_assoc]
    rfl
  · rwa [← eqP]
  · have hlen := congrArg Forest.len eqP
    simp [A,Forest.len] at hlen
    omega
  · have hlen := congrArg Forest.len eqV
    simpa [B,Forest.len] using hlen.symm

theorem thetaRotate_local {n : Nat} (u L C R : Forest)
    (hu : u=L.app (.cons (.node 1 C) R)) (hc : C≠.nil)
    (valid : IsCallan (n+1) u) :
    IsCallan (n+2) (thetaRotate u) ∧
      (thetaRotate u).len=u.len+1 ∧
      (thetaRotate u).leaves=2::(u.leaves.map Nat.succ) ∧
      ¬FirstOne (thetaRotate u) := by
  obtain ⟨P,X,V,Y,S,hshape,hno,_,_⟩ := expanded_shape u L C R hu hc valid
  have hs : (Forest.cons (.node 2 .nil) (u.relabel bumpAfterOne))=rotateBefore P X V Y S := hshape
  have hr := thetaRotate_eq u P X V Y S hs hno
  have no : 1∉u.leaves := by
    rw [hu]
    exact internal_no_leaf_one _ _ _ hc (hu ▸ valid)
  have validE := expanded_callan u valid no
  have before := hshape ▸ validE
  have after := rotated_callan P X V Y S before
  have hl : (thetaRotate u).leaves=2::(u.leaves.map Nat.succ) := by
    rw [hr,rotate_leaf_order,←hshape,expanded_leaves u valid no]
  refine ⟨hr.symm ▸ after, ?_, hl, ?_⟩
  · rw [hr,rotate_degree,← hshape,expanded_len]
  · rintro ⟨A,he⟩
    have h1 : 1∈(thetaRotate u).leaves := by simp [he,Forest.leaves,Tree.leaves]
    rw [hl] at h1
    have impossible : 1∉(u.leaves.map Nat.succ) := by
      intro h
      obtain ⟨x,hx,hh⟩ := List.mem_map.mp h
      have hp := labels_positive valid x (Forest.leaf_mem_labels _ _ hx)
      omega
    simp [impossible] at h1

end PoweredCatalan.CallanGrowth
