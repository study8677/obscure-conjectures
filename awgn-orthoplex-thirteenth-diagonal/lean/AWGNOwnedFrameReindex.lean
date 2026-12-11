import AWGNOwnedGeometricProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (CoordinateIndependent)

theorem finite_row_owners_three_groups {n : Nat} (A B : Fin n→Bool) :
    ∃ (u v f : Nat) (p : Fin ((u+v)+f)→Fin n) (q : Fin n→Fin ((u+v)+f)),
      ((u+v)+f)=n ∧ (∀ i,q (p i)=i) ∧ (∀ i,p (q i)=i) ∧
      (∀ i,A (p (triA i))=true) ∧
      (∀ j,A (p (triB j))=false ∧ B (p (triB j))=true) ∧
      (∀ j,A (p (triF j))=false ∧ B (p (triF j))=false) := by
  classical
  let U := (List.finRange n).filter A
  let Rm := (List.finRange n).filter (fun i=> !A i)
  let V := Rm.filter B
  let F := Rm.filter (fun i=> !B i)
  let L := (U++V)++F
  have M : L.Perm (List.finRange n) := by
    have H := (List.filter_append_perm B Rm).append_left U
    have J := List.filter_append_perm A (List.finRange n)
    simpa only [L,List.append_assoc] using H.trans J
  have N : L.Nodup := M.symm.nodup (List.nodup_finRange n)
  let u := U.length
  let v := V.length
  let f := F.length
  have len : L.length=(u+v)+f := by simp only [L,u,v,f,List.length_append]
  let p := fun i : Fin ((u+v)+f)=>L.get (Fin.cast len.symm i)
  have sur (i : Fin n) : ∃ j,p j=i := by
    obtain ⟨k,hk⟩ := List.get_of_mem (M.symm.subset (List.mem_finRange i))
    exact ⟨Fin.cast len k,hk⟩
  let q := fun i=>Classical.choose (sur i)
  have hq i := Classical.choose_spec (sur i)
  have inj i j (e : p i=p j) : i=j := by
    have Q := nodup_list_get_inj N _ _ e
    exact Fin.ext (congrArg (fun k : Fin L.length=>k.val) Q)
  have eA i : p (triA i)=U.get i := by
    change ((U++V)++F)[i.val]'_=U[i.val]'i.isLt
    have Q : i.val<(U++V).length := by
      simp only [List.length_append]
      have H:=i.isLt
      change i.val<U.length at H
      omega
    exact (List.getElem_append_left (as:=U++V) (bs:=F) Q).trans
      (List.getElem_append_left (as:=U) (bs:=V) i.isLt)
  have eB j : p (triB j)=V.get j := by
    change ((U++V)++F)[u+j.val]'_=V[j.val]'j.isLt
    have Q : u+j.val<(U++V).length := by
      simp only [List.length_append]
      have J:=j.isLt
      change j.val<V.length at J
      dsimp [u]
      omega
    have F₁ := List.getElem_append_left (as:=U++V) (bs:=F) Q
      (h':=by rw [List.length_append]; omega)
    have F₂ := List.getElem_append_right (as:=U) (bs:=V) (i:=u+j.val) (by dsimp [u];omega) (h₂:=Q)
    exact F₁.trans (by simpa only [u,Nat.add_sub_cancel_left] using F₂)
  have eF j : p (triF j)=F.get j := by
    change ((U++V)++F)[u+v+j.val]'_=F[j.val]'j.isLt
    have H := j.isLt
    have F₁ := List.getElem_append_right (as:=U++V) (bs:=F) (i:=u+v+j.val)
      (by simp only [u,v,List.length_append];omega)
      (h₂:=by simp only [u,v,List.length_append]; change j.val<F.length at H; omega)
    refine F₁.trans ?_
    congr 1
    simp only [u,v,List.length_append]
    omega
  have notA i (hi : i∈Rm) : A i=false := by
    simpa only [Bool.not_eq_true'] using (List.mem_filter.mp hi).2
  refine ⟨u,v,f,p,q,len.symm.trans (M.length_eq.trans List.length_finRange),
    fun i=>inj _ _ (hq (p i)),hq,?_,?_,?_⟩
  · intro i
    rw [eA]
    exact (List.mem_filter.mp (U.get_mem i)).2
  · intro j
    rw [eB]
    exact ⟨notA _ (List.mem_filter.mp (V.get_mem j)).1,(List.mem_filter.mp (V.get_mem j)).2⟩
  · intro j
    rw [eF]
    exact ⟨notA _ (List.mem_filter.mp (F.get_mem j)).1,
      by simpa only [Bool.not_eq_true'] using (List.mem_filter.mp (F.get_mem j)).2⟩

/-- Indexing a frame by any finite bijection leaves its residual unchanged
even when the two ordinal sizes are expressed differently. -/
theorem orthogonal_residual_reindex_size {u n d : Nat} (eq : u=n)
    (V : Fin n→Fin d→R) (p : Fin u→Fin n) (q : Fin n→Fin u)
    (hp : ∀ i,q (p i)=i) (hq : ∀ i,p (q i)=i)
    (ind : CoordinateIndependent V) :
    ∃ h : CoordinateIndependent (fun i=>V (p i)),
      ∀ x,orthogonalResidual (fun i=>V (p i)) h x=orthogonalResidual V ind x := by
  subst n
  have h := coordinate_independent_reindex V p q hp hq ind
  exact ⟨h,fun x=>orthogonal_residual_reindex V p q hp hq ind h x⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
