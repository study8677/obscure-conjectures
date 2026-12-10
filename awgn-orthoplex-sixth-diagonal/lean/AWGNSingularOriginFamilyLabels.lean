import AWGNActualFourHeavyTriangleSingletonLabels
import AWGNSixthAfterLargeShapeCensus

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent codeGram Walk OriginData IndexedRank VectorBlock ConnectedUnitBlock orthogBlocks)
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt div_mul_cancel)

theorem origin_family_block_labels {m d : Nat} {V : Fin m→Fin d→R}
    {L : List (VectorBlock R d)} (O : OriginData V L) (nd : O.flatten.Nodup) :
    ∃ x : (i : Fin L.length)→Fin (L.get i).count→Fin m,
      (∀ i j,V (x i j)=(L.get i).vector j) ∧
      (∀ i j,x i j∈O.flatten) ∧
      (∀ i j k,x i j=x i k→j=k) ∧
      (∀ i i',i≠i'→∀ j j',x i j≠x i' j') := by
  induction O with
  | nil =>
    exact ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
  | @cons B rest b bE O' ih =>
    have h : (List.ofFn b++O'.flatten).Nodup := nd
    obtain ⟨bN,tN,dis⟩ := List.nodup_append.mp h
    obtain ⟨x,xE,xM,xi,xd⟩ := ih tN
    let y : (i : Fin (B::rest).length)→Fin ((B::rest).get i).count→Fin m :=
      Fin.cases b (fun i=>x i)
    refine ⟨y,?_,?_,?_,?_⟩
    · intro i
      exact Fin.cases (fun j=>(bE j).symm) xE i
    · intro i
      refine Fin.cases ?_ (fun i j=>?_ ) i
      · intro j
        exact List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨j,rfl⟩))
      · exact List.mem_append.mpr (Or.inr (xM i j))
    · intro i
      exact Fin.cases (injective_ofFn_nodup b bN) xi i
    · intro i i'
      refine Fin.cases ?_ (fun j=>?_) i
      · refine Fin.cases (fun H=>False.elim (H rfl)) (fun j _ a c=>?_) i'
        exact dis _ (List.mem_ofFn.mpr ⟨a,rfl⟩) _ (xM j c)
      · refine Fin.cases (fun _ a c=>Ne.symm (dis _ (List.mem_ofFn.mpr ⟨c,rfl⟩) _ (xM j a))) (fun j' H=>?_) i'
        exact xd j j' (fun eq=>H (congrArg Fin.succ eq))

theorem singular_origins_labelled_connected {m d : Nat} {V : Fin m→Fin d→R}
    {L : List (VectorBlock R d)} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (ho : L.Pairwise orthogBlocks)
    (conn : ∀ B∈L,ConnectedUnitBlock B) (reg : C.regularBlocks=[]) :
    let S := C.singularBlocks
    ∃ x : (i : Fin S.length)→Fin (S.get i).count→Fin m,
      (∀ i j,V (x i j)=(S.get i).vector j) ∧
      (∀ i j k,x i j=x i k→j=k) ∧ (∀ i i',i≠i'→∀ j j',x i j≠x i' j') ∧
      (∀ i,i.val<S.length → ¬CoordinateIndependent (S.get i).vector) ∧
      (∀ i,ConnectedUnitBlock (S.get i)) ∧
      ∀ i i',i≠i'→∀ j j',dot (V (x i j)) (V (x i' j'))=0 := by
  intro S
  obtain ⟨perm,orth,_,sing⟩ := indexed_rank_whole_geometry C ho
  have nilFlat {P : List (VectorBlock R d)} (eq : P=[]) (O : OriginData V P) : O.flatten=[] := by
    subst P
    cases O
    rfl
  rw [nilFlat reg C.regularOrigins,List.nil_append] at perm
  have ff := perm.symm.trans full
  obtain ⟨x,xE,xM,xi,xd⟩ := origin_family_block_labels C.singularOrigins (ff.symm.nodup (List.nodup_finRange _))
  refine ⟨x,xE,xi,xd,fun i _=>sing _ (S.get_mem i),fun i=>conn _ (C.whole_reorder.symm.subset
    (List.mem_append.mpr (Or.inr (S.get_mem i)))),?_⟩
  intro i i' ne j j'
  have orthS : S.Pairwise orthogBlocks := by simpa only [reg,List.nil_append] using orth
  rw [xE,xE]
  by_cases H : i.val<i'.val
  · exact orthS.rel_getElem_of_lt i.isLt i'.isLt H j j'
  · have hlt : i'.val<i.val := by
      apply Classical.byContradiction
      intro N
      exact ne (Fin.ext (by omega))
    exact AwgnFieldProjection.orthog_blocks_comm (orthS.rel_getElem_of_lt i'.isLt i.isLt hlt) j j'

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
