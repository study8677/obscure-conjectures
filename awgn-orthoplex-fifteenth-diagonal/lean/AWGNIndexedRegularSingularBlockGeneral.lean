import AWGNIndexedRankWholeGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot countSites OriginData VectorBlock IndexedRank CoordinateIndependent orthogBlocks gathered)

theorem indexed_extract_regular_singular_block_general {m d a b : Nat} {V : Fin m→Fin d→R}
    {L : List (VectorBlock R d)} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (H : L.Pairwise orthogBlocks)
    (A : VectorBlock R d) (SA : C.singularBlocks=[A]) (a2 : A.count=a)
    (b2 : countSites C.regularBlocks=b) :
    ∃ p : Fin a→Fin m,∃ q : Fin b→Fin m,
      (∀ i j,Fin.addCases (motive:=fun _=>Fin m) (m:=a) (n:=b) p q i=Fin.addCases (motive:=fun _=>Fin m) (m:=a) (n:=b) p q j→i=j) ∧
      (¬CoordinateIndependent (fun i=>V (p i))) ∧
      CoordinateIndependent (fun i=>V (q i)) ∧
      ∀ i j,dot (V (p i)) (V (q j))=0 := by
  obtain ⟨perm,orth,reg,sing⟩ := indexed_rank_whole_geometry C H
  have t2 : countSites C.singularBlocks=a := by rw [SA];simp [countSites,a2]
  let p := fun i : Fin a=>C.singularOrigins.orderedIx (Fin.cast t2.symm i)
  let q := fun i : Fin b=>C.regularOrigins.orderedIx (Fin.cast b2.symm i)
  have pE i : V (p i)=gathered C.singularBlocks (Fin.cast t2.symm i) :=
    (C.singularOrigins.orderedIx_gathered _).symm
  have qE i : V (q i)=gathered C.regularBlocks (Fin.cast b2.symm i) :=
    (C.regularOrigins.orderedIx_gathered _).symm
  have singletonG (P : List (VectorBlock R d)) (E : P=[A]) (t2 : countSites P=a) (i : Fin a) :
      gathered P (Fin.cast t2.symm i)=A.vector (Fin.cast a2.symm i) := by
    subst P
    change AwgnFieldProjection.joinVectors A.vector (gathered []) (Fin.cast t2.symm i)=_
    have J : Fin.cast t2.symm i=Fin.castAdd 0 (Fin.cast a2.symm i) := Fin.ext rfl
    exact (congrArg (AwgnFieldProjection.joinVectors A.vector (gathered [])) J).trans (Fin.addCases_left _)
  have pg (i : Fin a) : V (p i)=A.vector (Fin.cast a2.symm i) :=
    (pE i).trans (singletonG _ SA t2 i)
  have pn : ¬ CoordinateIndependent (fun i=>V (p i)) := by
    intro h
    have s := sing A (by rw [SA];simp)
    apply s
    have Z := independent_rows_cast a2 (fun i=>V (p i)) h
    simpa only [pg,Fin.cast_cast,Fin.cast_refl,id] using Z
  have rq : CoordinateIndependent (fun i=>V (q i)) := by
    rw [funext qE]
    exact independent_rows_cast b2.symm _ (AwgnFieldProjection.independent_gathered C.regularBlocks reg (List.pairwise_append.mp orth).1)
  let pq := Fin.addCases (motive:=fun _=>Fin m) (m:=a) (n:=b) p q
  have pp : List.ofFn p=C.singularOrigins.flatten := by
    rw [←C.singularOrigins.orderedIx_list]
    exact ofFn_fin_cast _ _
  have qq : List.ofFn q=C.regularOrigins.flatten := by
    rw [←C.regularOrigins.orderedIx_list]
    exact ofFn_fin_cast _ _
  have pnq : (List.ofFn pq).Nodup := by
    unfold pq
    rw [List.ofFn_add]
    simp only [Fin.addCases_right]
    have E : (fun i : Fin a=>Fin.addCases (motive:=fun _=>Fin m) (m:=a) (n:=b) p q (Fin.castLE (Nat.le_add_right a b) i))=p := by
      funext i
      exact Fin.addCases_left i
    rw [E,pp,qq]
    apply List.Perm.nodup _ (List.nodup_finRange m)
    exact full.symm.trans (perm.trans List.perm_append_comm)
  have pj := injective_ofFn_nodup pq pnq
  have zero i j : dot (V (p i)) (V (q j))=0 := by
    rw [pg,qE]
    have H1 := (List.pairwise_append.mp orth).2.2
    exact AwgnFieldProjection.orthogonal_to_gathered A C.regularBlocks
      (fun b hb=>AwgnFieldProjection.orthog_blocks_comm (H1 b hb A (by rw [SA];simp))) _ _
  exact ⟨p,q,pj,pn,rq,zero⟩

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
