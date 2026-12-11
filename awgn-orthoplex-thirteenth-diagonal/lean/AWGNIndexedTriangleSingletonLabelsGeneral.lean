import AWGNIndexedRankWholeGeometry
import AWGNConnectedDependentSimplex
import AWGNActualFourHeavyUnitGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (IndexedRank OriginData VectorBlock CoordinateIndependent coordinates finSum orthogBlocks dot dot_comm countSites gathered codeGram Walk ConnectedUnitBlock)
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt div_mul_cancel)

set_option maxHeartbeats 2100000 in
theorem indexed_extract_regular_singleton_singular_triangle_general {m d : Nat} {V : Fin m→Fin d→R}
    {L : List (VectorBlock R d)} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (H : L.Pairwise orthogBlocks)
    (A : VectorBlock R d) (SA : C.singularBlocks=[A]) (a3 : A.count=3)
    (b1 : countSites C.regularBlocks=1) :
    ∃ (p : Fin 3→Fin m) (q : Fin 1→Fin m),
      (∀ i j,Fin.addCases (motive:=fun _=>Fin m) (m:=3) (n:=1) p q i=Fin.addCases (motive:=fun _=>Fin m) (m:=3) (n:=1) p q j→i=j) ∧
      (¬CoordinateIndependent (fun i=>V (p i))) ∧
      (∀ i,V (p i)=A.vector (Fin.cast a3.symm i)) ∧
      ∀ i j,dot (V (p i)) (V (q j))=0 := by
  obtain ⟨perm,orth,reg,sing⟩ := indexed_rank_whole_geometry C H
  have t3 : countSites C.singularBlocks=3 := by rw [SA];simp [countSites,a3]
  let p := fun i : Fin 3=>C.singularOrigins.orderedIx (Fin.cast t3.symm i)
  let q := fun i : Fin 1=>C.regularOrigins.orderedIx (Fin.cast b1.symm i)
  have pE i : V (p i)=gathered C.singularBlocks (Fin.cast t3.symm i) :=
    (C.singularOrigins.orderedIx_gathered _).symm
  have qE i : V (q i)=gathered C.regularBlocks (Fin.cast b1.symm i) :=
    (C.regularOrigins.orderedIx_gathered _).symm
  have singletonG (P : List (VectorBlock R d)) (E : P=[A]) (t3 : countSites P=3) (i : Fin 3) :
      gathered P (Fin.cast t3.symm i)=A.vector (Fin.cast a3.symm i) := by
    subst P
    change AwgnFieldProjection.joinVectors A.vector (gathered []) (Fin.cast t3.symm i)=_
    have J : Fin.cast t3.symm i=Fin.castAdd 0 (Fin.cast a3.symm i) := Fin.ext rfl
    exact (congrArg (AwgnFieldProjection.joinVectors A.vector (gathered [])) J).trans (Fin.addCases_left _)
  have pg (i : Fin 3) : V (p i)=A.vector (Fin.cast a3.symm i) :=
    (pE i).trans (singletonG _ SA t3 i)
  have pn : ¬ CoordinateIndependent (fun i=>V (p i)) := by
    intro h
    have s := sing A (by rw [SA];simp)
    apply s
    have Z := independent_rows_cast a3 (fun i=>V (p i)) h
    simpa only [pg,Fin.cast_cast,Fin.cast_refl,id] using Z
  let pq := Fin.addCases (motive:=fun _=>Fin m) (m:=3) (n:=1) p q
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
    have E : (fun i : Fin 3=>Fin.addCases (motive:=fun _=>Fin m) (m:=3) (n:=1) p q (Fin.castLE (Nat.le_add_right 3 1) i))=p := by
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
  exact ⟨p,q,pj,pn,pg,zero⟩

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
