import OrderedFieldRankSplit

namespace AwgnFieldProjection
noncomputable section
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

def OriginData.orderedIx {m d : Nat} {V : Fin m→Fin d→F} {L} :
    OriginData V L→Fin (countSites L)→Fin m
  | .nil => Fin.elim0
  | .cons ix _ rest => Fin.addCases ix rest.orderedIx

theorem OriginData.orderedIx_gathered {m d : Nat} {V : Fin m→Fin d→F} {L}
    (O : OriginData V L) (i : Fin (countSites L)) :
    gathered L i=V (O.orderedIx i) := by
  induction O with
  | nil => exact Fin.elim0 i
  | cons ix hx rest ih =>
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simpa only [gathered,joinVectors,OriginData.orderedIx,Fin.addCases_left] using hx j
    · simpa only [gathered,joinVectors,OriginData.orderedIx,Fin.addCases_right] using ih j

theorem OriginData.orderedIx_list {m d : Nat} {V : Fin m→Fin d→F} {L}
    (O : OriginData V L) : List.ofFn O.orderedIx=O.flatten := by
  induction O with
  | nil => rfl
  | @cons B L ix hx rest ih =>
    change List.ofFn (Fin.addCases ix rest.orderedIx : Fin (B.count+countSites L)→Fin m)
      = List.ofFn ix++rest.flatten
    rw [List.ofFn_add]
    simp only [Fin.addCases_right,ih]
    congr 2
    funext j
    have E : Fin.castLE (Nat.le_add_right B.count (countSites L)) j=Fin.castAdd (countSites L) j := rfl
    rw [E,Fin.addCases_left]

theorem origin_gathered_pair_of_angles {m d : Nat} {V : Fin m→Fin d→F} {L}
    (O : OriginData V L) (i j : Fin (countSites L)) :
    dot (gathered L i) (gathered L j) = dot (V (O.orderedIx i)) (V (O.orderedIx j)) := by
  rw [O.orderedIx_gathered i,O.orderedIx_gathered j]

theorem count_sites_append {d : Nat} (L M : List (VectorBlock F d)) :
    countSites (L++M)=countSites L+countSites M := by
  induction L with
  | nil => simp [countSites]
  | cons B L ih => simp only [List.cons_append,countSites,ih,Nat.add_assoc]

theorem count_sites_perm {d : Nat} {L M : List (VectorBlock F d)} (h : L.Perm M) :
    countSites L=countSites M := by
  induction h with
  | nil => rfl
  | cons b h ih => simp only [countSites,ih]
  | swap a b T => simp only [countSites]; omega
  | trans h j H J => exact H.trans J

theorem orthog_blocks_comm {d : Nat} {B C : VectorBlock F d} (h : orthogBlocks B C) :
    orthogBlocks C B := fun i j=>(dot_comm _ _).trans (h j i)

theorem IndexedRank.split_cardinalities {m d : Nat} {V : Fin m→Fin d→F} {L}
    {O : OriginData V L} (C : IndexedRank V O) :
    countSites C.regularBlocks+countSites C.singularTails+C.singularCount=countSites L ∧
      countSites C.regularBlocks+countSites C.singularBlocks=countSites L := by
  have H := count_sites_perm C.kept_reorder
  have J := count_sites_perm C.whole_reorder
  rw [count_sites_append] at H J
  exact ⟨(congrArg (fun k=>k+C.singularCount) H.symm).trans C.kept_summary.1,J.symm⟩

theorem IndexedRank.split_orthogonality {m d : Nat} {V : Fin m→Fin d→F} {L}
    {O : OriginData V L} (C : IndexedRank V O) (ho : L.Pairwise orthogBlocks) :
    C.regularBlocks.Pairwise orthogBlocks ∧ C.singularBlocks.Pairwise orthogBlocks ∧
      (∀ b∈C.regularBlocks,∀ c∈C.singularBlocks,orthogBlocks b c) := by
  exact List.pairwise_append.mp (C.whole_reorder.pairwise ho orthog_blocks_comm)

theorem IndexedRank.split_kept_independence {m d : Nat} {V : Fin m→Fin d→F} {L}
    {O : OriginData V L} (C : IndexedRank V O) (ho : L.Pairwise orthogBlocks) :
    CoordinateIndependent (gathered C.regularBlocks) ∧
      CoordinateIndependent (gathered C.singularTails) ∧
      ∀ i j,dot (gathered C.regularBlocks i) (gathered C.singularTails j)=0 := by
  obtain ⟨oR,oS,oRS⟩ := List.pairwise_append.mp
    (C.kept_reorder.pairwise (C.kept_orthogonal ho) orthog_blocks_comm)
  have hR b (hb : b∈C.regularBlocks) : CoordinateIndependent b.vector :=
    C.kept_summary.2.2.1 b (C.kept_reorder.symm.subset (List.mem_append.mpr (Or.inl hb)))
  have hS b (hb : b∈C.singularTails) : CoordinateIndependent b.vector :=
    C.kept_summary.2.2.1 b (C.kept_reorder.symm.subset (List.mem_append.mpr (Or.inr hb)))
  refine ⟨independent_gathered _ hR oR,independent_gathered _ hS oS,?_⟩
  let B : VectorBlock F d := ⟨countSites C.regularBlocks,gathered C.regularBlocks⟩
  apply orthogonal_to_gathered B C.singularTails
  intro W hW i j
  change dot (gathered C.regularBlocks i) (W.vector j)=0
  rw [dot_comm]
  exact orthogonal_to_gathered W C.regularBlocks
    (fun U hu=>orthog_blocks_comm (oRS U hu W hW)) j i

end
end AwgnFieldProjection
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
