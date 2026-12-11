import AWGNCodimFiveTallCensus

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

/-- Exhaustive width inventory at height seven after the full-rank
all-singular family has already been treated. The regular cardinality
counts sites, not connected blocks. -/
theorem codim_five_seven_nonspanning_inventory {m : Nat} {V : Fin m→Fin 5→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (ort : L.Pairwise orthogBlocks)
    (pos : ∀ b∈L,0<b.count) (height : countSites L=7)
    (nsp : ¬(C.regularBlocks=[] ∧ C.singularBlocks.length+5=countSites L)) :
    (C.singularCount=3 ∧
       ((countSites C.regularBlocks=1 ∧ ∀ A∈C.singularBlocks,A.count=2) ∨
        (C.regularBlocks=[] ∧ ∃ A∈C.singularBlocks,A.count=3 ∧
          ∀ B∈C.singularBlocks,B≠A→B.count=2))) ∨
    (C.singularCount=2 ∧ ∃ A B,C.singularBlocks=[A,B] ∧
       ((A.count=2 ∧ B.count=2 ∧ countSites C.regularBlocks=3) ∨
        ((A.count=2 ∧ B.count=3 ∨ A.count=3 ∧ B.count=2) ∧ countSites C.regularBlocks=2) ∨
        ((A.count=2 ∧ B.count=4 ∨ A.count=4 ∧ B.count=2 ∨ A.count=3 ∧ B.count=3) ∧
            countSites C.regularBlocks=1))) := by
  have card := codim_five_heavy_size_bound C ort
  have anchor := C.anchor_count.2
  have split := C.split_cardinalities.2
  have rp b (bm : b∈C.regularBlocks) : 0<b.count :=
    pos b (C.whole_reorder.symm.subset (List.mem_append_left _ bm))
  by_cases three : C.singularCount=3
  · left
    refine ⟨three,?_⟩
    have bound := regular_site_count_le_excess C 1 (by omega)
    by_cases r0 : countSites C.regularBlocks=0
    · right
      refine ⟨regular_empty_of_zero_sites _ rp r0,?_⟩
      apply component_one_excess _ (singular_block_at_least_two C)
      omega
    · left
      refine ⟨by omega,?_⟩
      apply count_sites_constant_eq _ (singular_block_at_least_two C)
      omega
  · have two : C.singularCount=2 := by omega
    right
    refine ⟨two,?_⟩
    have r0 : 0<countSites C.regularBlocks := by
      by_cases rZ : countSites C.regularBlocks=0
      · exact False.elim (nsp ⟨regular_empty_of_zero_sites _ rp rZ,by omega⟩)
      · omega
    have len : C.singularBlocks.length=2 := by omega
    generalize H : C.singularBlocks=M at len
    cases M with
    | nil => simp at len
    | cons A T =>
      cases T with
      | nil => simp at len
      | cons B T =>
        have emp : T.length=0 := by simp only [List.length_cons] at len;omega
        have T0 := List.length_eq_zero_iff.mp emp
        subst T
        have a := singular_block_at_least_two C A (by rw [H];simp)
        have b := singular_block_at_least_two C B (by rw [H];simp)
        rw [H] at split
        simp only [countSites] at split
        exact ⟨A,B,rfl,by omega⟩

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
