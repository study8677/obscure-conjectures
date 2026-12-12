import AWGNFourteenthHeavyCensus
import AWGNSeventhStructure
import AWGNEighthStructure

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

/-- Exact singular-side inventory at the next height below the maximum. -/
theorem twelve_nonspanning_heavy_inventory {V : Fin 12→Fin 7→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (sites : countSites L=12) (hp : ∀ B∈L,0<B.count) (ho : L.Pairwise orthogBlocks)
    (nsp : ¬(C.regularBlocks=[] ∧ C.singularBlocks.length+7=12 ∧ 8≤12)) :
    (C.singularCount=6 ∧ C.regularBlocks=[] ∧ (∀ B∈C.singularBlocks,B.count=2)) ∨
    (C.singularCount=5 ∧ (
      (countSites C.regularBlocks=1 ∧ ∃ D∈C.singularBlocks,D.count=3 ∧
        ∀ B∈C.singularBlocks,B≠D→B.count=2) ∨
      (countSites C.regularBlocks=2 ∧ ∀ B∈C.singularBlocks,B.count=2))) := by
  obtain ⟨rr,minSites,hi,_⟩ := C.kept_summary
  have kept := pairwise_orthogonal_blocks_dimension C.keptBlocks hi (C.kept_orthogonal ho)
  have rankCases : C.singularCount=6 ∨ C.singularCount=5 := by omega
  rcases rankCases with six|five
  · obtain ⟨reg,pairs⟩ := sixth_rank_maximal_pair_split C (by omega) hp
    exact Or.inl ⟨six,reg,pairs⟩
  · have len := C.anchor_count.2
    have split := C.split_cardinalities.2
    have lo := singular_block_at_least_two C
    have n := count_sites_constant_lower C.singularBlocks lo
    have rb (b : VectorBlock R 7) (hb : b∈C.regularBlocks) : 0<b.count :=
      hp b (C.whole_reorder.symm.subset (List.mem_append_left _ hb))
    have nz : countSites C.regularBlocks≠0 := by
      intro z
      have reg := regular_empty_of_zero_sites C.regularBlocks rb z
      exact nsp ⟨reg,by omega,by omega⟩
    refine Or.inr ⟨five,?_⟩
    rcases (show countSites C.regularBlocks=1 ∨ countSites C.regularBlocks=2 by omega) with H|H
    · exact Or.inl ⟨H,component_one_excess C.singularBlocks lo (by omega)⟩
    · exact Or.inr ⟨H,count_sites_constant_eq C.singularBlocks lo (by omega)⟩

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
