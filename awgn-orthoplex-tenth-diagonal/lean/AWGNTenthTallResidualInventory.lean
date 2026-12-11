import AWGNCodimFiveTallCensus

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

set_option maxHeartbeats 2400000 in
/-- After the spanning singular family has been handled, only the
negatively coupled rank-four monosingleton or rank-five regular remainders
survive at heights eight and nine. Height ten is exhausted. -/
theorem codim_five_tall_nonspanning_inventory {m : Nat} {V : Fin m→Fin 5→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (ho : L.Pairwise orthogBlocks)
    (hp : ∀ b∈L,0<b.count)
    (ns : ¬(C.regularBlocks=[] ∧ C.singularBlocks.length+5=countSites L ∧ 6≤countSites L)) :
    countSites L≤7 ∨
    (countSites L=8 ∧ (
      (C.singularCount=4 ∧ C.regularBlocks=[] ∧ ∀ B∈C.singularBlocks,B.count=2) ∨
      (C.singularCount=3 ∧ (
        (countSites C.regularBlocks=1 ∧ ∃ A∈C.singularBlocks,A.count=3 ∧
          ∀ B∈C.singularBlocks,B≠A→B.count=2) ∨
        (countSites C.regularBlocks=2 ∧ ∀ B∈C.singularBlocks,B.count=2))))) ∨
    (countSites L=9 ∧ C.singularCount=4 ∧ ∃ D,C.regularBlocks=[D] ∧
      D.count=1 ∧ ∀ B∈C.singularBlocks,B.count=2) := by
  have hs := codim_five_heavy_size_bound C ho
  obtain ⟨n9,n10⟩ := codim_five_nine_ten_heavy_census C ho hp
  have anchor := C.anchor_count.2
  by_cases lo : countSites L≤7
  · exact Or.inl lo
  · right
    by_cases e : countSites L=8
    · left
      refine ⟨e,?_⟩
      rcases codim_five_eight_heavy_census C ho hp e with done|⟨s3,lim,onlyPair,withTri⟩
      · exact Or.inl done
      · right
        refine ⟨s3,?_⟩
        have pos : 0<countSites C.regularBlocks := by
          by_cases z : countSites C.regularBlocks=0
          · have reg := regular_empty_of_zero_sites C.regularBlocks
              (fun b bm=>hp b (C.whole_reorder.symm.subset (List.mem_append_left _ bm))) z
            exact False.elim (ns ⟨reg,by omega,by omega⟩)
          · omega
        rcases (show countSites C.regularBlocks=1 ∨ countSites C.regularBlocks=2 by omega) with t|t
        · exact Or.inl ⟨t,withTri t⟩
        · exact Or.inr ⟨t,onlyPair t⟩
    · by_cases n : countSites L=9
      · obtain ⟨s4,shape⟩ := n9 n
        rcases shape with ⟨r0,_⟩|b
        · exact False.elim (ns ⟨r0,by omega,by omega⟩)
        · exact Or.inr ⟨n,s4,b⟩
      · have ten : countSites L=10 := by omega
        obtain ⟨s5,r0,_⟩ := n10 ten
        exact False.elim (ns ⟨r0,by omega,by omega⟩)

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
