import AWGNTenthAfterSevenTwoPairsThreeRegular
import AWGNTenthSevenOnlyTwoSingularInventory

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

theorem codim_five_remaining_seven_has_mixed_sizes {m : Nat} {V : Fin m→Fin 5→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (ort : L.Pairwise orthogBlocks)
    (pos : ∀ b∈L,0<b.count) (height : countSites L=7)
    (nsp : ¬(C.regularBlocks=[] ∧ C.singularBlocks.length+5=countSites L))
    (old : ¬(C.singularCount=3 ∧ C.regularBlocks=[] ∧
        ∃ A∈C.singularBlocks,A.count=3 ∧ ∀ B∈C.singularBlocks,B≠A→B.count=2))
    (new : ¬(C.singularCount=3 ∧ countSites C.regularBlocks=1 ∧ ∀ B∈C.singularBlocks,B.count=2))
    (removed : ¬(C.singularCount=2 ∧ countSites C.regularBlocks=3 ∧ ∀ B∈C.singularBlocks,B.count=2)) :
    C.singularCount=2 ∧ ∃ A B,C.singularBlocks=[A,B] ∧
      (((A.count=2 ∧ B.count=3 ∨ A.count=3 ∧ B.count=2) ∧ countSites C.regularBlocks=2) ∨
        ((A.count=2 ∧ B.count=4 ∨ A.count=4 ∧ B.count=2 ∨ A.count=3 ∧ B.count=3) ∧
            countSites C.regularBlocks=1)) := by
  obtain ⟨sc,A,B,eq,parts⟩ := codim_five_remaining_seven_has_two_singular C ort pos height nsp old new
  rcases parts with ⟨a,b,r⟩|rest
  · exfalso
    apply removed
    refine ⟨sc,r,?_⟩
    intro U h
    rw [eq] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with e|e
    · rwa [e]
    · rwa [e]
  · exact ⟨sc,A,B,eq,rest⟩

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
