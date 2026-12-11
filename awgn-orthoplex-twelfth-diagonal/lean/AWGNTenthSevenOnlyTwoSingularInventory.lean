import AWGNTenthAfterSevenPairsAndSingleton

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

theorem codim_five_remaining_seven_has_two_singular {m : Nat} {V : Fin m→Fin 5→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (ort : L.Pairwise orthogBlocks)
    (pos : ∀ b∈L,0<b.count) (height : countSites L=7)
    (nsp : ¬(C.regularBlocks=[] ∧ C.singularBlocks.length+5=countSites L))
    (old : ¬(C.singularCount=3 ∧ C.regularBlocks=[] ∧
        ∃ A∈C.singularBlocks,A.count=3 ∧ ∀ B∈C.singularBlocks,B≠A→B.count=2))
    (new : ¬(C.singularCount=3 ∧ countSites C.regularBlocks=1 ∧ ∀ B∈C.singularBlocks,B.count=2)) :
    C.singularCount=2 ∧ ∃ A B,C.singularBlocks=[A,B] ∧
       ((A.count=2 ∧ B.count=2 ∧ countSites C.regularBlocks=3) ∨
        ((A.count=2 ∧ B.count=3 ∨ A.count=3 ∧ B.count=2) ∧ countSites C.regularBlocks=2) ∨
        ((A.count=2 ∧ B.count=4 ∨ A.count=4 ∧ B.count=2 ∨ A.count=3 ∧ B.count=3) ∧
            countSites C.regularBlocks=1)) := by
  rcases codim_five_seven_nonspanning_inventory C ort pos height nsp with ⟨h,⟨r,p⟩ | ⟨r,p⟩⟩|ok
  · exact False.elim (new ⟨h,r,p⟩)
  · exact False.elim (old ⟨h,r,p⟩)
  · exact ok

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
