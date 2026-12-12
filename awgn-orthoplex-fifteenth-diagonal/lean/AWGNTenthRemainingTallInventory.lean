import AWGNTenthAfterMixedHeightEight

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

/-- The only size-eight shape not eliminated by the current verified
energy reductions has three antipodal pairs and two regular sites. -/
theorem remaining_tenth_tall_shape {m : Nat} {V : Fin m→Fin 5→R} {L : List (VectorBlock R 5)}
    {O : OriginData V L} (C : IndexedRank V O) (H : O.flatten.Perm (List.finRange m))
    (conn : ∀ b∈L,ConnectedUnitBlock b) (ort : L.Pairwise orthogBlocks) (top : m≤8)
    (span : ¬(C.regularBlocks=[] ∧ C.singularBlocks.length+5=m ∧ 6≤m))
    (four : ¬(m=8 ∧ C.singularCount=4 ∧ C.regularBlocks=[] ∧ ∀ b∈C.singularBlocks,b.count=2))
    (mix : ¬(m=8 ∧ C.singularCount=3 ∧ countSites C.regularBlocks=1 ∧
      ∃ E∈C.singularBlocks,E.count=3 ∧ ∀ b∈C.singularBlocks,b≠E→b.count=2)) :
    m≤7 ∨ (m=8 ∧ C.singularCount=3 ∧ countSites C.regularBlocks=2 ∧
      ∀ b∈C.singularBlocks,b.count=2) := by
  have len := H.length_eq
  rw [origin_flatten_length,List.length_finRange] at len
  have U := codim_five_tall_nonspanning_inventory C ort (fun b bm=>(conn b bm).nonempty)
    (by simpa only [len] using span)
  rw [len] at U
  rcases U with h|⟨w,q | ⟨s,q|q⟩⟩|⟨j,_⟩
  · exact Or.inl h
  · exact False.elim (four ⟨w,q⟩)
  · exact False.elim (mix ⟨w,s,q⟩)
  · exact Or.inr ⟨w,s,q⟩
  · omega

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
