import AWGNSixthConnectedFourDispatch
import AWGNSixthStructure

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

/-- A normalized five-ray nonacute family in 3D is either one regular
singleton and two singular pairs, or one singular triple and one pair. -/
theorem five_ray_component_census {m : Nat} {V : Fin m→Fin 3→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hc : countSites L=5) (ho : L.Pairwise orthogBlocks) (hp : ∀ b∈L,0<b.count) :
    C.singularCount=2 ∧
      ((countSites C.regularBlocks=1 ∧ ∀ b∈C.singularBlocks,b.count=2) ∨
       (C.regularBlocks=[] ∧ ∃ P B Q,C.singularBlocks=P++B::Q ∧ B.count=3 ∧
         ∀ b∈P++Q,b.count=2)) := by
  obtain ⟨A,B,I,_⟩ := C.kept_summary
  have N := pairwise_orthogonal_blocks_dimension C.keptBlocks I (C.kept_orthogonal ho)
  have S : C.singularCount=2 := by omega
  exact ⟨S,fifth_rank_single_extra C (by omega) hp⟩

/-- A normalized six-ray nonacute family in 3D consists of three
orthogonal opposite pairs. -/
theorem six_ray_component_census {m : Nat} {V : Fin m→Fin 3→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hc : countSites L=6) (ho : L.Pairwise orthogBlocks) (hp : ∀ b∈L,0<b.count) :
    C.singularCount=3 ∧ C.regularBlocks=[] ∧ ∀ b∈C.singularBlocks,b.count=2 := by
  obtain ⟨A,B,I,_⟩ := C.kept_summary
  have N := pairwise_orthogonal_blocks_dimension C.keptBlocks I (C.kept_orthogonal ho)
  have S : C.singularCount=3 := by omega
  exact ⟨S,sixth_rank_maximal_pair_split C (by omega) hp⟩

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
