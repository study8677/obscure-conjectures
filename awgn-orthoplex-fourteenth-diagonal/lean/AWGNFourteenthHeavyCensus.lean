import AWGNSixthStructure

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

theorem rank_seven_nonspanning_heavy_census {m : Nat} {V : Fin m→Fin 7→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (sites : countSites L=m) (hmax : m≤14)
    (hp : ∀ b∈L,0<b.count) (ho : L.Pairwise orthogBlocks)
    (nsp : ¬(C.regularBlocks=[] ∧ C.singularBlocks.length+7=m ∧ 8≤m)) :
    m≤13 ∧ (m=13 → C.singularCount=6 ∧ countSites C.regularBlocks=1 ∧
      ∀ b∈C.singularBlocks,b.count=2) := by
  obtain ⟨rr,ss,hi,_⟩ := C.kept_summary
  have kept := pairwise_orthogonal_blocks_dimension C.keptBlocks hi (C.kept_orthogonal ho)
  have el := C.anchor_count.2
  have bound : m≤13 := by
    apply Classical.byContradiction
    intro no
    have card : C.singularCount=7 := by omega
    have target : countSites L=2*C.singularCount := by omega
    obtain ⟨r,p⟩ := sixth_rank_maximal_pair_split C target hp
    exact nsp ⟨r,by omega,by omega⟩
  refine ⟨bound,fun hm=>?_⟩
  have card : C.singularCount=6 := by omega
  have target : countSites L=2*C.singularCount+1 := by omega
  rcases fifth_rank_single_extra C target hp with H|⟨r,_detail⟩
  · exact ⟨card,H⟩
  · exact False.elim (nsp ⟨r,by omega,by omega⟩)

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
