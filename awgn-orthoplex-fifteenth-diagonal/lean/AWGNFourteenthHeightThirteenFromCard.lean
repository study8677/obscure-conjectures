import AWGNFourteenthHeavyCensus

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

theorem height_thirteen_singleton_from_cardinality {m : Nat} {V : Fin m→Fin 7→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (sites : countSites L=m) (hm : m=13)
    (hp : ∀ b∈L,0<b.count) (ho : L.Pairwise orthogBlocks)
    (nsp : ¬(C.regularBlocks=[] ∧ C.singularBlocks.length+7=m ∧ 8≤m)) :
    C.singularCount=6 ∧
    (∃ D,C.regularBlocks=[D] ∧ D.count=1) ∧ ∀ b∈C.singularBlocks,b.count=2 := by
  have hs := (rank_seven_nonspanning_heavy_census C sites (by omega) hp ho nsp).2 hm
  obtain ⟨card,rsite,pairs⟩ := hs
  refine ⟨card,?_,pairs⟩
  have rb (b : VectorBlock R 7) (hb : b∈C.regularBlocks) : 1≤b.count :=
    hp b (C.whole_reorder.symm.subset (List.mem_append_left _ hb))
  cases e : C.regularBlocks with
  | nil => simp [e,countSites] at rsite
  | cons D L' =>
    have d : 1≤D.count := rb D (by simp [e])
    have tail : ∀ b∈L',1≤b.count := fun b bm=>rb b (by simp [e,bm])
    have low := count_sites_constant_lower L' tail
    rw [e] at rsite
    simp only [countSites] at rsite
    have nil : L'=[] := List.length_eq_zero_iff.mp (by omega)
    refine ⟨D,by rw [nil],?_⟩
    simpa [nil,countSites] using rsite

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
