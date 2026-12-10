import AWGNSixthFiveSixComponentCensus
import AWGNEighthStructure

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

theorem eighth_seven_eight_heavy_census {m : Nat} {V : Fin m→Fin 4→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (ho : L.Pairwise orthogBlocks) (hp : ∀ b∈L,0<b.count) :
    (countSites L=7 →
      C.singularCount=3 ∧ (C.regularBlocks=[] ∨
        (∃ D,C.regularBlocks=[D] ∧ D.count=1 ∧ ∀ B∈C.singularBlocks,B.count=2))) ∧
    (countSites L=8 → C.singularCount=4 ∧ C.regularBlocks=[] ∧ ∀ B∈C.singularBlocks,B.count=2) := by
  obtain ⟨ks,bs,ki,_⟩ := C.kept_summary
  have rank := pairwise_orthogonal_blocks_dimension C.keptBlocks ki (C.kept_orthogonal ho)
  have sp := C.split_cardinalities.2
  have rp (b : VectorBlock R 4) (bm : b∈C.regularBlocks) : 0<b.count :=
    hp b (C.whole_reorder.symm.subset (List.mem_append_left _ bm))
  constructor
  · intro h
    have sc : C.singularCount=3 := by omega
    refine ⟨sc,?_⟩
    have q := regular_site_count_le_excess C 1 (by omega)
    by_cases z : countSites C.regularBlocks=0
    · exact Or.inl (regular_empty_of_zero_sites C.regularBlocks rp z)
    · have one : countSites C.regularBlocks=1 := by omega
      have all : ∀ b∈C.singularBlocks,b.count=2 :=
        count_sites_constant_eq _ (singular_block_at_least_two C) (by rw [C.anchor_count.2];omega)
      right
      generalize E : C.regularBlocks=Q at one rp
      cases Q with
      | nil => simp [countSites] at one
      | cons B T =>
        have P := rp B List.mem_cons_self
        simp only [countSites] at one
        have U := regular_empty_of_zero_sites T (fun b hm=>rp b (List.mem_cons_of_mem _ hm)) (by omega)
        subst T
        exact ⟨B,rfl,by omega,all⟩
  · intro h
    have sc : C.singularCount=4 := by omega
    exact ⟨sc,sixth_rank_maximal_pair_split C (by omega) hp⟩

theorem eighth_six_heavy_census {m : Nat} {V : Fin m→Fin 4→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (ho : L.Pairwise orthogBlocks) (hp : ∀ b∈L,0<b.count) (six : countSites L=6) :
    (C.singularCount=3 ∧ C.regularBlocks=[] ∧ ∀ b∈C.singularBlocks,b.count=2) ∨
    (C.singularCount=2 ∧ countSites C.regularBlocks≤2 ∧
      (C.regularBlocks=[] ∨ 0<countSites C.regularBlocks)) := by
  obtain ⟨ks,bs,ki,_⟩ := C.kept_summary
  have rank := pairwise_orthogonal_blocks_dimension C.keptBlocks ki (C.kept_orthogonal ho)
  have sp := C.split_cardinalities.2
  by_cases sc : C.singularCount=3
  · exact Or.inl ⟨sc,sixth_rank_maximal_pair_split C (by omega) hp⟩
  · have sc2 : C.singularCount=2 := by omega
    have q := regular_site_count_le_excess C 2 (by omega)
    refine Or.inr ⟨sc2,q,?_⟩
    by_cases z : countSites C.regularBlocks=0
    · exact Or.inl (regular_empty_of_zero_sites _ (fun b bm=>hp b
        (C.whole_reorder.symm.subset (List.mem_append_left _ bm))) z)
    · exact Or.inr (by omega)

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
