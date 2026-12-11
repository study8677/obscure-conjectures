import AWGNSixthFiveSixComponentCensus
import AWGNEighthStructure

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

/-- Rank inventory in the five-dimensional normal space: any
    nonacute component system in dimension five has at most ten sites. -/
theorem codim_five_heavy_size_bound {m : Nat} {V : Fin m→Fin 5→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (ho : L.Pairwise orthogBlocks) :
    countSites L≤10 ∧ countSites L-5≤C.singularCount ∧ 2*C.singularCount≤countSites L := by
  obtain ⟨ks,bs,ki,_⟩ := C.kept_summary
  have rank := pairwise_orthogonal_blocks_dimension C.keptBlocks ki (C.kept_orthogonal ho)
  omega

theorem codim_five_nine_ten_heavy_census {m : Nat} {V : Fin m→Fin 5→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (ho : L.Pairwise orthogBlocks) (hp : ∀ b∈L,0<b.count) :
    (countSites L=9 →
      C.singularCount=4 ∧ ((C.regularBlocks=[] ∧ ∃ A∈C.singularBlocks,A.count=3 ∧ ∀ B∈C.singularBlocks,B≠A→B.count=2) ∨
        (∃ D,C.regularBlocks=[D] ∧ D.count=1 ∧ ∀ B∈C.singularBlocks,B.count=2))) ∧
    (countSites L=10 → C.singularCount=5 ∧ C.regularBlocks=[] ∧ ∀ B∈C.singularBlocks,B.count=2) := by
  obtain ⟨ks,bs,ki,_⟩ := C.kept_summary
  have rank := pairwise_orthogonal_blocks_dimension C.keptBlocks ki (C.kept_orthogonal ho)
  have sp := C.split_cardinalities.2
  have rp (b : VectorBlock R 5) (bm : b∈C.regularBlocks) : 0<b.count :=
    hp b (C.whole_reorder.symm.subset (List.mem_append_left _ bm))
  constructor
  · intro h
    have sc : C.singularCount=4 := by omega
    refine ⟨sc,?_⟩
    have q := regular_site_count_le_excess C 1 (by omega)
    by_cases z : countSites C.regularBlocks=0
    · have re := regular_empty_of_zero_sites C.regularBlocks rp z
      have tr : countSites C.singularBlocks=2*C.singularBlocks.length+1 := by
        rw [C.anchor_count.2]
        omega
      exact Or.inl ⟨re,component_one_excess _ (singular_block_at_least_two C) tr⟩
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
    have sc : C.singularCount=5 := by omega
    exact ⟨sc,sixth_rank_maximal_pair_split C (by omega) hp⟩


theorem codim_five_eight_heavy_census {m : Nat} {V : Fin m→Fin 5→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (ho : L.Pairwise orthogBlocks)
    (hp : ∀ b∈L,0<b.count) (h : countSites L=8) :
    (C.singularCount=4 ∧ C.regularBlocks=[] ∧ ∀ B∈C.singularBlocks,B.count=2) ∨
    (C.singularCount=3 ∧ countSites C.regularBlocks≤2 ∧
      (countSites C.regularBlocks=2 → ∀ B∈C.singularBlocks,B.count=2) ∧
      (countSites C.regularBlocks=1 → ∃ A∈C.singularBlocks,A.count=3 ∧
        ∀ B∈C.singularBlocks,B≠A→B.count=2)) := by
  have sizes := codim_five_heavy_size_bound C ho
  have hc := C.anchor_count.2
  have sp := C.split_cardinalities.2
  by_cases s : C.singularCount=4
  · exact Or.inl ⟨s,sixth_rank_maximal_pair_split C (by omega) hp⟩
  · have s3 : C.singularCount=3 := by omega
    refine Or.inr ⟨s3,regular_site_count_le_excess C 2 (by omega),?_,?_⟩
    · intro two
      apply count_sites_constant_eq _ (singular_block_at_least_two C)
      omega
    · intro one
      apply component_one_excess _ (singular_block_at_least_two C)
      omega

/-- The only all-singular height-eight profiles with three anchors
    have component sizes 4,2,2 or 3,3,2, in some order. -/
theorem codim_five_eight_three_singular_exact {m : Nat} {V : Fin m→Fin 5→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (h : countSites L=8) (hr : C.regularBlocks=[]) (hs : C.singularCount=3) :
    ∃ A B D,C.singularBlocks=[A,B,D] ∧
      ((A.count=4 ∧ B.count=2 ∧ D.count=2) ∨
       (A.count=2 ∧ B.count=4 ∧ D.count=2) ∨
       (A.count=2 ∧ B.count=2 ∧ D.count=4) ∨
       (A.count=3 ∧ B.count=3 ∧ D.count=2) ∨
       (A.count=3 ∧ B.count=2 ∧ D.count=3) ∨
       (A.count=2 ∧ B.count=3 ∧ D.count=3)) := by
  have hn : C.singularBlocks.length=3 := C.anchor_count.2.trans hs
  generalize e : C.singularBlocks=M at hn
  cases M with
  | nil => simp at hn
  | cons A M =>
    cases M with
    | nil => simp at hn
    | cons B M =>
      cases M with
      | nil => simp at hn
      | cons D M =>
        have emp : M.length=0 := by simp only [List.length_cons] at hn; omega
        have En := List.length_eq_zero_iff.mp emp
        subst M
        have sp := C.split_cardinalities.2
        rw [hr,e] at sp
        simp only [countSites] at sp
        have a := singular_block_at_least_two C A (by rw [e];simp)
        have b := singular_block_at_least_two C B (by rw [e];simp)
        have d := singular_block_at_least_two C D (by rw [e];simp)
        refine ⟨A,B,D,rfl,?_⟩
        omega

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
