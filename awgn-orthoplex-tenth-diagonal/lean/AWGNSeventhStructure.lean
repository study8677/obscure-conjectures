import AWGNSixthStructure

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

theorem seventh_rank_branches {m d k : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hc : countSites L=d+k) (hd : d≤k+7) (ho : L.Pairwise orthogBlocks) :
    C.singularCount=k ∨ C.singularCount=k+1 ∨ C.singularCount=k+2 ∨ C.singularCount=k+3 := by
  obtain ⟨H,S,hi,_⟩ := C.kept_summary
  have W := pairwise_orthogonal_blocks_dimension C.keptBlocks hi (C.kept_orthogonal ho)
  omega

theorem component_one_excess {d : Nat} (L : List (VectorBlock R d))
    (lo : ∀ b∈L,2≤b.count) (eq : countSites L=2*L.length+1) :
    ∃ B∈L,B.count=3 ∧ ∀ D∈L,D≠B→D.count=2 := by
  induction L with
  | nil => simp [countSites] at eq
  | cons B tail ih =>
    have p : 2≤B.count := lo B List.mem_cons_self
    have lt : ∀ b∈tail,2≤b.count := fun b bm=>lo b (List.mem_cons_of_mem _ bm)
    have bd := count_sites_constant_lower tail lt
    simp only [countSites,List.length_cons] at eq
    by_cases B2 : B.count=2
    · obtain ⟨D,dm,d3,h⟩ := ih lt (by omega)
      refine ⟨D,List.mem_cons_of_mem _ dm,d3,fun E Em nd=>?_⟩
      rcases List.mem_cons.mp Em with e|e
      · exact e ▸ B2
      · exact h E e nd
    · have B3 : B.count=3 := by omega
      have all := count_sites_constant_eq tail lt (by omega)
      refine ⟨B,List.mem_cons_self,B3,fun D Dm ne=>?_⟩
      rcases List.mem_cons.mp Dm with h|h
      · exact False.elim (ne h)
      · exact all D h

theorem seventh_maximal_count_split {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hc : countSites L=2*C.singularCount+1)
    (hp : ∀ b∈L,0<b.count) (no : ∀ b∈L,b.count≠1) :
    C.regularBlocks=[] ∧ ∃ B∈C.singularBlocks,B.count=3 ∧
      ∀ D∈C.singularBlocks,D≠B→D.count=2 := by
  have low := singular_block_at_least_two C
  have n := count_sites_constant_lower C.singularBlocks low
  rw [C.anchor_count.2] at n
  have s := C.split_cardinalities.2
  have rle : countSites C.regularBlocks≤1 := by omega
  have reg : C.regularBlocks=[] := by
    cases E : C.regularBlocks with
    | nil => rfl
    | cons B tail =>
      have bm : B∈L := C.whole_reorder.symm.subset (List.mem_append_left _ (by simp [E]))
      have b0 := hp B bm
      have b1 := no B bm
      rw [E] at rle
      simp only [countSites] at rle
      omega
  refine ⟨reg,component_one_excess _ low ?_⟩
  rw [reg] at s
  simp only [countSites] at s
  rw [C.anchor_count.2]
  omega

theorem seventh_regular_small_split {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hc : countSites L=2*C.singularCount+3)
    (hp : ∀ b∈L,0<b.count) (no : ∀ b∈L,b.count≠1) :
    C.regularBlocks=[] ∨
    (∃ B,C.regularBlocks=[B] ∧ B.count=2 ∧
      ∃ D∈C.singularBlocks,D.count=3 ∧ ∀ E∈C.singularBlocks,E≠D→E.count=2) ∨
    ∃ B,C.regularBlocks=[B] ∧ B.count=3 ∧ ∀ D∈C.singularBlocks,D.count=2 := by
  have low := singular_block_at_least_two C
  have n := count_sites_constant_lower C.singularBlocks low
  rw [C.anchor_count.2] at n
  have s := C.split_cardinalities.2
  have rle : countSites C.regularBlocks≤3 := by omega
  have rl B (h : B∈C.regularBlocks) : 2≤B.count := by
    have b : B∈L := C.whole_reorder.symm.subset (List.mem_append_left _ h)
    have p := hp B b
    have q := no B b
    omega
  cases eq : C.regularBlocks with
  | nil => exact Or.inl rfl
  | cons B tail =>
    have p := rl B (by simp [eq])
    have t := count_sites_constant_lower tail (fun D dm=>rl D (by rw [eq];exact List.mem_cons_of_mem _ dm))
    rw [eq] at rle
    simp only [countSites] at rle
    have tn : tail=[] := List.length_eq_zero_iff.mp (by omega)
    subst tail
    rw [eq] at s
    simp only [countSites] at s
    by_cases b2 : B.count=2
    · exact Or.inr (Or.inl ⟨B,rfl,b2,component_one_excess _ low
        (by rw [C.anchor_count.2];omega)⟩)
    · have b3 : B.count=3 := by simp only [countSites] at rle;omega
      exact Or.inr (Or.inr ⟨B,rfl,b3,count_sites_constant_eq _ low (by rw [C.anchor_count.2];omega)⟩)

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
