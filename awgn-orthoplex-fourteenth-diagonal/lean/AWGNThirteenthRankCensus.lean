import OrderedFieldMovingOrigins
import AWGNThirteenthCensusArithmetic

namespace AwgnFieldProjection
set_option linter.unusedSectionVars false
variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

private theorem d13_singular_block_at_least_two {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) :
    ∀ B∈C.singularBlocks,2≤B.count := by
  induction C with
  | nil => simp [IndexedRank.singularBlocks]
  | cons K C ih =>
    cases K with
    | regular B hi => exact ih
    | singular W w hw mass ha unique ht =>
      intro B hm
      rcases List.mem_cons.mp hm with E|E
      · subst B
        exact (BlockRank.singular W w hw mass ha unique ht).rankLost_le_size
      · exact ih B E

private theorem d13_count_sites_constant_lower {d q : Nat} (L : List (VectorBlock R d))
    (h : ∀ b∈L,q≤b.count) : q*L.length≤countSites L := by
  induction L with
  | nil => simp [countSites]
  | cons B L ih =>
    have A := h B List.mem_cons_self
    have B' := ih (fun j hj=>h j (List.mem_cons_of_mem _ hj))
    simp only [List.length_cons,countSites,Nat.mul_add,Nat.mul_one]
    omega

private theorem d13_count_sites_constant_eq {d q : Nat} (L : List (VectorBlock R d))
    (h : ∀ b∈L,q≤b.count) (E : countSites L=q*L.length) : ∀ b∈L,b.count=q := by
  induction L with
  | nil => simp
  | cons B L ih =>
    have A := h B List.mem_cons_self
    have T (b : VectorBlock R d) (bm : b∈L) := h b (List.mem_cons_of_mem _ bm)
    have C := d13_count_sites_constant_lower L T
    simp only [List.length_cons,countSites,Nat.mul_add,Nat.mul_one] at E
    intro b bm
    rcases List.mem_cons.mp bm with J|J
    · subst b
      omega
    · exact ih T (by omega) b J

private theorem d13_component_one_excess {d : Nat} (L : List (VectorBlock R d))
    (lo : ∀ b∈L,2≤b.count) (eq : countSites L=2*L.length+1) :
    ∃ B∈L,B.count=3 ∧ ∀ D∈L,D≠B→D.count=2 := by
  induction L with
  | nil => simp [countSites] at eq
  | cons B tail ih =>
    have p : 2≤B.count := lo B List.mem_cons_self
    have lt : ∀ b∈tail,2≤b.count := fun b bm=>lo b (List.mem_cons_of_mem _ bm)
    have bd := d13_count_sites_constant_lower tail lt
    simp only [countSites,List.length_cons] at eq
    by_cases B2 : B.count=2
    · obtain ⟨D,dm,d3,h⟩ := ih lt (by omega)
      refine ⟨D,List.mem_cons_of_mem _ dm,d3,fun E Em nd=>?_⟩
      rcases List.mem_cons.mp Em with e|e
      · exact e ▸ B2
      · exact h E e nd
    · have B3 : B.count=3 := by omega
      have all := d13_count_sites_constant_eq tail lt (by omega)
      refine ⟨B,List.mem_cons_self,B3,fun D Dm ne=>?_⟩
      rcases List.mem_cons.mp Dm with h|h
      · exact False.elim (ne h)
      · exact all D h

private theorem d13_seventh_maximal_count_split {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hc : countSites L=2*C.singularCount+1)
    (hp : ∀ b∈L,0<b.count) (no : ∀ b∈L,b.count≠1) :
    C.regularBlocks=[] ∧ ∃ B∈C.singularBlocks,B.count=3 ∧
      ∀ D∈C.singularBlocks,D≠B→D.count=2 := by
  have low := d13_singular_block_at_least_two C
  have n := d13_count_sites_constant_lower C.singularBlocks low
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
  refine ⟨reg,d13_component_one_excess _ low ?_⟩
  rw [reg] at s
  simp only [countSites] at s
  rw [C.anchor_count.2]
  omega

private theorem d13_seventh_regular_small_split {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hc : countSites L=2*C.singularCount+3)
    (hp : ∀ b∈L,0<b.count) (no : ∀ b∈L,b.count≠1) :
    C.regularBlocks=[] ∨
    (∃ B,C.regularBlocks=[B] ∧ B.count=2 ∧
      ∃ D∈C.singularBlocks,D.count=3 ∧ ∀ E∈C.singularBlocks,E≠D→E.count=2) ∨
    ∃ B,C.regularBlocks=[B] ∧ B.count=3 ∧ ∀ D∈C.singularBlocks,D.count=2 := by
  have low := d13_singular_block_at_least_two C
  have n := d13_count_sites_constant_lower C.singularBlocks low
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
    have t := d13_count_sites_constant_lower tail (fun D dm=>rl D (by rw [eq];exact List.mem_cons_of_mem _ dm))
    rw [eq] at rle
    simp only [countSites] at rle
    have tn : tail=[] := List.length_eq_zero_iff.mp (by omega)
    subst tail
    rw [eq] at s
    simp only [countSites] at s
    by_cases b2 : B.count=2
    · exact Or.inr (Or.inl ⟨B,rfl,b2,d13_component_one_excess _ low
        (by rw [C.anchor_count.2];omega)⟩)
    · have b3 : B.count=3 := by simp only [countSites] at rle;omega
      exact Or.inr (Or.inr ⟨B,rfl,b3,d13_count_sites_constant_eq _ low (by rw [C.anchor_count.2];omega)⟩)
/-- The actual Gram decomposition has at most six extra null directions. -/
theorem thirteenth_rank_range {m k : Nat} {V : Fin m→Fin (k+13)→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (hc : countSites L=2*k+13)
    (ho : L.Pairwise orthogBlocks) :
    k≤C.singularCount ∧ C.singularCount≤k+6 := by
  obtain ⟨eq,lower,ind,_⟩ := C.kept_summary
  have rank := pairwise_orthogonal_blocks_dimension C.keptBlocks ind (C.kept_orthogonal ho)
  omega

theorem thirteenth_maximal_no_singleton {m d k : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (hc : countSites L=2*k+13)
    (s : C.singularCount=k+6) (hp : ∀ b∈L,0<b.count) (no : ∀ b∈L,b.count≠1) :
    C.regularBlocks=[] ∧ ∃ B∈C.singularBlocks,B.count=3 ∧
      ∀ D∈C.singularBlocks,D≠B→D.count=2 :=
  d13_seventh_maximal_count_split C (by omega) hp no

theorem thirteenth_penultimate_no_singleton {m d k : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (hc : countSites L=2*k+13)
    (s : C.singularCount=k+5) (hp : ∀ b∈L,0<b.count) (no : ∀ b∈L,b.count≠1) :
    C.regularBlocks=[] ∨
    (∃ B,C.regularBlocks=[B] ∧ B.count=2 ∧
      ∃ D∈C.singularBlocks,D.count=3 ∧ ∀ E∈C.singularBlocks,E≠D→E.count=2) ∨
    ∃ B,C.regularBlocks=[B] ∧ B.count=3 ∧ ∀ D∈C.singularBlocks,D.count=2 :=
  d13_seventh_regular_small_split C (by omega) hp no

private theorem d13_excess_mass {d : Nat} (L : List (VectorBlock R d))
    (lo : ∀ b∈L,2≤b.count) :
    (L.map (fun b=>b.count-2)).sum+2*L.length=countSites L := by
  induction L with
  | nil => rfl
  | cons B L ih =>
    have hb := lo B List.mem_cons_self
    have hr := ih (fun b bm=>lo b (List.mem_cons_of_mem _ bm))
    simp only [List.map_cons,List.sum_cons,List.length_cons,countSites]
    omega

/-- With no regular block and rank excess five, list the nonzero block excesses. -/
theorem thirteenth_rank_five_singular_excess {m d k : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (hc : countSites L=2*k+13)
    (s : C.singularCount=k+5) (reg : C.regularBlocks=[]) :
    let X := ((C.singularBlocks.map fun b=>b.count-2).filter (fun n=>decide (0<n)))
    X=[3] ∨ X=[1,2] ∨ X=[2,1] ∨ X=[1,1,1] := by
  let xs := C.singularBlocks.map (fun b=>b.count-2)
  have m := d13_excess_mass C.singularBlocks (d13_singular_block_at_least_two C)
  have len := C.anchor_count.2
  have sites := C.split_cardinalities.2
  rw [reg] at sites
  simp only [countSites, Nat.zero_add] at sites
  have total : xs.sum=3 := by dsimp [xs]; omega
  apply AwgnThirteenthScratch.positive_sum_three
  · intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  · rw [AwgnThirteenthScratch.sum_positive_filter]
    exact total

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
