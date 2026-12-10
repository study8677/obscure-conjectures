import AWGNEighthSevenEightHeavyCensus

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

theorem eighth_five_heavy_disconnected_census {m : Nat} {V : Fin m→Fin 4→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (ho : L.Pairwise orthogBlocks) (hp : ∀ b∈L,0<b.count)
    (five : countSites L=5) (disc : ∀ B,L≠[B]) :
    (∃ A B D,C.singularBlocks=[A,B] ∧ A.count=2 ∧ B.count=2 ∧
        C.regularBlocks=[D] ∧ D.count=1) ∨
    (∃ A B,C.singularBlocks=[A,B] ∧ C.regularBlocks=[] ∧
        ((A.count=3 ∧ B.count=2) ∨ (A.count=2 ∧ B.count=3))) ∨
    (∃ A,C.singularBlocks=[A] ∧
        ((A.count=4 ∧ countSites C.regularBlocks=1) ∨
         (A.count=3 ∧ countSites C.regularBlocks=2) ∨
         (A.count=2 ∧ countSites C.regularBlocks=3))) := by
  obtain ⟨ks,bs,ki,_⟩ := C.kept_summary
  have rank := pairwise_orthogonal_blocks_dimension C.keptBlocks ki (C.kept_orthogonal ho)
  have sp := C.split_cardinalities.2
  have pl := count_sites_constant_lower C.singularBlocks (singular_block_at_least_two C)
  rw [C.anchor_count.2] at pl
  have rp (b : VectorBlock R 4) (bm : b∈C.regularBlocks) : 0<b.count :=
    hp b (C.whole_reorder.symm.subset (List.mem_append_left _ bm))
  by_cases two : C.singularCount=2
  · have len := C.anchor_count.2.trans two
    obtain ⟨A,B,AB⟩ : ∃ A B,C.singularBlocks=[A,B] := by
      generalize E : C.singularBlocks=Q at len
      cases Q with
      | nil => simp at len
      | cons A T =>
        cases T with
        | nil => simp at len
        | cons B T =>
          cases T with
          | nil => exact ⟨A,B,rfl⟩
          | cons D T => simp at len
    have la := singular_block_at_least_two C A (by rw [AB];simp)
    have lb := singular_block_at_least_two C B (by rw [AB];simp)
    rw [AB] at sp
    simp only [countSites,Nat.add_zero] at sp
    by_cases empty : countSites C.regularBlocks=0
    · exact Or.inr (Or.inl ⟨A,B,AB,regular_empty_of_zero_sites _ rp empty,by omega⟩)
    · have one : countSites C.regularBlocks=1 := by omega
      obtain ⟨D,hD,d1⟩ : ∃ D,C.regularBlocks=[D] ∧ D.count=1 := by
        generalize E : C.regularBlocks=T at one rp
        cases T with
        | nil => simp [countSites] at one
        | cons D T =>
          have h := rp D List.mem_cons_self
          simp only [countSites] at one
          have K := regular_empty_of_zero_sites T (fun b hb=>rp _ (List.mem_cons_of_mem _ hb)) (by omega)
          subst T
          exact ⟨D,rfl,by omega⟩
      exact Or.inl ⟨A,B,D,AB,by omega,by omega,hD,d1⟩
  · have one : C.singularCount=1 := by omega
    have len := C.anchor_count.2.trans one
    obtain ⟨A,AS⟩ := List.length_eq_one_iff.mp len
    have lo := singular_block_at_least_two C A (by rw [AS];simp)
    rw [AS] at sp
    simp only [countSites,Nat.add_zero] at sp
    have notEmpty : countSites C.regularBlocks≠0 := by
      intro z
      have E := regular_empty_of_zero_sites _ rp z
      have P := C.whole_reorder
      rw [E,AS,List.nil_append] at P
      exact disc A (List.perm_singleton.mp P)
    exact Or.inr (Or.inr ⟨A,AS,by omega⟩)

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
