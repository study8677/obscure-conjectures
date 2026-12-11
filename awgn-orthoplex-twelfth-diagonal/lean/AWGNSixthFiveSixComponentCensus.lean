import AWGNSixthHeavyComponentCensus
import AWGNFourRayCensusFromProfiles

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

/-- At five or six nonacute sites in dimension three, the rank deficit
forces respectively two or three nontrivial singular components. -/
theorem sixth_five_six_component_census {m : Nat} {V : Fin m→Fin 3→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (ho : L.Pairwise orthogBlocks) (hp : ∀ b∈L,0<b.count) :
    (countSites L=5 →
      C.singularCount=2 ∧
      ((∃ A B D,C.singularBlocks=[A,B] ∧ A.count=2 ∧ B.count=2 ∧
        C.regularBlocks=[D] ∧ D.count=1) ∨
       (∃ A B,C.singularBlocks=[A,B] ∧ C.regularBlocks=[] ∧
         ((A.count=3 ∧ B.count=2) ∨ (A.count=2 ∧ B.count=3))))) ∧
    (countSites L=6 →
      C.singularCount=3 ∧ C.regularBlocks=[] ∧ ∀ B∈C.singularBlocks,B.count=2) := by
  obtain ⟨ks,bs,ki,_⟩ := C.kept_summary
  have rank := pairwise_orthogonal_blocks_dimension C.keptBlocks ki (C.kept_orthogonal ho)
  have sp := C.split_cardinalities.2
  have rp (b : VectorBlock R 3) (bm : b∈C.regularBlocks) : 0<b.count :=
    hp b (C.whole_reorder.symm.subset (List.mem_append.mpr (Or.inl bm)))
  have rest (l : List (VectorBlock R 3)) (p : ∀ b∈l,0<b.count) : countSites l=0 → l=[] := by
    intro z
    cases l with
    | nil => rfl
    | cons B T =>
      have P := p B List.mem_cons_self
      simp only [countSites] at z
      omega
  constructor
  · intro n
    have sEq : C.singularCount=2 := by omega
    have len : C.singularBlocks.length=2 := C.anchor_count.2.trans sEq
    obtain ⟨A,B,AB⟩ : ∃ A B,C.singularBlocks=[A,B] := by
      generalize E : C.singularBlocks = T at len
      cases T with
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
    refine ⟨sEq,?_⟩
    by_cases empty : countSites C.regularBlocks=0
    · right
      have reg := rest C.regularBlocks rp empty
      exact ⟨A,B,AB,reg,by omega⟩
    · left
      have one : countSites C.regularBlocks=1 := by omega
      obtain ⟨D,hD,d1⟩ : ∃ D,C.regularBlocks=[D] ∧ D.count=1 := by
        generalize E : C.regularBlocks=T at one rp
        cases T with
        | nil => simp [countSites] at one
        | cons D T =>
          have h := rp D List.mem_cons_self
          simp only [countSites] at one
          have K := rest T (fun b hb=>rp _ (List.mem_cons_of_mem _ hb)) (by omega)
          subst T
          exact ⟨D,rfl,by omega⟩
      exact ⟨A,B,D,AB,by omega,by omega,hD,d1⟩
  · intro n
    have sEq : C.singularCount=3 := by omega
    exact ⟨sEq,sixth_rank_maximal_pair_split C (by omega) hp⟩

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
