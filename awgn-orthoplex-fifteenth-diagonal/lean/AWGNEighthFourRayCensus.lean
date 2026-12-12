import AWGNSixthHeavyComponentCensus

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

private theorem fourRayRegularSmallFour {L : List (VectorBlock R 4)}
    (pos : ∀ b∈L, 0<b.count) (cap : countSites L≤2) :
    L=[] ∨ (∃ B,L=[B] ∧ (B.count=1 ∨ B.count=2)) ∨
      ∃ B D,L=[B,D] ∧ B.count=1 ∧ D.count=1 := by
  cases L with
  | nil => exact Or.inl rfl
  | cons B L =>
    have bp := pos B List.mem_cons_self
    cases L with
    | nil =>
      simp only [countSites] at cap
      exact Or.inr (Or.inl ⟨B,rfl,by omega⟩)
    | cons D L =>
      have dp := pos D (List.mem_cons_of_mem _ List.mem_cons_self)
      have sz : countSites L=0 := by
        simp only [countSites] at cap
        omega
      have empty : L=[] := by
        cases L with
        | nil => rfl
        | cons E T =>
          have EP := pos E (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          simp only [countSites] at sz
          omega
      subst L
      simp only [countSites] at cap
      exact Or.inr (Or.inr ⟨B,D,rfl,by omega,by omega⟩)

/-- A disconnected dependent four-ray family in four dimensions either has two
singular pairs, one singular triple plus a singleton, or a singular
pair plus two regular sites. Those two sites need not be orthogonal. -/
theorem eighth_four_ray_disconnected_component_census {m : Nat} {V : Fin m→Fin 4→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hc : countSites L=4) (_ho : L.Pairwise orthogBlocks) (hp : ∀ b∈L,0<b.count)
    (disc : ∀ B,L≠[B]) (sing : 0<C.singularCount) :
    (C.singularCount=2 ∧ C.regularBlocks=[] ∧ ∀ b∈C.singularBlocks,b.count=2) ∨
    (C.singularCount=1 ∧ ∃ A,C.singularBlocks=[A] ∧
      ((A.count=3 ∧ ∃ B,C.regularBlocks=[B] ∧ B.count=1) ∨
       (A.count=2 ∧ ((∃ B,C.regularBlocks=[B] ∧ B.count=2) ∨
                    ∃ B D,C.regularBlocks=[B,D] ∧ B.count=1 ∧ D.count=1)))) := by
  have h := singular_block_at_least_two C
  have hs := count_sites_constant_lower C.singularBlocks h
  rw [C.anchor_count.2] at hs
  have S := C.split_cardinalities.2
  by_cases two : C.singularCount=2
  · exact Or.inl ⟨two,sixth_rank_maximal_pair_split C (by omega) hp⟩
  have one : C.singularCount=1 := by omega
  have len : C.singularBlocks.length=1 := by rw [C.anchor_count.2,one]
  obtain ⟨A,hA⟩ := List.length_eq_one_iff.mp len
  have lo := singular_block_at_least_two C A (by rw [hA]; exact List.mem_cons_self)
  have sp := C.split_cardinalities.2
  rw [hA] at sp
  simp only [countSites,Nat.add_zero] at sp
  have rp (b : VectorBlock R 4) (bm : b∈C.regularBlocks) : 0<b.count :=
    hp b (C.whole_reorder.symm.subset (List.mem_append.mpr (Or.inl bm)))
  refine Or.inr ⟨one,A,hA,?_⟩
  rcases fourRayRegularSmallFour rp (show countSites C.regularBlocks≤2 by omega) with z|⟨B,eq,sz⟩|⟨B,D,eq,sB,sD⟩
  · exfalso
    have P := C.whole_reorder
    rw [hA,z,List.nil_append] at P
    exact disc A (List.perm_singleton.mp P)
  · rw [eq] at sp
    simp only [countSites,Nat.add_zero] at sp
    rcases sz with s|s
    · exact Or.inl ⟨by omega,B,eq,s⟩
    · exact Or.inr ⟨by omega,Or.inl ⟨B,eq,s⟩⟩
  · rw [eq] at sp
    simp only [countSites,Nat.add_zero] at sp
    exact Or.inr ⟨by omega,Or.inr ⟨B,D,eq,sB,sD⟩⟩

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
