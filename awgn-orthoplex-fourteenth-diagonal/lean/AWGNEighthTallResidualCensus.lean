import AWGNEighthSevenEightHeavyCensus

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

set_option maxHeartbeats 3800000 in
/-- Once all height-five profiles are removed, this is the exact count-level
inventory of heavy block shapes left by the eighth-diagonal rank argument. -/
theorem eighth_tall_residual_census {m : Nat} {V : Fin m→Fin 4→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (ho : L.Pairwise orthogBlocks) (hp : ∀ b∈L,0<b.count)
    (lo : 6≤m) (hi : m≤8) (hf : O.flatten.Perm (List.finRange m))
    (notSpan : ¬(C.regularBlocks=[] ∧ C.singularBlocks.length+4=m ∧ 6≤m)) :
    (m=6 ∧ C.singularCount=3 ∧ C.regularBlocks=[] ∧ ∀ B∈C.singularBlocks,B.count=2) ∨
    (m=6 ∧ ∃ A B,C.singularBlocks=[A,B] ∧
      ((A.count=2 ∧ B.count=2 ∧ countSites C.regularBlocks=2) ∨
       (((A.count=2 ∧ B.count=3) ∨ (A.count=3 ∧ B.count=2)) ∧ countSites C.regularBlocks=1))) ∨
    (m=7 ∧ C.singularCount=3 ∧ ∃ D,C.regularBlocks=[D] ∧ D.count=1 ∧ ∀ B∈C.singularBlocks,B.count=2) := by
  have ct := (origin_flatten_length O).symm.trans hf.length_eq
  rw [List.length_finRange] at ct
  obtain ⟨sev,eig⟩ := eighth_seven_eight_heavy_census C ho hp
  by_cases H6 : m=6
  · rcases eighth_six_heavy_census C ho hp (ct.trans H6) with ⟨hs,hr,ha⟩|⟨hs,br,hr⟩
    · exact Or.inl ⟨H6,hs,hr,ha⟩
    · have len : C.singularBlocks.length=2 := C.anchor_count.2.trans hs
      have rs : 0<countSites C.regularBlocks := by
        rcases hr with hr|hr
        · exact False.elim (notSpan ⟨hr,by omega,lo⟩)
        · exact hr
      have eq := C.split_cardinalities.2
      generalize HE : C.singularBlocks=S at len
      cases S with
      | nil => simp at len
      | cons A T =>
        cases T with
        | nil => simp at len
        | cons B U =>
          have ul : U.length=0 := by simp only [List.length_cons] at len;omega
          have ue := List.length_eq_zero_iff.mp ul
          subst U
          have ap := singular_block_at_least_two C A (by rw [HE];simp)
          have bp := singular_block_at_least_two C B (by rw [HE];simp)
          rw [HE] at eq
          simp only [countSites] at eq
          exact Or.inr (Or.inl ⟨H6,A,B,rfl,by omega⟩)
  · by_cases H7 : m=7
    · obtain ⟨hs,res⟩ := sev (ct.trans H7)
      rcases res with zero|rest
      · have len := C.anchor_count.2
        exact False.elim (notSpan ⟨zero,by omega,lo⟩)
      · exact Or.inr (Or.inr ⟨H7,hs,rest⟩)
    · have H8 : m=8 := by omega
      obtain ⟨hs,hr,_⟩ := eig (ct.trans H8)
      have len := C.anchor_count.2
      exact False.elim (notSpan ⟨hr,by omega,lo⟩)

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
