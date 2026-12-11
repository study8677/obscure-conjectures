import AWGNSeventhStructure

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

theorem eighth_rank_branches {m d k : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hc : countSites L=d+k) (hd : d≤k+8) (ho : L.Pairwise orthogBlocks) :
    C.singularCount=k ∨ C.singularCount=k+1 ∨ C.singularCount=k+2 ∨
      C.singularCount=k+3 ∨ C.singularCount=k+4 := by
  obtain ⟨H,S,hi,_⟩ := C.kept_summary
  have W := pairwise_orthogonal_blocks_dimension C.keptBlocks hi (C.kept_orthogonal ho)
  omega

theorem regular_site_count_above_or_zero {d : Nat} (L : List (VectorBlock R d))
    (lo : ∀ b∈L,2≤b.count) : countSites L=0 ∨ 2≤countSites L := by
  cases L with
  | nil => exact Or.inl rfl
  | cons b L =>
    have blo := lo b List.mem_cons_self
    exact Or.inr (by simp only [countSites];omega)

theorem regular_site_count_le_excess {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (e : Nat)
    (hc : countSites L=2*C.singularCount+e) :
    countSites C.regularBlocks≤e := by
  have b := count_sites_constant_lower C.singularBlocks (singular_block_at_least_two C)
  rw [C.anchor_count.2] at b
  have c := C.split_cardinalities.2
  omega

theorem regular_empty_of_zero_sites {d : Nat} (L : List (VectorBlock R d))
    (p : ∀ b∈L,0<b.count) (z : countSites L=0) : L=[] := by
  cases L with
  | nil => rfl
  | cons b L =>
    have h := p b List.mem_cons_self
    simp only [countSites] at z
    omega

theorem eighth_regular_counts {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hc : countSites L=2*C.singularCount+4)
    (hp : ∀ b∈L,0<b.count) (ns : ∀ b∈L,b.count≠1) :
    C.regularBlocks=[] ∨ (2≤countSites C.regularBlocks ∧ countSites C.regularBlocks≤4) := by
  have hlo b (bm : b∈C.regularBlocks) : 2≤b.count := by
    have hm := C.whole_reorder.symm.subset (List.mem_append_left _ bm)
    have P := hp b hm
    have Q := ns b hm
    omega
  rcases regular_site_count_above_or_zero C.regularBlocks hlo with h|h
  · exact Or.inl (regular_empty_of_zero_sites _ (fun b bm=>by have H := hlo b bm;omega) h)
  · exact Or.inr ⟨h,regular_site_count_le_excess C 4 hc⟩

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
