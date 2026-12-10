import AWGNPlanarFiveOptimum

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

theorem rank_branches_fourth_diagonal {m d k : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hc : countSites L=d+k) (hg : d≤k+4) (ho : L.Pairwise orthogBlocks) :
    C.singularCount=k ∨ C.singularCount=k+1 ∨ C.singularCount=k+2 := by
  obtain ⟨H,S,hi,_⟩ := C.kept_summary
  have W := pairwise_orthogonal_blocks_dimension C.keptBlocks hi (C.kept_orthogonal ho)
  omega

theorem saturated_rank_has_only_pairs {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (h : countSites L=2*C.singularCount)
    (hn : ∀ B∈L,0<B.count) :
    C.regularBlocks=[] ∧ ∀ B∈L,B.count=2 := by
  induction C with
  | nil => simp [IndexedRank.regularBlocks]
  | @cons B L ix hx tail K C ih =>
    have D := K.rankLost_le_size
    have S := C.kept_summary.2.1
    have hB : 0<B.count := hn B List.mem_cons_self
    have hL : ∀ D∈L,0<D.count := fun D hd=>hn D (List.mem_cons_of_mem _ hd)
    have p : B.count=2*K.rankLost := by
      change B.count+countSites L=2*(K.rankLost+C.singularCount) at h
      omega
    have q : countSites L=2*C.singularCount := by
      change B.count+countSites L=2*(K.rankLost+C.singularCount) at h
      omega
    obtain ⟨hEmpty,T⟩ := ih q hL
    cases K with
    | regular B hi =>
      change B.count=0 at p
      omega
    | singular W w hw hm hd hu ht =>
      constructor
      · exact hEmpty
      · intro D hin
        rcases List.mem_cons.mp hin with eq|mem
        · subst D
          exact p
        · exact T D mem

theorem fourth_diagonal_third_branch_only_pairs {m d k : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (hc : countSites L=d+k)
    (hd : d≤k+4) (h : C.singularCount=k+2) (hconn : ∀ B∈L,ConnectedUnitBlock B) :
    d=k+4 ∧ C.regularBlocks=[] ∧ ∀ B∈L,B.count=2 := by
  have S := C.kept_summary.2.1
  have E : d=k+4 := by omega
  exact ⟨E,saturated_rank_has_only_pairs C (by omega) (fun B hB=>(hconn B hB).nonempty)⟩

theorem unrestricted_components {m d : Nat} (V : Fin m→Fin d→R)
    (hu : ∀ i,dot (V i) (V i)=1) (hz : ∀ i j,i≠j→dot (V i) (V j)≤0) :
    ∃ L : List (VectorBlock R d), ∃ O : OriginData V L,
      O.flatten.Perm (List.finRange m) ∧ (∀ b∈L,ConnectedUnitBlock b) ∧ L.Pairwise orthogBlocks := by
  obtain ⟨L,hL,hC,ho,hX⟩ := partition_neg_components V hu hz (List.finRange m)
    (List.nodup_finRange m) (fun _ j _ _=>List.mem_finRange j)
  rw [List.length_finRange] at hL
  obtain ⟨O⟩ := origin_data_exists V L (fun b hb=>by
    obtain ⟨ix,_,hix⟩ := hX b hb
    exact ⟨ix,hix⟩)
  have hlen := (origin_flatten_length O).trans hL
  exact ⟨L,O,full_index_list_perm O.flatten hlen (origin_flatten_nodup O hu hC ho),hC,ho⟩
 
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
