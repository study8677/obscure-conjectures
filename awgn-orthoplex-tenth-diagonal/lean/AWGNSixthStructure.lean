import AWGNFifthDiagonalStructure

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

/-- A one-site component supplies an orthogonal site, even if other
regular components are present. -/
theorem component_singleton_site {m d : Nat} {V : Fin m→Fin d→R} {L}
    (O : OriginData V L) (ho : L.Pairwise orthogBlocks)
    (B : VectorBlock R d) (bm : B∈L) (bc : B.count=1) :
    ∃ i∈O.flatten,∀ j∈O.flatten,j≠i→dot (V j) (V i)=0 := by
  induction O with
  | nil => simp at bm
  | @cons D L ix hx tail ih =>
    obtain ⟨hD,hL⟩ := List.pairwise_cons.mp ho
    rcases List.mem_cons.mp bm with e|e
    · subst B
      let p : Fin D.count := Fin.cast bc.symm (0:Fin 1)
      refine ⟨ix p,by exact List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨p,rfl⟩)),?_⟩
      intro j hj ne
      rw [OriginData.flatten,List.mem_append,List.mem_ofFn] at hj
      rcases hj with ⟨a,ha⟩|hj
      · have ae : a=p := by apply Fin.ext;have h:=a.isLt;have g:=p.isLt;omega
        exact False.elim (ne (ha.symm.trans (congrArg ix ae)))
      · obtain ⟨b,hb,k,hk⟩ := origin_mem_recovers tail j hj
        rw [←hk,←hx,dot_comm]
        exact hD b hb p k
    · obtain ⟨i,im,ii⟩ := ih hL e
      refine ⟨i,List.mem_append.mpr (Or.inr im),?_⟩
      intro j hj ne
      rw [OriginData.flatten,List.mem_append,List.mem_ofFn] at hj
      rcases hj with ⟨a,ha⟩|hj
      · obtain ⟨b,hb,k,hk⟩ := origin_mem_recovers tail i im
        rw [←ha,←hx,←hk]
        exact hD b hb a k
      · exact ii j hj ne

theorem sixth_rank_branches {m d k : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hc : countSites L=d+k) (hd : d≤k+6) (ho : L.Pairwise orthogBlocks) :
    C.singularCount=k ∨ C.singularCount=k+1 ∨ C.singularCount=k+2 ∨ C.singularCount=k+3 := by
  obtain ⟨H,S,hi,_⟩ := C.kept_summary
  have W := pairwise_orthogonal_blocks_dimension C.keptBlocks hi (C.kept_orthogonal ho)
  omega

theorem sixth_rank_maximal_pair_split {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hc : countSites L=2*C.singularCount)
    (hp : ∀ b∈L,0<b.count) :
    C.regularBlocks=[] ∧ ∀ b∈C.singularBlocks,b.count=2 := by
  have h := singular_block_at_least_two C
  have hs := count_sites_constant_lower C.singularBlocks h
  have len := C.anchor_count.2
  rw [len] at hs
  have p := C.split_cardinalities.2
  have z : countSites C.regularBlocks=0 := by omega
  refine ⟨?_,count_sites_constant_eq _ h (by omega)⟩
  cases E : C.regularBlocks with
  | nil => rfl
  | cons B L =>
    have bm : B∈C.regularBlocks := by simp [E]
    have pos := hp B (C.whole_reorder.symm.subset (List.mem_append.mpr (Or.inl bm)))
    rw [E] at z
    simp only [countSites] at z
    omega

theorem sixth_rank_regular_two_split {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hc : countSites L=2*C.singularCount+2)
    (hp : ∀ b∈L,0<b.count)
    (no : ∀ b∈L,b.count≠1) :
    C.regularBlocks=[] ∨
      ∃ B,C.regularBlocks=[B] ∧ B.count=2 ∧ ∀ b∈C.singularBlocks,b.count=2 := by
  have h := singular_block_at_least_two C
  have hs := count_sites_constant_lower C.singularBlocks h
  have len := C.anchor_count.2
  rw [len] at hs
  have p := C.split_cardinalities.2
  have ub : countSites C.regularBlocks≤2 := by omega
  have hR b (bm : b∈C.regularBlocks) : 2≤b.count := by
    have H := C.whole_reorder.symm.subset (List.mem_append.mpr (Or.inl bm))
    have A := hp b H
    have Q := no b H
    omega
  have nr := count_sites_constant_lower C.regularBlocks hR
  cases E : C.regularBlocks with
  | nil => exact Or.inl rfl
  | cons B L =>
    have bk := hR B (by simp [E])
    rw [E] at nr ub p
    simp only [List.length_cons,countSites] at nr ub p
    have z : L.length=0 := by omega
    have D := List.length_eq_zero_iff.mp z
    subst L
    simp only [countSites] at p ub
    exact Or.inr ⟨B,rfl,by omega,count_sites_constant_eq _ h (by omega)⟩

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
