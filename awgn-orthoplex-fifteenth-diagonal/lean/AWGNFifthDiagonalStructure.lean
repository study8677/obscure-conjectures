import AWGNSingletonDeletionEnergy

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

theorem fifth_rank_branches {m d k : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hc : countSites L=d+k) (hd : d≤k+5) (ho : L.Pairwise orthogBlocks) :
    C.singularCount=k ∨ C.singularCount=k+1 ∨ C.singularCount=k+2 := by
  obtain ⟨H,S,hi,_⟩ := C.kept_summary
  have W := pairwise_orthogonal_blocks_dimension C.keptBlocks hi (C.kept_orthogonal ho)
  omega

theorem singular_block_at_least_two {m d : Nat} {V : Fin m→Fin d→R} {L}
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

theorem count_sites_constant_lower {d q : Nat} (L : List (VectorBlock R d))
    (h : ∀ b∈L,q≤b.count) : q*L.length≤countSites L := by
  induction L with
  | nil => simp [countSites]
  | cons B L ih =>
    have A := h B List.mem_cons_self
    have B' := ih (fun j hj=>h j (List.mem_cons_of_mem _ hj))
    simp only [List.length_cons,countSites,Nat.mul_add,Nat.mul_one]
    omega

theorem count_sites_constant_eq {d q : Nat} (L : List (VectorBlock R d))
    (h : ∀ b∈L,q≤b.count) (E : countSites L=q*L.length) : ∀ b∈L,b.count=q := by
  induction L with
  | nil => simp
  | cons B L ih =>
    have A := h B List.mem_cons_self
    have T (b : VectorBlock R d) (bm : b∈L) := h b (List.mem_cons_of_mem _ bm)
    have C := count_sites_constant_lower L T
    simp only [List.length_cons,countSites,Nat.mul_add,Nat.mul_one] at E
    intro b bm
    rcases List.mem_cons.mp bm with J|J
    · subst b
      omega
    · exact ih T (by omega) b J

/-- Exactly one position in a minimum-size list carries one extra site. -/
theorem count_sites_constant_one_extra {d q : Nat} (L : List (VectorBlock R d))
    (h : ∀ b∈L,q≤b.count) (E : countSites L=q*L.length+1) :
    ∃ P B Q,L=P++B::Q ∧ B.count=q+1 ∧ ∀ b∈P++Q,b.count=q := by
  induction L with
  | nil => simp [countSites] at E
  | cons B L ih =>
    have A := h B List.mem_cons_self
    have T (b : VectorBlock R d) (bm : b∈L) := h b (List.mem_cons_of_mem _ bm)
    have C := count_sites_constant_lower L T
    simp only [List.length_cons,countSites,Nat.mul_add,Nat.mul_one] at E
    by_cases J : B.count=q
    · obtain ⟨P,A,Q,K,H,bound⟩ := ih T (by omega)
      refine ⟨B::P,A,Q,by simp [K],H,?_⟩
      intro b bm
      rcases List.mem_cons.mp bm with H'|H'
      · simpa only [H'] using J
      · exact bound b H'
    · have Z : ∀ b∈L,b.count=q := count_sites_constant_eq L T (by omega)
      exact ⟨[],B,L,rfl,by omega,Z⟩

/-- At fifth-diagonal maximal singular count the sole extra site is
either an isolated regular vertex or belongs to one singular triple. -/
theorem fifth_rank_single_extra {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (h : countSites L=2*C.singularCount+1)
    (hc : ∀ b∈L,0<b.count) :
    (countSites C.regularBlocks=1 ∧ ∀ b∈C.singularBlocks,b.count=2) ∨
      (C.regularBlocks=[] ∧ ∃ P B Q,C.singularBlocks=P++B::Q ∧ B.count=3 ∧
        ∀ b∈P++Q,b.count=2) := by
  have hs := singular_block_at_least_two C
  have hcR (b : VectorBlock R d) (H : b∈C.regularBlocks) : 0<b.count :=
    hc b (C.whole_reorder.symm.subset (List.mem_append.mpr (Or.inl H)))
  have bs := count_sites_constant_lower C.singularBlocks hs
  have lc := C.anchor_count.2
  have j := C.split_cardinalities.2
  rw [lc] at bs
  by_cases E : countSites C.regularBlocks=0
  · right
    have Z : C.regularBlocks=[] := by
      cases F : C.regularBlocks with
      | nil => rfl
      | cons B L =>
        have Q := hcR B (by simp [F])
        rw [F] at E
        simp only [countSites] at E
        omega
    exact ⟨Z,count_sites_constant_one_extra C.singularBlocks hs (by rw [lc];omega)⟩
  · left
    have Z : countSites C.regularBlocks=1 := by omega
    exact ⟨Z,count_sites_constant_eq C.singularBlocks hs (by rw [lc];omega)⟩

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
