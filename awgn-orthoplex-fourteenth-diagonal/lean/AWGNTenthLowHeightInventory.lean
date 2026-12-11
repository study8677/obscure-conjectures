import AWGNTenthAfterAllSeven
import AWGNIndexedRankWholeGeometry
import AWGNEighthDependentDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot codeGram Walk coordinates finSum CoordinateIndependent OriginData IndexedRank VectorBlock orthogBlocks ConnectedUnitBlock countSites gathered)

set_option maxHeartbeats 11000000 in
theorem dependent_gram_transfer_forces_singular_component {m d e : Nat} {V : Fin m→Fin e→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (ho : L.Pairwise orthogBlocks)
    (X : Fin m→Fin d→R) (u : Fin m→R) (up : ∀ i,0<u i)
    (G : ∀ i j,dot (X i) (X j)=(u i*u j)*dot (V i) (V j))
    (dep : ¬CoordinateIndependent X) : 0<C.singularCount := by
  classical
  have counter (iv : CoordinateIndependent V) : CoordinateIndependent X := by
    intro c cz i
    let e := fun i=>u i*c i
    have H j := (AwgnFieldProjection.codeGram_kernel_iff X c).mpr cz j
    have K j : u j*AwgnFieldProjection.matVec (codeGram V) e j=0 := by
      have E : (fun i=>dot (X j) (X i)*c i)=(fun i=>u j*(dot (V j) (V i)*e i)) := by
        funext i
        rw [G]
        dsimp [e];grind only
      have L := H j
      change finSum (fun i=>dot (X j) (X i)*c i)=0 at L
      rw [E,AwgnFieldProjection.finSum_scale] at L
      exact L
    have Z j : AwgnFieldProjection.matVec (codeGram V) e j=0 := by
      have D := AwgnFieldToolkit.div_mul_cancel (a:=1) (show u j≠0 by have P:=up j;grind only)
      have H := congrArg (fun r:R=>(1/u j)*r) (K j)
      grind only
    have A := iv e ((AwgnFieldProjection.codeGram_kernel_iff V e).mp Z) i
    have D := AwgnFieldToolkit.div_mul_cancel (a:=1) (show u i≠0 by have P:=up i;grind only)
    have H := congrArg (fun r:R=>(1/u i)*r) A
    dsimp [e] at H
    grind only
  have sing : 0<C.singularCount := by
    by_cases h : 0<C.singularCount
    · exact h
    · exfalso
      apply dep
      apply counter
      have zl : C.singularBlocks.length=0 := by rw [C.anchor_count.2];omega
      have zs : C.singularBlocks=[] := List.length_eq_zero_iff.mp zl
      have nilFlat {D : List (VectorBlock R e)} (T : D=[]) (U : OriginData V D) : U.flatten=[] := by subst D;cases U;rfl
      have sz := nilFlat zs C.singularOrigins
      obtain ⟨perm,orth,reg,_⟩ := indexed_rank_whole_geometry C ho
      rw [sz,List.append_nil] at perm
      have fp := perm.symm.trans full
      have len := fp.length_eq
      rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at len
      let p : Fin m→Fin m := fun i=>C.regularOrigins.orderedIx (Fin.cast len.symm i)
      have P : List.ofFn p=C.regularOrigins.flatten := by
        rw [←C.regularOrigins.orderedIx_list]
        exact ofFn_fin_cast _ _
      have pi := injective_ofFn_nodup p (P.symm ▸ fp.symm.nodup (List.nodup_finRange m))
      have ps i : ∃ j,p j=i := by
        have E := fp.symm.subset (List.mem_finRange i)
        rw [←P] at E
        exact List.mem_ofFn.mp E
      let q := fun i=>Classical.choose (ps i)
      have pq i : p (q i)=i := Classical.choose_spec (ps i)
      have qp i : q (p i)=i := pi _ _ (pq (p i))
      have Oi := AwgnFieldProjection.independent_gathered C.regularBlocks reg (by simpa only [zs,List.append_nil] using orth)
      have OV : CoordinateIndependent (fun i=>V (p i)) := by
        have E i : V (p i)=gathered C.regularBlocks (Fin.cast len.symm i) :=
          (C.regularOrigins.orderedIx_gathered _).symm
        rw [funext E]
        exact independent_rows_cast len.symm _ Oi
      have J := coordinate_independent_reindex (fun i=>V (p i)) q p pq qp OV
      simpa only [pq] using J
  exact sing

theorem codim_five_low_height_profile_classes {m : Nat} {V : Fin m→Fin 5→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (ort : L.Pairwise orthogBlocks) (pos : ∀ b∈L,0<b.count)
    (hm : countSites L≤6) (sing : 0<C.singularCount) :
    (C.singularCount=1 ∧ ∃ A,C.singularBlocks=[A] ∧ 2≤A.count ∧
      A.count+countSites C.regularBlocks=countSites L) ∨
    (C.singularCount=2 ∧ ∃ A B,C.singularBlocks=[A,B] ∧ 2≤A.count ∧ 2≤B.count ∧
      A.count+B.count+countSites C.regularBlocks=countSites L) ∨
    (C.singularCount=3 ∧ countSites L=6 ∧ C.regularBlocks=[] ∧
      ∀ A∈C.singularBlocks,A.count=2) := by
  have bound := AwgnFieldProjection.codim_five_heavy_size_bound C ort
  have split := C.split_cardinalities.2
  have anchor := C.anchor_count.2
  have lp b (bm : b∈C.regularBlocks) : 0<b.count :=
    pos b (C.whole_reorder.symm.subset (List.mem_append_left _ bm))
  by_cases U : C.singularCount=1
  · left;refine ⟨U,?_⟩
    have len : C.singularBlocks.length=1 := anchor.trans U
    generalize E : C.singularBlocks=D at len
    cases D with
    | nil => simp at len
    | cons A tail =>
      have t : tail.length=0 := by simp only [List.length_cons] at len;omega
      have rt := List.length_eq_zero_iff.mp t
      subst tail
      have ap := AwgnFieldProjection.singular_block_at_least_two C A (by rw [E];simp)
      rw [E] at split
      simp only [countSites] at split
      exact ⟨A,rfl,ap,by omega⟩
  right
  by_cases U' : C.singularCount=2
  · left;refine ⟨U',?_⟩
    have len : C.singularBlocks.length=2 := anchor.trans U'
    generalize E : C.singularBlocks=D at len
    cases D with
    | nil => simp at len
    | cons A tail =>
      cases tail with
      | nil => simp at len
      | cons B tail =>
        have t : tail.length=0 := by simp only [List.length_cons] at len;omega
        have rt := List.length_eq_zero_iff.mp t
        subst tail
        have ap := AwgnFieldProjection.singular_block_at_least_two C A (by rw [E];simp)
        have bp := AwgnFieldProjection.singular_block_at_least_two C B (by rw [E];simp)
        rw [E] at split
        simp only [countSites] at split
        exact ⟨A,B,rfl,ap,bp,by omega⟩
  · right
    have sc : C.singularCount=3 := by omega
    have rg := AwgnFieldProjection.regular_site_count_le_excess C 0 (by omega)
    refine ⟨sc,by omega,AwgnFieldProjection.regular_empty_of_zero_sites _ lp (by omega),?_⟩
    apply AwgnFieldProjection.count_sites_constant_eq _ (AwgnFieldProjection.singular_block_at_least_two C)
    omega

end AwgnCompletion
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
