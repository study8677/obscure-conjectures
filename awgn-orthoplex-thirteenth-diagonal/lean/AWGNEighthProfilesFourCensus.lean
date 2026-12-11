import AWGNEighthFourRayCensus
import AWGNIndexedRankWholeGeometry
import AWGNEighthDependentDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot codeGram Walk coordinates finSum CoordinateIndependent OriginData IndexedRank VectorBlock orthogBlocks ConnectedUnitBlock countSites gathered)

set_option maxHeartbeats 2000000 in
theorem eighth_dependent_profile_census {m d : Nat} {V : Fin m→Fin 4→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m))
    (ho : L.Pairwise orthogBlocks) (conn : ∀ B∈L,ConnectedUnitBlock B)
    (X : Fin m→Fin d→R) (u : Fin m→R) (up : ∀ i,0<u i)
    (G : ∀ i j,dot (X i) (X j)=(u i*u j)*dot (V i) (V j))
    (dep : ¬CoordinateIndependent X) (disc : ¬(∀ i j,Walk (codeGram X) i j)) (m4 : m=4) :
    (C.singularCount=2 ∧ C.regularBlocks=[] ∧ ∀ b∈C.singularBlocks,b.count=2) ∨
    (∃ A,C.singularBlocks=[A] ∧ A.count=3 ∧ countSites C.regularBlocks=1) ∨
    (∃ A,C.singularBlocks=[A] ∧ A.count=2 ∧ countSites C.regularBlocks=2) := by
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
      have nilFlat {D : List (VectorBlock R 4)} (T : D=[]) (U : OriginData V D) : U.flatten=[] := by subst D;cases U;rfl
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
  have absent (B : VectorBlock R 4) (H : L=[B]) : False := by
    apply disc
    have bc := conn B (by simp [H])
    let S : OriginData V [B] := H ▸ O
    have Sfull : S.flatten.Perm (List.finRange m) := by subst L;exact full
    clear_value S
    cases S with
    | cons ix he tail =>
      cases tail
      have sur i : ∃ j,ix j=i := by
        have M := Sfull.symm.subset (List.mem_finRange i)
        change i∈(List.ofFn ix++[]) at M
        rw [List.append_nil] at M
        exact List.mem_ofFn.mp M
      have transfer {i j} (P : Walk (codeGram B.vector) i j) : Walk (codeGram X) (ix i) (ix j) := by
        induction P with
        | zero => exact Walk.zero
        | @step i j W ne lt ih =>
          change dot (B.vector i) (B.vector j)<0 at lt
          rw [he,he] at lt
          have S : dot (X (ix i)) (X (ix j))<0 := by
            rw [G]
            have p := AwgnFieldToolkit.mul_pos (AwgnFieldToolkit.mul_pos (up (ix i)) (up (ix j))) (show 0< -(dot (V (ix i)) (V (ix j))) by grind only)
            grind only
          exact Walk.step ih (fun E=>by rw [E] at S;have A:=AwgnFieldProjection.dot_self_nonneg (X (ix j));grind only) S
      intro i j
      obtain ⟨a,rfl⟩ := sur i
      obtain ⟨b,rfl⟩ := sur j
      exact transfer (bc.conn a b)
  have len := full.length_eq
  rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange,m4] at len
  rcases AwgnFieldProjection.eighth_four_ray_disconnected_component_census C len ho
    (fun b bm=>(conn b bm).nonempty) absent sing with a|⟨_,A,as,⟨a,B,bs,b1⟩|⟨a,⟨B,bs,b2⟩|⟨B,D,bs,b1,d1⟩⟩⟩
  · exact Or.inl a
  · right;left;refine ⟨A,as,a,?_⟩;rw [bs];simp [countSites,b1]
  · right;right;refine ⟨A,as,a,?_⟩;rw [bs];simp [countSites,b2]
  · right;right;refine ⟨A,as,a,?_⟩;rw [bs];simp [countSites,b1,d1]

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
