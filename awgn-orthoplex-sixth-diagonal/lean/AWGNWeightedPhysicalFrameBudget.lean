import AWGNWeightedFrameRealization

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot IndexedRank OriginData orthogBlocks countSites coordinates)

theorem singular_pair_affine_frame_budget {m d : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (K : R) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K) :
    ∃ τ:R,0<τ ∧ ∃ N,∀ t,N≤t→
      ∀ B∈centroidBlocks C,∀ D∈centroidBlocks C,B≠D→∀ (c : Fin B.n→R) (e : Fin D.n→R),
      let a := coordinates (affineDifferences (B.points X t)) c
      let b := coordinates (affineDifferences (D.points X t)) e
      let E := K-(T t*T t)*dot (B.center X t) (D.center X t)
      0≤E ∧
      realAbs ((T t*T t)*dot a (D.center X t))≤coordSize c*(E/τ) ∧
      realAbs ((T t*T t)*dot a b)≤coordSize c*coordSize e*(2*(E/τ)) := by
  let W := fun t i=>X t (C.regularOrigins.orderedIx i)
  let Y := fun t i=>movingResidual W (fun t=>X t i) t
  have hz : countSites C.regularBlocks=0 := by simp [reg,countSites]
  have yx : Y=X := by
    funext t i
    exact moving_residual_no_registered_axes W (fun t=>X t i) hz t
  obtain ⟨δ,hd,N,H⟩ := centroid_weight_common_floor C X hX ho
  change ∀ t,N≤t→∀ B∈centroidBlocks C,∀ i,δ≤B.weight Y t i at H
  rw [yx] at H
  let τ := δ*δ
  refine ⟨τ,AwgnFieldToolkit.mul_pos hd hd,N,fun t ht B bm D dm ne c e=>?_⟩
  have BN := H t ht B bm
  have DN := H t ht D dm
  have zp i : 0≤D.weight X t i := AwgnFieldToolkit.le_trans (AwgnFieldToolkit.le_of_lt hd) (DN i)
  have hτ i j : τ≤B.weight X t i*D.weight X t j := by
    exact AwgnFieldToolkit.le_trans
      (AwgnFieldToolkit.mul_le_mul_of_nonneg_left (DN j) (AwgnFieldToolkit.le_of_lt hd))
      (AwgnFieldToolkit.mul_le_mul_of_nonneg_right (BN i) (zp j))
  have S := singular_only_centroid_sites_nodup C reg hfull
  have Q := convex_block_frame_budget (B.points X t) (D.points X t)
    (B.weight X t) (D.weight X t) c e (T t*T t) K τ
    (moving_affine_centroid_weights (B.points X) t).1
    (moving_affine_centroid_weights (D.points X) t).1
    zp (AwgnFieldToolkit.mul_pos hd hd) hτ
    (fun i j=>cap t _ _ (two_centroid_blocks_disjoint _ S B D bm dm ne i j))
  have BE := (moving_affine_centroid_weights (B.points X) t).2
  have DE := (moving_affine_centroid_weights (D.points X) t).2
  change coordinates (B.points X t) (B.weight X t)=B.center X t at BE
  change coordinates (D.points X t) (D.weight X t)=D.center X t at DE
  simpa only [BE,DE] using Q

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
