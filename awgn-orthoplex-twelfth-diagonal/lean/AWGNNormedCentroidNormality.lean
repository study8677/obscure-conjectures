import AWGNWeightedBlockAxisSlack

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum finSum_scale
  IndexedRank OriginData orthogBlocks)

theorem normalized_centroid_limit_orthogonal_to_other_block {a b d : Nat}
    (X : Nat→Fin a→Fin d→R) (Y : Nat→Fin b→Fin d→R) (Y₀ : Fin b→Fin d→R)
    (T normW : Nat→R) (normW₀ : R) (l0 : ∀ t,0≤normW t) (lL : RealConverges normW normW₀) (v : Fin d→R) (p : Nat→Fin a→R) (q : Fin b→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (hY : ∀ i j,RealConverges (fun t=>Y t i j) (Y₀ i j))
    (mass : ∀ t,finSum (p t)=1) (hP : ∃ N,∀ t,N≤t→∀ i,0≤p t i)
    (qp : ∀ i,0<q i) (qdep : ∀ j,coordinates Y₀ q j=0)
    (cap : ∀ t i j,(T t*T t)*dot (X t i) (Y t j)≤K)
    (hc : ∀ j,RealConverges (fun t=>normW t*T t*coordinates (X t) (p t) j) (v j)) :
    ∀ i,dot v (Y₀ i)=0 := by
  apply positive_block_polar_forces_orthogonality Y₀ v q qp qdep
  intro i
  have H := limit_dot (fun t j=>normW t*T t*coordinates (X t) (p t) j)
    (fun t=>Y t i) v (Y₀ i) hc (hY i)
  have Vin := limit_mul _ _ _ _ (limit_const K) (inverse_diverging_scale_vanishes T ht hT)
  rw [AwgnFieldToolkit.mul_zero] at Vin
  have Rhs := limit_mul _ _ _ _ lL Vin
  rw [AwgnFieldToolkit.mul_zero] at Rhs
  obtain ⟨N,hN⟩ := hP
  apply limit_preserves_le _ _ _ _ H Rhs
  refine ⟨N,fun t tN=>?_⟩
  have Q := AwgnFieldProjection.finSum_le
    (fun j=>p t j*((T t*T t)*dot (X t j) (Y t i))) (fun j=>K*p t j)
    (fun j=>by
      have C := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (cap t j i) (hN t tN j)
      grind)
  have S : (fun j=>p t j*((T t*T t)*dot (X t j) (Y t i)))=
      fun j=>(T t*T t)*(p t j*dot (Y t i) (X t j)) := by
    funext j
    rw [dot_comm (X t j)]
    grind
  rw [S,finSum_scale,finSum_scale,mass,←dot_coordinates] at Q
  rw [dot_comm (Y t i)] at Q
  have Qp := AwgnFieldToolkit.mul_le_mul_of_nonneg_left Q (l0 t)
  have Eq : ((1:R)/T t)*T t=1 := AwgnFieldToolkit.div_mul_cancel (by have P:=ht t;grind)
  apply PlanarAux.planar_le_of_pos_mul_right (ht t)
  rw [dot_scale_left_real]
  grind

theorem all_singular_normalized_centroid_profile_is_normal {m d : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (hn : (centroidBlocks C |>.flatMap (fun B=>List.ofFn B.ix)).Nodup)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (normW : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
    (l0 : ∀ t B,0≤normW t B) (lL : ∀ B∈centroidBlocks C,RealConverges (fun t=>normW t B) (ω B))
    (v : CentroidBlock m→Fin d→R)
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>normW t B*T t*B.center X t j) (v B j)) :
    ∀ B∈centroidBlocks C,∀ i,dot (v B) (V i)=0 := by
  classical
  have reg0 : C.regularOrigins.flatten=[] := by
    have H := AwgnFieldProjection.origin_flatten_length C.regularOrigins
    have E : AwgnFieldProjection.countSites C.regularBlocks=0 := by simp [reg,AwgnFieldProjection.countSites]
    exact List.length_eq_zero_iff.mp (H.trans E)
  have perm := C.origin_partition
  rw [reg0,List.nil_append] at perm
  have all := (C.singular_only_origin_partition.trans (perm.symm.trans hfull))
  rw [←centroid_blocks_indices C] at all
  intro B Bm i
  obtain ⟨D,Dm,Di⟩ := List.mem_flatMap.mp (all.symm.subset (List.mem_finRange i))
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp Di
  obtain ⟨bp,bm,bd,bu⟩ := centroid_block_limit_data C B Bm
  obtain ⟨dp,dm,dd,du⟩ := centroid_block_limit_data C D Dm
  by_cases E : B=D
  · subst D
    exact scaled_centroid_limit_orthogonal_to_own_sites (B.points X) (fun i=>V (B.ix i)) (fun t=>normW t B*T t) (v B) B.q
      (fun i=>hX (B.ix i)) bm bd bu (hv B Bm) j
  · have lim := moving_affine_weights_limit (B.points X) (fun i=>V (B.ix i)) B.q
      (fun i=>hX (B.ix i)) bm bd bu
    have p := moving_affine_weights_eventually_positive (B.points X) B.q (fun i=>(bp i).1) lim
    obtain ⟨N,H⟩ := p
    exact normalized_centroid_limit_orthogonal_to_other_block (B.points X) (D.points X)
      (fun i=>V (D.ix i)) T (fun t=>normW t B) (ω B) (fun t=>l0 t B) (lL B Bm) (v B) (fun t=>B.weight X t) D.q K hT ht
      (fun i=>hX (D.ix i)) (fun t=>(moving_affine_centroid_weights (B.points X) t).1)
      ⟨N,fun t ht i=>AwgnFieldToolkit.le_of_lt (H t ht i)⟩ (fun i=>(dp i).1) dd
      (fun t i j=>cap t _ _ (two_centroid_blocks_disjoint (centroidBlocks C) hn B D Bm Dm E i j))
      (fun j=>by
        have J := hv B Bm j
        simpa only [CentroidBlock.center,CentroidBlock.weight,(moving_affine_centroid_weights (B.points X) _).2]
          using J) j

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
