import AWGNWeightedCentroidNormality

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum finSum_scale
  IndexedRank OriginData orthogBlocks)

theorem scaled_centroid_limit_orthogonal_to_own_sites {m d : Nat}
    (X : Nat→Fin (m+1)→Fin d→R) (X₀ : Fin (m+1)→Fin d→R)
    (T : Nat→R) (v : Fin d→R) (q : Fin (m+1)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (X₀ i j))
    (mass : finSum q=1) (dep : ∀ j,coordinates X₀ q j=0)
    (uniq : ∀ c,(∀ j,coordinates X₀ c j=0)→∃ a,∀ i,c i=a*q i)
    (hc : ∀ j,RealConverges (fun t=>T t*movingAffineCentroid X t j) (v j)) :
    ∀ i,dot v (X₀ i)=0 := by
  obtain ⟨N,H⟩ := moving_affine_centroid_eventually_orthogonal X X₀ hX
    (affine_differences_independent X₀ q mass uniq)
  apply affine_block_equal_projections_force_orthogonality X₀ v q (dot v (X₀ 0)) mass dep
  intro i
  refine Fin.cases rfl (fun j=>?_) i
  have C := limit_dot (fun t=>affineDifferences (X t) j)
    (fun t l=>T t*movingAffineCentroid X t l)
    (affineDifferences X₀ j) v
    (fun l=>limit_sub _ _ _ _ (hX j.succ l) (hX 0 l)) hc
  have E t (ht : N≤t) :
      dot (affineDifferences (X t) j) (fun l=>T t*movingAffineCentroid X t l)=0 := by
    rw [dot_scale_right_real,H t ht,AwgnFieldToolkit.mul_zero]
  have A := limit_preserves_le _ _ _ _ C (limit_const 0) ⟨N,fun t ht=>by rw [E t ht]; exact AwgnFieldToolkit.le_refl⟩
  have B := limit_preserves_le _ _ _ _ (limit_const 0) C ⟨N,fun t ht=>by rw [E t ht]; exact AwgnFieldToolkit.le_refl⟩
  have D := AwgnFieldToolkit.le_antisymm A B
  rw [dot_comm] at D
  unfold affineDifferences at D
  rw [AwgnFieldProjection.dot_sub] at D
  grind

theorem scaled_centroid_limit_orthogonal_to_other_block {a b d : Nat}
    (X : Nat→Fin a→Fin d→R) (Y : Nat→Fin b→Fin d→R) (Y₀ : Fin b→Fin d→R)
    (T : Nat→R) (v : Fin d→R) (p : Nat→Fin a→R) (q : Fin b→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (hY : ∀ i j,RealConverges (fun t=>Y t i j) (Y₀ i j))
    (mass : ∀ t,finSum (p t)=1) (hP : ∃ N,∀ t,N≤t→∀ i,0≤p t i)
    (qp : ∀ i,0<q i) (qdep : ∀ j,coordinates Y₀ q j=0)
    (cap : ∀ t i j,(T t*T t)*dot (X t i) (Y t j)≤K)
    (hc : ∀ j,RealConverges (fun t=>T t*coordinates (X t) (p t) j) (v j)) :
    ∀ i,dot v (Y₀ i)=0 := by
  apply positive_block_polar_forces_orthogonality Y₀ v q qp qdep
  intro i
  have H := limit_dot (fun t j=>T t*coordinates (X t) (p t) j)
    (fun t=>Y t i) v (Y₀ i) hc (hY i)
  have Vin := limit_mul _ _ _ _ (limit_const K) (inverse_diverging_scale_vanishes T ht hT)
  rw [AwgnFieldToolkit.mul_zero] at Vin
  obtain ⟨N,hN⟩ := hP
  apply limit_preserves_le _ _ _ _ H Vin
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
  have Eq : ((1:R)/T t)*T t=1 := AwgnFieldToolkit.div_mul_cancel (by have P:=ht t;grind)
  apply PlanarAux.planar_le_of_pos_mul_right (ht t)
  rw [dot_scale_left_real]
  grind

theorem moving_residual_no_registered_axes {m d : Nat} (W : Nat→Fin m→Fin d→R)
    (X : Nat→Fin d→R) (h : m=0) (t : Nat) : movingResidual W X t=X t := by
  subst m
  funext j
  unfold movingResidual coordinates
  rw [AwgnFieldProjection.finSum_zero_size]
  grind

/-- Every limit of scaled affine centroids in the all-singular regime is
orthogonal to every original limiting codeword, regardless of block size. -/
theorem all_singular_bounded_centroids_normal {m d : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (hn : (centroidBlocks C |>.flatMap (fun B=>List.ofFn B.ix)).Nodup)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (v : CentroidBlock m→Fin d→R)
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>T t*B.center X t j) (v B j)) :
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
    exact scaled_centroid_limit_orthogonal_to_own_sites (B.points X) (fun i=>V (B.ix i)) T (v B) B.q
      (fun i=>hX (B.ix i)) bm bd bu (hv B Bm) j
  · have lim := moving_affine_weights_limit (B.points X) (fun i=>V (B.ix i)) B.q
      (fun i=>hX (B.ix i)) bm bd bu
    have p := moving_affine_weights_eventually_positive (B.points X) B.q (fun i=>(bp i).1) lim
    obtain ⟨N,H⟩ := p
    exact scaled_centroid_limit_orthogonal_to_other_block (B.points X) (D.points X)
      (fun i=>V (D.ix i)) T (v B) (fun t=>B.weight X t) D.q K hT ht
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
