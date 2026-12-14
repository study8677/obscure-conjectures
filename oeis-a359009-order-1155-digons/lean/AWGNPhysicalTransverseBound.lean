import AWGNBlockUniformBounds

namespace AwgnCompletion
open AwgnFieldProjection (OriginData IndexedRank countSites gathered CoordinateIndependent
  orthogBlocks ConnectedUnitBlock finSum coordinates dot codeGram)
local notation "R" => RatCompletion

theorem le_div_of_mul_le (x y s : R) (hs : 0<s) (h : s*x≤y) : x≤y/s := by
  by_cases H : x≤y/s
  · exact H
  · exfalso
    have E : (y/s)*s=y := AwgnFieldToolkit.div_mul_cancel (by grind)
    have Z := AwgnFieldToolkit.mul_pos hs (show 0<x-y/s by grind)
    grind

theorem eventual_projected_cross_cap {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (ho : L.Pairwise orthogBlocks)
    (hu : ∀ i,dot (V i) (V i)=1) (hz : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (hn : O.flatten.Nodup)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (s : Nat→R) (Cmax : R) (hC : 0≤Cmax) (hs : ∀ t,0<s t)
    (hOff : ∀ t i j,i≠j→s t*dot (X t i) (X t j)≤Cmax) :
    let W := fun t i=>X t (C.regularOrigins.orderedIx i)
    let Y := fun t i=>movingResidual W (fun t=>X t i) t
    ∃ N,∀ t,N≤t→∀ i j,i∈C.singularOrigins.flatten→j∈C.singularOrigins.flatten→i≠j→
      dot (Y t i) (Y t j)≤(Cmax+1)/s t := by
  intro W Y
  let W0 := fun i=>V (C.regularOrigins.orderedIx i)
  have hW : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j) := fun i=>hX _
  have hiW : CoordinateIndependent W0 := by
    rw [show W0=gathered C.regularBlocks from (funext C.regularOrigins.orderedIx_gathered).symm]
    exact (C.split_kept_independence ho).1
  have hReg := (List.nodup_append.mp (List.nodup_append.mp (C.origin_partition.nodup hn)).1).1
  have hinj : ∀ i j,C.regularOrigins.orderedIx i=C.regularOrigins.orderedIx j→i=j := by
    apply injective_ofFn_nodup
    rw [C.regularOrigins.orderedIx_list]
    exact hReg
  have orth i (hi : i∈C.singularOrigins.flatten) j : dot (W0 j) (V i)=0 :=
    singular_original_orthogonal_regular C ho i hi j
  have regNe i (hi : i∈C.singularOrigins.flatten) j : C.regularOrigins.orderedIx j≠i := by
    intro e
    have H := orth i hi j
    change dot (V (C.regularOrigins.orderedIx j)) (V i)=0 at H
    rw [e,hu] at H
    grind
  apply cofinite_all_coordinates
  intro i
  apply cofinite_all_coordinates
  intro j
  by_cases H : i∈C.singularOrigins.flatten ∧ j∈C.singularOrigins.flatten ∧ i≠j
  · obtain ⟨hi,hj,hij⟩ := H
    have Hx z (hz : z∈C.singularOrigins.flatten) a :
        RealConverges (fun t=>dot (W t a) (X t z)) 0 := by
      rw [←orth z hz a]
      exact limit_dot _ _ _ _ (hW a) (hX z)
    have E := moving_projection_error_vanishes W W0 (fun t=>X t i) (fun t=>X t j)
      s Cmax hiW hW (fun a b h=>hz _ _ (fun e=>h (hinj _ _ e)))
      (Hx i hi) (Hx j hj) hC hs (fun t a b h=>hOff t _ _ (fun e=>h (hinj _ _ e)))
      (fun t a=>⟨hOff t _ _ (regNe i hi a),hOff t _ _ (regNe j hj a)⟩)
    obtain ⟨N,hN⟩ := E 1 (by grind)
    refine ⟨N,fun t ht _ _ _=>le_div_of_mul_le _ _ _ (hs t) ?_⟩
    have J := hN t ht
    change -(1:R)≤s t*(dot (X t i) (X t j)-dot (Y t i) (Y t j)) at J
    have K := hOff t i j hij
    grind
  · exact ⟨0,fun _ _ hi hj hej=>False.elim (H ⟨hi,hj,hej⟩)⟩

set_option maxHeartbeats 1400000 in
theorem actual_transverse_projection_vanishes_relatively {m d k : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (hL : countSites L=d+k)
    (hr : C.singularCount=k+1) (ho : L.Pairwise orthogBlocks)
    (hu : ∀ i,dot (V i) (V i)=1) (hn : O.flatten.Nodup)
    (hConn : ∀ b∈L,ConnectedUnitBlock b) (hz : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (s : Nat→R) (Cmax : R) (hC : 0≤Cmax) (hs : ∀ t,0<s t)
    (hOff : ∀ t i j,i≠j→s t*dot (X t i) (X t j)≤Cmax) :
    let W := fun t i=>X t (C.regularOrigins.orderedIx i)
    let Y := fun t i=>movingResidual W (fun t=>X t i) t
    let D := fun t=>diffVector C (Y t)
    ∃ z : Nat→Fin d→R,∃ z0 : Fin d→R,∃ Q:R,∃ e : Nat→R,
      (∃ j,z0 j≠0) ∧ (∀ j,RealConverges (fun t=>z t j) (z0 j)) ∧ 0≤Q ∧
      RealConverges e 0 ∧
      ∀ B∈centroidBlocks C, ∃ δ : Nat→R,RealConverges δ 0 ∧
        ∃ N,∀ t,N≤t→ (∀ j,B.center Y t j=δ t*z t j+normalResidualPart D (B.center Y) t j) ∧
          dot (z t) (normalResidualPart D (B.center Y) t)=0 ∧
          coordSize (normalResidualPart D (B.center Y) t)≤Q/s t+e t*realAbs (δ t) := by
  intro W Y D
  obtain ⟨z,z0,hnz,hzL,hSplit⟩ := actual_rank_one_centroid_decomposition C hL hr ho X hX
  obtain ⟨c,hc,Nc,hNc⟩ := centroid_weight_common_floor C X hX ho
  obtain ⟨Nu,hNu⟩ := eventual_projected_cross_cap C ho hu hz hn X hX s Cmax hC hs hOff
  let M := fun t=>((centroidBlocks C).map (fun B=>coordSize (B.center Y t))).foldr (·+·) 0
  have M0 t : 0≤M t := sum_over_list_nonnegative (fun B=>coordSize (B.center Y t)) (centroidBlocks C) (fun B _=>coord_size_nonnegative (B.center Y t))
  have MB B (hB : B∈centroidBlocks C) t : coordSize (B.center Y t)≤M t :=
    sum_over_list_bounds_each (fun B=>coordSize (B.center Y t)) (centroidBlocks C) (fun B _=>coord_size_nonnegative (B.center Y t)) B hB
  have ML : RealConverges M 0 := limit_sum_over_fixed_list_zero _ _
    (fun B hB=>coord_size_limit_zero _ (actual_centroid_limits C ho X hX B hB).2.1)
  have hSD : (C.singularOrigins.flatten).Nodup :=
    AwgnFieldProjection.origin_flatten_nodup C.singularOrigins hu
      (fun b hb=>hConn b (C.singular_whole_subset hb)) (C.split_orthogonality ho).2.1
  have hBD : ((centroidBlocks C).flatMap (fun B=>List.ofFn B.ix)).Nodup := by
    rwa [centroid_blocks_indices]
  let W0 := fun i=>V (C.regularOrigins.orderedIx i)
  have hIW : CoordinateIndependent W0 := by
    rw [show W0=gathered C.regularBlocks from (funext C.regularOrigins.orderedIx_gathered).symm]
    exact (C.split_kept_independence ho).1
  have hW : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j) := fun i=>hX _
  have hY : ∀ i∈C.singularOrigins.flatten,∀ j,RealConverges (fun t=>Y t i j) (V i j) :=
    fun i hi=>moving_residual_limit W W0 (fun t=>X t i) (V i) hIW hW (hX i)
      (singular_original_orthogonal_regular C ho i hi)
  let D0 := diffVector C V
  have hD : ∀ i j,RealConverges (fun t=>D t i j) (D0 i j) := limit_diff_on_singular_sites C Y hY
  obtain ⟨Ld,hLd,Nd,hNd⟩ := eventually_matrix_uniform_box D D0 hD
  let A := fun t=>codeGram (D t)
  let A0 := codeGram D0
  have hA : ∀ i j,RealConverges (fun t=>A t i j) (A0 i j) :=
    fun i j=>limit_dot _ _ _ _ (hD i) (hD j)
  obtain ⟨Bv,hBv,Nv,hNv⟩ := eventual_inverse_uniform_box A A0
    (independent_gram_trivial D0 (diff_vector_independent C ho)) hA
  obtain ⟨Zb,hZb,Nz,hNz⟩ := uniform_finite_boxes (fun K t i=> -K≤z t i ∧ z t i≤K)
    (fun _ _ _ _ h h'=>by grind) (fun i=>eventual_bound _ _ (hzL i))
  let n := countSites C.singularTails
  let Z : R := (d:R)*Zb
  let F : R := (d:R)*((n:R)*(n:R))*Bv*Ld
  let U0 : R := (Cmax+1)/c
  let μ : Nat→R := fun t=>M t/c
  let Q : R := 2*F*U0
  let e : Nat→R := fun t=>2*(F*μ t)*Z
  have hF : 0≤F := by
    have hn' : (0:R)≤(n:R) := by
      change ofRat 0 ≤ ofRat (n:Rat)
      apply (rat_le_iff 0 (n:Rat)).mpr
      exact_mod_cast Nat.zero_le n
    have hd' : (0:R)≤(d:R) := by
      change ofRat 0 ≤ ofRat (d:Rat)
      apply (rat_le_iff 0 (d:Rat)).mpr
      exact_mod_cast Nat.zero_le d
    exact AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.mul_nonneg hd' (AwgnFieldToolkit.mul_nonneg hn' hn'))
      (AwgnFieldToolkit.le_of_lt hBv)) (AwgnFieldToolkit.le_of_lt hLd)
  have μ0 (t) : 0≤μ t := by
    apply le_div_of_mul_le 0 _ _ hc
    have H := M0 t
    grind
  have eL : RealConverges e 0 := by
    have J : RealConverges μ 0 := by
      have H := limit_mul _ _ _ _ ML (limit_const (c⁻¹))
      rw [AwgnFieldToolkit.zero_mul] at H
      exact H
    have H := limit_mul _ _ _ _ J (limit_const (2*F*Z))
    rw [AwgnFieldToolkit.zero_mul] at H
    have E : e=(fun t=>μ t*(2*F*Z)) := by funext t;dsimp [e];grind
    rwa [E]
  have fμ : RealConverges (fun t=>F*μ t) 0 := by
    have J : RealConverges μ 0 := by
      have H := limit_mul _ _ _ _ ML (limit_const (c⁻¹))
      rw [AwgnFieldToolkit.zero_mul] at H
      exact H
    have H := limit_mul _ _ _ _ (limit_const F) J
    rwa [AwgnFieldToolkit.mul_zero] at H
  obtain ⟨Nf,hNf⟩ := fμ (1/2) (by grind)
  have hQ : 0≤Q := by
    have U : 0≤U0 := le_div_of_mul_le 0 _ _ hc (by grind)
    have Z := AwgnFieldToolkit.mul_nonneg hF U
    dsimp [Q]; grind
  refine ⟨z,z0,Q,e,hnz,hzL,hQ,eL,fun B hB=>?_⟩
  classical
  obtain ⟨Ns,hNs⟩ := hSplit B hB
  let δ : Nat→R := fun t=>if ht : Ns≤t then Classical.choose (hNs t ht) else 0
  have decomp t (ht : Ns≤t) :
      (∀ j,B.center Y t j=δ t*z t j+normalResidualPart D (B.center Y) t j) ∧
        dot (z t) (normalResidualPart D (B.center Y) t)=0 := by
    unfold δ
    rw [dite_eq_left ht]
    exact Classical.choose_spec (hNs t ht)
  have δL := moving_normal_amplitude_vanishes z (B.center Y) (normalResidualPart D (B.center Y))
    z0 δ hnz hzL (actual_centroid_limits C ho X hX B hB).2.1 ⟨Ns,decomp⟩
  obtain ⟨_,_,Nj,hNj⟩ := actual_centroid_limits C ho X hX B hB
  refine ⟨δ,δL,Ns+Nc+Nu+Nd+Nv+Nz+Nf+Nj,fun t ht=>?_⟩
  obtain ⟨dec,ort⟩ := decomp t (by omega)
  refine ⟨dec,ort,?_⟩
  let x := B.center Y t
  let U := (Cmax+1)/s t
  have hU : 0≤U := le_div_of_mul_le 0 _ _ (hs t) (by grind)
  have hb i : -(U0/s t+μ t*coordSize x)≤dot (D t i) x ∧ dot (D t i) x≤U0/s t+μ t*coordSize x := by
    obtain ⟨Dg,hDg,j,hj⟩ := all_differences_come_from_centroid_blocks C (Y t) i
    change -(U0/s t+μ t*coordSize x)≤dot (diffVector C (Y t) i) x ∧
      dot (diffVector C (Y t) i) x≤U0/s t+μ t*coordSize x
    by_cases eq : Dg=B
    · subst Dg
      have H := (hNj t (by omega)).2.1 j
      change dot (fun a=>Y t (B.ix j.succ) a-Y t (B.ix 0) a) x=0 at H
      rw [hj,H]
      have Up : 0≤U0/s t := le_div_of_mul_le 0 _ _ (hs t) (by
        have J : 0≤U0 := le_div_of_mul_le 0 _ _ hc (by grind)
        grind)
      have MU := AwgnFieldToolkit.mul_nonneg (μ0 t) (coord_size_nonnegative x)
      grind
    · let a := B.weight Y t
      let b := Dg.weight Y t
      have sa := (moving_affine_centroid_weights (B.points Y) t).1
      have sb := (moving_affine_centroid_weights (Dg.points Y) t).1
      have bb j : c≤b j := hNc t (by omega) Dg hDg j
      have aa i : 0≤a i := by have H:=hNc t (by omega) B hB i;grind
      have CAP i j : dot (B.points Y t i) (Dg.points Y t j)≤U :=
        hNu t (by omega) (B.ix i) (Dg.ix j)
          (centroid_block_sites_singular C B hB i) (centroid_block_sites_singular C Dg hDg j)
          (two_centroid_blocks_disjoint (centroidBlocks C) hBD B Dg hB hDg (Ne.symm eq) i j)
      have hxE : coordinates (B.points Y t) a=x := (moving_affine_centroid_weights (B.points Y) t).2
      have hc' j : dot x (Dg.points Y t j)≤U := by
        rw [←hxE]
        exact centroid_dot_cap (B.points Y t) a _ U sa aa (fun i=>CAP i j)
      have hSize : coordSize (coordinates (Dg.points Y t) b)≤M t := by
        rw [show coordinates (Dg.points Y t) b=Dg.center Y t
          from (moving_affine_centroid_weights (Dg.points Y) t).2]
        exact MB Dg hDg t
      have H := centroid_difference_input_box (Dg.points Y t) b x U c (M t) sb hc
        (fun j=>⟨bb j,hc' j⟩) hSize j.succ 0
      rw [hj,AwgnFieldProjection.dot_comm]
      have E : (U+M t*coordSize x)/c=U0/s t+μ t*coordSize x := by dsimp [U,U0,μ];grind
      rwa [E] at H
  have hSmall : F*μ t≤1/2 := by have P:=hNf t (by omega);grind
  have base := moving_projection_size_absorbed (D t) (eventualInverse A t) x (z t) (δ t)
    Bv Ld (U0/s t) (μ t) (hNv t (by omega)) (hNd t (by omega))
    (AwgnFieldToolkit.le_of_lt hBv) (AwgnFieldToolkit.le_of_lt hLd) (μ0 t) hb dec hSmall
  have H := coord_size_of_box (z t) Zb (hNz t (by omega))
  have mul1 : 0≤2*(F*μ t)*realAbs (δ t) := by
    have P := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg hF (μ0 t))
      (realAbs_bounds (δ t)).1
    grind
  have P := AwgnFieldToolkit.mul_le_mul_of_nonneg_left H mul1
  change coordSize (normalResidualPart D (B.center Y) t)≤
    2*F*(U0/s t)+2*(F*μ t)*(realAbs (δ t)*coordSize (z t)) at base
  dsimp only [Q,e,Z]
  grind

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
