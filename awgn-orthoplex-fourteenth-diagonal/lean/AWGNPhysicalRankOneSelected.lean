import AWGNRankOneErrorLimits
import AWGNSelectedPairBounds

namespace AwgnCompletion
open AwgnFieldProjection (OriginData IndexedRank countSites dot orthogBlocks ConnectedUnitBlock finSum coordinates)
local notation "R" => RatCompletion

theorem cofinite_list_all {a : Type} (L : List a) (p : Nat→a→Prop)
    (h : ∀ v∈L,∃ N,∀ t,N≤t→p t v) : ∃ N,∀ t,N≤t→∀ v∈L,p t v := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons i L ih =>
    obtain ⟨A,hA⟩ := h i List.mem_cons_self
    obtain ⟨B,hB⟩ := ih (fun j hj=>h j (List.mem_cons_of_mem _ hj))
    refine ⟨A+B,fun t ht j hj=>?_⟩
    rcases List.mem_cons.mp hj with eq|mem
    · subst j; exact hA t (by omega)
    · exact hB t (by omega) j mem

theorem centroid_list_nodup_of_origins {m : Nat} (L : List (CentroidBlock m))
    (hn : (L.flatMap (fun B=>List.ofFn B.ix)).Nodup) : L.Nodup := by
  induction L with
  | nil => simp
  | cons A L ih =>
    rw [List.flatMap_cons] at hn
    obtain ⟨_,hT,hD⟩ := List.nodup_append.mp hn
    refine List.nodup_cons.mpr ⟨fun H=>?_,ih hT⟩
    have I : A.ix 0∈List.ofFn A.ix := List.mem_ofFn.mpr ⟨0,rfl⟩
    exact hD _ I _ (List.mem_flatMap.mpr ⟨A,H,I⟩) rfl

set_option maxHeartbeats 1250000 in
theorem physical_rank_one_selected_scores {m d k : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (hL : countSites L=d+k)
    (hr : C.singularCount=k+1) (hk : 1≤k) (ho : L.Pairwise orthogBlocks)
    (hu : ∀ i,dot (V i) (V i)=1) (hn : O.flatten.Nodup)
    (hConn : ∀ b∈L,ConnectedUnitBlock b) (hz : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (s : Nat→R) (Cmax : R) (hC : 0≤Cmax) (hs : ∀ t,0<s t)
    (hOff : ∀ t i j,i≠j→s t*dot (X t i) (X t j)≤Cmax)
    (hd : DivergesPositively s) :
    let W := fun t i=>X t (C.regularOrigins.orderedIx i)
    let Y := fun t i=>movingResidual W (fun t=>X t i) t
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→∃ K : List (CentroidBlock m×CentroidBlock m),
      2*K.length+k=k*k ∧
      (∀ e∈K,e.1∈centroidBlocks C ∧ e.2∈centroidBlocks C ∧ e.1≠e.2) ∧
      NoMixedOrientation K ∧
      -ε≤(K.map (fun e=>s t*dot (e.1.center Y t) (e.2.center Y t))).foldr (·+·) 0 := by
  intro W Y
  classical
  obtain ⟨z,z0,Q,e,hnz,hzL,hQ,he,hU⟩ :=
    actual_transverse_projection_vanishes_relatively C hL hr ho hu hn hConn hz X hX s Cmax hC hs hOff
  let blocks := centroidBlocks C
  let D := fun t=>diffVector C (Y t)
  let δ : CentroidBlock m→Nat→R := fun B=>if h : B∈blocks then Classical.choose (hU B h) else fun _=>0
  have δSpec B (hB : B∈blocks) := Classical.choose_spec (hU B hB)
  have δE B (hB : B∈blocks) : δ B=Classical.choose (hU B hB) := by
    unfold δ
    rw [dite_eq_left hB]
  have δL B (hB : B∈blocks) : RealConverges (δ B) 0 := by rw [δE B hB];exact (δSpec B hB).1
  have δActual : ∃ A,∀ t,A≤t→∀ B∈blocks,
      (∀ j,B.center Y t j=δ B t*z t j+normalResidualPart D (B.center Y) t j) ∧
      dot (z t) (normalResidualPart D (B.center Y) t)=0 ∧
      coordSize (normalResidualPart D (B.center Y) t)≤Q/s t+e t*realAbs (δ B t) := by
    apply cofinite_list_all blocks
    intro B hB
    rw [δE B hB]
    exact (δSpec B hB).2
  obtain ⟨A,hA⟩ := δActual
  let Amax := fun t=>(blocks.map (fun B=>realAbs (δ B t))).foldr (·+·) 0
  have hMax t B (hB : B∈blocks) : realAbs (δ B t)≤Amax t :=
    sum_over_list_bounds_each (fun v=>realAbs (δ v t)) blocks (fun i _=>(realAbs_bounds _).1) B hB
  have hMaxL : RealConverges (fun t=>2*Amax t) 0 := by
    have H : RealConverges Amax 0 := limit_sum_over_fixed_list_zero _ blocks
      (fun B hB=>realAbs_limit_zero _ (δL B hB))
    have J := limit_mul _ _ _ _ (limit_const (2:R)) H
    rwa [AwgnFieldToolkit.mul_zero] at J
  have zPos : 0<dot z0 z0 := by
    have H := AwgnFieldProjection.dot_self_nonneg z0
    by_cases E : dot z0 z0=0
    · obtain ⟨i,hi⟩ := hnz
      exact False.elim (hi (AwgnFieldProjection.dot_self_eq_zero _ E i))
    · grind
  let v := dot z0 z0/2
  have hv : 0<v := by dsimp [v];grind
  obtain ⟨B0,hB0⟩ := (limit_dot _ _ _ _ hzL hzL) v hv
  have zn t (h : B0≤t) : v≤dot (z t) (z t) := by
    have H := hB0 t h
    dsimp [v] at H ⊢
    grind
  let η := fun t=>(d:R)*realAbs (e t)*realAbs (e t)/v
  let ζ := fun t=>(d:R)*(realAbs (e t)*Q*(2*Amax t)+Q*Q/s t)
  have hηζ := uniform_rank_one_error_remainders (d:=d) s (fun t=>realAbs (e t))
    (fun t=>2*Amax t) Q v hs hd (realAbs_limit_zero _ he) hMaxL
  have hnD : 0≤(d:R) := by
    change ofRat 0 ≤ ofRat (d:Rat)
    apply (rat_le_iff 0 (d:Rat)).mpr
    exact_mod_cast Nat.zero_le d
  have η0 t : 0≤η t := le_div_of_mul_le 0 _ _ hv (by
    have H := (realAbs_bounds (e t)).1
    exact (show (0:R)≤(d:R)*realAbs (e t)*realAbs (e t) from
      AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg hnD H) H) |> fun hh=>by grind)
  obtain ⟨Hη,hHη⟩ := hηζ.1 (1/2) (by grind)
  let E := Cmax+1
  let uScore : Nat→CentroidBlock m→CentroidBlock m→R := fun t a b=>s t*dot (a.center Y t) (b.center Y t)
  have hSing : C.singularOrigins.flatten.Nodup :=
    AwgnFieldProjection.origin_flatten_nodup C.singularOrigins hu
      (fun b hb=>hConn b (C.singular_whole_subset hb)) (C.split_orthogonality ho).2.1
  have noDupSites : (blocks.flatMap (fun B=>List.ofFn B.ix)).Nodup := by
    rwa [centroid_blocks_indices]
  have noDupB := centroid_list_nodup_of_origins blocks noDupSites
  have hBlen : blocks.length=k+1 := (centroid_blocks_count C).trans hr
  obtain ⟨Nw,hwN⟩ := cofinite_list_all blocks _ (fun B hB=>(actual_centroid_limits C ho X hX B hB).2.2)
  obtain ⟨Ns,hNs⟩ := eventual_projected_cross_cap C ho hu hz hn X hX s Cmax hC hs hOff
  have hUScore t (ht1 : Ns≤t) (ht2 : Nw≤t) i (hi : i∈blocks) j (hj : j∈blocks) (hnij : i≠j) :
      uScore t i j≤E := by
    have h Y1 Y2 : dot (i.points Y t Y1) (j.points Y t Y2)≤E/s t :=
      hNs t ht1 (i.ix Y1) (j.ix Y2)
        (centroid_block_sites_singular C i hi Y1) (centroid_block_sites_singular C j hj Y2)
        (two_centroid_blocks_disjoint blocks noDupSites i j hi hj hnij Y1 Y2)
    have J := cross_centroid_dot_cap (i.points Y t) (j.points Y t) (i.weight Y t) (j.weight Y t) (E/s t)
      (moving_affine_centroid_weights (i.points Y) t).1
      (moving_affine_centroid_weights (j.points Y) t).1
      (fun p=>AwgnFieldToolkit.le_of_lt ((hwN t ht2 i hi).1 p))
      (fun p=>AwgnFieldToolkit.le_of_lt ((hwN t ht2 j hj).1 p)) h
    have eI : coordinates (i.points Y t) (i.weight Y t)=i.center Y t :=
      (moving_affine_centroid_weights (i.points Y) t).2
    have eJ : coordinates (j.points Y t) (j.weight Y t)=j.center Y t :=
      (moving_affine_centroid_weights (j.points Y) t).2
    rw [eI,eJ] at J
    have T := AwgnFieldToolkit.mul_le_mul_of_nonneg_right J (AwgnFieldToolkit.le_of_lt (hs t))
    rw [AwgnFieldToolkit.div_mul_cancel (by have H:=hs t;grind)] at T
    change s t*dot (i.center Y t) (j.center Y t)≤E
    grind
  let Kbound : R := (k*k:Nat)
  have hBound : RealConverges (fun t=>Kbound*(η t*(2*(E+ζ t))+ζ t)) 0 := by
    have h1 := limit_add _ _ _ _ (limit_const E) hηζ.2
    have h2 := limit_mul _ _ _ _ (limit_const (2:R)) h1
    have h3 := limit_mul _ _ _ _ hηζ.1 h2
    rw [AwgnFieldToolkit.zero_mul] at h3
    have h4 := limit_add _ _ _ _ h3 hηζ.2
    rw [show (0:R)+0=0 by grind] at h4
    have h5 := limit_mul _ _ _ _ (limit_const Kbound) h4
    rwa [AwgnFieldToolkit.mul_zero] at h5
  intro ε hε
  obtain ⟨Z,hZ⟩ := hBound ε hε
  refine ⟨A+B0+Hη+Nw+Ns+Z,fun t ht=>?_⟩
  let scale := s t*dot (z t) (z t)
  have hLo i (hi : i∈blocks) j (hj : j∈blocks) (_ : i≠j) :
      scale*δ i t*δ j t-η t*(scale*realAbs (δ i t)*realAbs (δ j t))-ζ t≤uScore t i j := by
    obtain ⟨di,oi,bi⟩ := hA t (by omega) i hi
    obtain ⟨dj,oj,bj⟩ := hA t (by omega) j hj
    let p := normalResidualPart D (i.center Y) t
    let q := normalResidualPart D (j.center Y) t
    have absBig k (v : Fin d→R) (A : R)
        (h : coordSize v≤Q/s t+e t*realAbs A) :
        -(realAbs (e t)*realAbs A+Q/s t)≤v k ∧ v k≤realAbs (e t)*realAbs A+Q/s t := by
      have D := coord_size_contains v k
      have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (realAbs_bounds (e t)).2.2
        (realAbs_bounds A).1
      grind
    have J := (rank_one_relative_score_error (z t) p q (s t) (δ i t) (δ j t) Q (realAbs (e t)) v
      (hs t) hv (zn t (by omega)) oi oj (fun j=>absBig j p (δ i t) bi)
      (fun l=>absBig l q (δ j t) bj)).1
    have hI : i.center Y t=fun k=>δ i t*z t k+p k := funext di
    have hJ : j.center Y t=fun k=>δ j t*z t k+q k := funext dj
    have Hsum : realAbs (δ i t)+realAbs (δ j t)≤2*Amax t := by
      have I := hMax t i hi
      have J := hMax t j hj
      grind
    have hp := AwgnFieldToolkit.mul_nonneg (realAbs_bounds (e t)).1 hQ
    have HP := AwgnFieldToolkit.mul_le_mul_of_nonneg_left Hsum hp
    have HP' := AwgnFieldToolkit.mul_le_mul_of_nonneg_left HP hnD
    change _≤s t*dot (i.center Y t) (j.center Y t)
    rw [hI,hJ]
    dsimp only [scale,η,ζ]
    grind
  obtain ⟨K,hK,hMem,hNo,hLow⟩ := pairs_rank_one_scores (fun B=>δ B t) (uScore t) blocks noDupB
    (by omega) scale E (η t) (ζ t) (AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.le_of_lt (hs t)) (AwgnFieldProjection.dot_self_nonneg _))
    (η0 t) (by have H:=hHη t (by omega);grind) hLo (hUScore t (by omega) (by omega))
  rw [hBlen,show (k+1)-1=k by omega] at hK
  refine ⟨K,hK,hMem,hNo,?_⟩
  have hLen : (K.length:R)≤Kbound := by
    change ofRat (K.length:Rat)≤ofRat ((k*k:Nat):Rat)
    apply (rat_le_iff _ _).mpr
    exact_mod_cast (show K.length≤k*k by omega)
  have ζ0 : 0≤ζ t := by
    have A0 : 0≤Amax t := sum_over_list_nonnegative _ _ (fun _ _=>(realAbs_bounds _).1)
    have X := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (realAbs_bounds (e t)).1 hQ)
      (show 0≤2*Amax t by grind)
    have H := le_div_of_mul_le 0 (Q*Q) (s t) (hs t) (by
      have J := AwgnFieldToolkit.mul_nonneg hQ hQ
      grind)
    exact AwgnFieldToolkit.mul_nonneg hnD (show 0≤realAbs (e t)*Q*(2*Amax t)+Q*Q/s t by grind)
  have hnz' : 0≤η t*(2*(E+ζ t))+ζ t := by
    have H := AwgnFieldToolkit.mul_nonneg (η0 t) (show 0≤2*(E+ζ t) by dsimp [E];grind)
    grind
  have B := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hLen hnz'
  have V' := hZ t (by omega)
  change -ε≤(K.map (fun e=>uScore t e.1 e.2)).foldr (·+·) 0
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
