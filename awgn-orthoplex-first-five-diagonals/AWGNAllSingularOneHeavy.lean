import AWGNWeightedHeavyCount

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks
  countSites gathered CoordinateIndependent)

/-- The genuine weighted one-heavy branch closes at the required lower
bound when all other scaled centroids converge after unnormalizing. -/
theorem all_singular_one_heavy_weighted_lower {m a k : Nat} (hk : 1≤k)
    {V : Fin m→Fin (a+2)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=a)
    (X : Nat→Fin m→Fin (a+2)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (a+2)→R)
    (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (A : CentroidBlock m) (Am : A∈centroidBlocks C) (Az : ω A=0) (Ap : coordSize (v A)=1)
    (F : List (CentroidBlock m)) (Fn : F.Nodup) (Fl : F.length=k+1)
    (Fsub : F⊆centroidBlocks C) (Fp : ∀ B∈F,0<ω B)
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  have H := AwgnFieldProjection.independent_gathered C.keptBlocks C.kept_summary.2.2.1
    (C.kept_orthogonal ho)
  let G := fun i : Fin a=>gathered C.keptBlocks (Fin.cast hKept.symm i)
  obtain ⟨Q,hQ⟩ := independent_rows_normal_is_fixed_plane G (independent_rows_cast hKept.symm _ H)
  have sites := singular_only_centroid_sites_nodup C reg hfull
  have normal := all_singular_normalized_centroid_profile_is_normal C hfull reg sites
    X hX T hT ht K cap w ω h0 hw v hv
  have px := all_singular_mixed_centroid_cross_nonpositive C hfull reg ho X hX T K cap w ω v h0 hw hv
  let u := fun (B : CentroidBlock m) j=>v B j/ω B
  let Y := fun t i=>Q.run (X t i)
  let W := fun (B : CentroidBlock m) t=>B.weight X t
  have un B (Bm : B∈F) j : RealConverges (fun t=>T t*B.center X t j) (u B j) := by
    apply recovery_limit_when_weight_positive _ _ _ _ (Fp B Bm) (hw B (Fsub Bm))
    have J := hv B (Fsub Bm) j
    have E : (fun t=>w t B*T t*B.center X t j)=(fun t=>w t B*(T t*B.center X t j)) := by funext t;grind
    rwa [E] at J
  have hz B (Bm : B∈F) i : Q.run (u B) (Fin.castAdd 2 i)=0 := by
    apply hQ (u B) _ i
    intro j
    dsimp [G]
    rw [C.keptOrigins.orderedIx_gathered]
    have E : u B=fun l=>(1/ω B)*v B l := by
      funext l
      dsimp [u]
      grind
    rw [E,dot_scale_left_real,normal B (Fsub Bm),AwgnFieldToolkit.mul_zero]
  have az i : Q.run (v A) (Fin.castAdd 2 i)=0 := by
    apply hQ (v A) _ i
    intro j
    dsimp [G]
    rw [C.keptOrigins.orderedIx_gathered]
    exact normal A Am _
  let p := arbitraryOppositePoint (Q.run (v A))
  have p0 : PlanarAux.score p p>0 := by
    have J := Q.dot_preserve (v A) (v A)
    have K := arbitrary_opposite_point_score az (w:=Q.run (v A))
    unfold p
    rw [←K,J]
    have N := AwgnFieldProjection.dot_self_nonneg (v A)
    by_cases E : dot (v A) (v A)=0
    · have G := funext (AwgnFieldProjection.dot_self_eq_zero _ E)
      rw [G] at Ap
      unfold coordSize at Ap
      simp [realAbs,AwgnFieldProjection.finSum_zero] at Ap <;> grind
    · grind
  have pol B (Bm : B∈F) : PlanarAux.score p (arbitraryOppositePoint (Q.run (u B)))≤0 := by
    have Bd : A≠B := by intro Eq;rw [Eq] at Az;have G:=Fp B Bm;grind
    have G := px A Am B (Fsub Bm) Bd Az
    unfold p
    rw [←arbitrary_opposite_point_score az,Q.dot_preserve]
    have E : u B=fun l=>(1/ω B)*v B l := by funext l;dsimp [u];grind
    rw [E,dot_scale_right_real]
    have J := AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ (Fp B Bm)))
      (show 0≤ -dot (v A) (v B) by grind)
    grind
  have lim B (Bm : B∈F) j :
      RealConverges (fun t=>T t*coordinates (fun i=>Y t (B.ix i)) (W B t) j) (Q.run (u B) j) := by
    have H := Q.preserves_limits _ _ (un B Bm) j
    have E t : Q.run (fun j=>T t*B.center X t j)=
        fun j=>T t*coordinates (fun i=>Y t (B.ix i)) (W B t) j := by
      rw [fixed_orthogonal_map_scale]
      have J : B.center X t=coordinates (fun i=>X t (B.ix i)) (W B t) :=
        (moving_affine_centroid_weights (B.points X) t).2.symm
      rw [J,fixed_orthogonal_map_coordinates]
    simpa only [E] using H
  intro ε he
  obtain ⟨N,H⟩ := weighted_finite_side_lower hk Y T (centroidBlocks C) F Fn Fsub sites W
    (fun B _ t=>(moving_affine_centroid_weights (B.points X) t).1)
    (all_singular_centroid_weight_bounds C reg X hX ho) (fun B=>Q.run (u B)) lim hz
    (Or.inl ⟨Fl,p,p0,pol⟩) φ φ0 φ1 ε he
  refine ⟨N,fun t ht=>?_⟩
  have J := H t ht
  change _≤orderedTangentEnergy φ (T t*T t) (fun i=>Q.run (X t i)) at J
  rwa [fixed_orthogonal_map_energy] at J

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
