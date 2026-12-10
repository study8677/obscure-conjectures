import AWGNAllSingularBoundedLimit
import AWGNWeightedNormalBounded

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks
  countSites gathered CoordinateIndependent)

theorem independent_rows_normal_is_fixed_tail {m d : Nat}
    (A : Fin m→Fin (m+d)→R) (h : CoordinateIndependent A) :
    ∃ F : FixedOrthogonalMap (m+d),∀ v : Fin (m+d)→R,
      (∀ i,dot v (A i)=0)→∀ i,F.run v (Fin.castAdd d i)=0 := by
  obtain ⟨B,bn,bo,bs⟩ := orthonormal_rows_in_independent_span A h
  obtain ⟨F,FB⟩ := orthonormal_axes_can_be_canonical B bn bo
  refine ⟨F,fun v hv i=>?_⟩
  have H := F.dot_preserve v (B i)
  rw [FB i,basis_dot] at H
  rw [H]
  obtain ⟨c,C⟩ := bs i
  rw [C,AwgnFieldProjection.dot_coordinates]
  simp [hv,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]

/-- The convergent bounded-centroid branch for all singular configurations
with an arbitrary-dimensional common normal space. No antipodal assumption. -/
theorem all_singular_finite_centroid_limit_general {m a k d : Nat} (hk : 1≤k)
    {V : Fin m→Fin (a+d)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks)
    (hKept : countSites C.keptBlocks=a) (hRank : C.singularCount=k+d)
    (X : Nat→Fin m→Fin (a+d)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (v : CentroidBlock m→Fin (a+d)→R)
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>T t*B.center X t j) (v B j))
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  have H := AwgnFieldProjection.independent_gathered C.keptBlocks C.kept_summary.2.2.1
    (C.kept_orthogonal ho)
  let A := fun i : Fin a=>gathered C.keptBlocks (Fin.cast hKept.symm i)
  have ha : CoordinateIndependent A := independent_rows_cast hKept.symm _ H
  obtain ⟨F,hF⟩ := independent_rows_normal_is_fixed_tail A ha
  have hs := singular_only_centroid_sites_nodup C reg hfull
  have normal := all_singular_bounded_centroids_normal C hfull reg hs X hX T hT ht K cap v hv
  have hvN B (Bm : B∈centroidBlocks C) :
      ∀ i : Fin a,F.run (v B) (Fin.castAdd d i)=0 := by
    apply hF (v B)
    intro i
    dsimp [A]
    rw [C.keptOrigins.orderedIx_gathered]
    exact normal B Bm _
  let Y := fun t i=>F.run (X t i)
  let w := fun (B : CentroidBlock m) t=>B.weight X t
  have weight B (_ : B∈centroidBlocks C) t : finSum (w B t)=1 :=
    (moving_affine_centroid_weights (B.points X) t).1
  have hV B (Bm : B∈centroidBlocks C) j :
      RealConverges (fun t=>T t*coordinates (fun i=>Y t (B.ix i)) (w B t) j) (F.run (v B) j) := by
    have H := F.preserves_limits (fun t j=>T t*B.center X t j) (v B) (hv B Bm) j
    have Eq (t : Nat) : F.run (fun j=>T t*B.center X t j)=
        fun j=>T t*coordinates (fun i=>Y t (B.ix i)) (w B t) j := by
      rw [fixed_orthogonal_map_scale]
      have E : B.center X t=coordinates (fun i=>X t (B.ix i)) (w B t) :=
        (moving_affine_centroid_weights (B.points X) t).2.symm
      rw [E,fixed_orthogonal_map_coordinates]
    simpa only [Eq] using H
  have hlen : (centroidBlocks C).length=k+d := (centroid_blocks_count C).trans hRank
  intro ε he
  obtain ⟨N,J⟩ := weighted_normal_convergent_block_lower hk Y T (centroidBlocks C) hlen hs w
    weight (all_singular_centroid_weight_bounds C reg X hX ho) (fun B=>F.run (v B))
      hV hvN φ φ0 φ1 ε he
  refine ⟨N,fun t ht=>?_⟩
  have G := J t ht
  change 4*((k:R)*(k:R)-(k:R))-ε≤
    orderedTangentEnergy φ (T t*T t) (fun i=>F.run (X t i)) at G
  rwa [fixed_orthogonal_map_energy] at G

/-- Uniformly bounded scaled affine centroids suffice, without a convergence
premise. Taking a subsubsequence of every subsequence proves eventual
lower bounds on the original sequence. -/
theorem all_singular_uniformly_bounded_centroids_general {m a k d : Nat} (hk : 1≤k)
    {V : Fin m→Fin (a+d)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks)
    (hKept : countSites C.keptBlocks=a) (hRank : C.singularCount=k+d)
    (X : Nat→Fin m→Fin (a+d)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K B : R) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (B0 : 0<B)
    (bounded : ∀ t D, D∈centroidBlocks C→∀ j,
      -B≤T t*D.center X t j ∧ T t*D.center X t j≤B)
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  apply eventual_lower_via_subsequence
  intro ζ hζ
  let Ls := centroidBlocks C
  let Z := fun t (i : Fin Ls.length) j=>T (ζ t)*(Ls.get i).center X (ζ t) j
  have hZ t i j : -B≤Z t i j ∧ Z t i j≤B :=
    bounded (ζ t) (Ls.get i) (List.mem_iff_get.mpr ⟨i,rfl⟩) j
  obtain ⟨σ,hσ,U,hU⟩ := box_array_subsequence Z B B0 hZ
  let τ := fun t=>ζ (σ t)
  let X' := fun t=>X (τ t)
  let T' := fun t=>T (τ t)
  have hT' : DivergesPositively T' :=
    divergence_along_strict_steps _ (divergence_along_strict_steps _ hT ζ hζ) σ hσ
  have hX' i j : RealConverges (fun t=>X' t i j) (V i j) :=
    limit_along_strict_steps _ _ (limit_along_strict_steps _ _ (hX i j) ζ hζ) σ hσ
  let v (D : CentroidBlock m) : Fin (a+d)→R :=
    if hm : D∈Ls then U (Classical.choose (List.mem_iff_get.mp hm)) else fun _=>0
  have cv D (dm : D∈centroidBlocks C) j :
      RealConverges (fun t=>T' t*D.center X' t j) (v D j) := by
    let i := Classical.choose (List.mem_iff_get.mp (show D∈Ls from dm))
    have E : Ls.get i=D := Classical.choose_spec (List.mem_iff_get.mp (show D∈Ls from dm))
    have F := hU i j
    change RealConverges (fun t=>T' t*(Ls.get i).center X' t j) (U i j) at F
    rw [E] at F
    have J : v D j=U i j := by unfold v; rw [dite_eq_left dm]
    rwa [J]
  exact ⟨σ,all_singular_finite_centroid_limit_general hk C hfull reg ho hKept hRank X' hX' T' hT'
    (fun t=>ht (τ t)) K (fun t=>cap (τ t)) v cv φ φ0 φ1⟩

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
