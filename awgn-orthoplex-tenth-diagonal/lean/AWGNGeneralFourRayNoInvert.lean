import AWGNGeneralFourRayCanonical
import AWGNThreeSpanningWithoutInvertibility
import AWGNOppositeNormalProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec)
open PlanarAux (score perp)
theorem general_physical_four_ray_labelled_opposites_from_limits {f : Nat}
    (x y : Nat→Fin (4+f)→Fin ((4+f)+2)→R) (T : Nat→R) (K B : R)
    (w : Nat→Fin (4+f)→R) (ω : Fin (4+f)→R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hw : ∀ t i,0<w t i ∧ w t i≤B)
    (hwL : ∀ i,RealConverges (fun t=>w t i) (ω i))
    (hhA : ∀ i : Fin 2,ω (triA (b:=2) (f:=f) i)=0)
    (hhB : ∀ i : Fin 2,ω (triB (a:=2) (f:=f) i)=0)
    (hfin : ∀ t (r : Fin f),w t (triF (a:=2) (b:=2) r)=1)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (v : Fin (4+f)→Fin ((4+f)+2)→R)
    (hraw : ∀ i k,RealConverges (fun t=>pairCenter (x t i) (y t i) k) 0)
    (hv : ∀ i k,RealConverges (fun t=>w t i*scaledCenter (x t) (y t) (T t) i k) (v i k))
    (ha : ∀ j k,RealConverges (fun t=>physicalAxis (x t) (y t) j k) (basisVec (Fin.castAdd 2 j) k))
    (hnzA : ∀ i : Fin 2,∃ j,v (triA (b:=2) (f:=f) i) j≠0)
    (hnzB : ∀ i : Fin 2,∃ j,v (triB (a:=2) (f:=f) i) j≠0)
    (hopA : PlanarAux.OppositePlanarRays (arbitraryOppositePoint (v (triA (b:=2) (f:=f) 0))) (arbitraryOppositePoint (v (triA (b:=2) (f:=f) 1))))
    (hopB : PlanarAux.OppositePlanarRays (arbitraryOppositePoint (v (triB (a:=2) (b:=2) (f:=f) 0))) (arbitraryOppositePoint (v (triB (a:=2) (b:=2) (f:=f) 1))))
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((f+2:Nat):R)*((f+2:Nat):R)-((f+2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  let X := fun t=>scaledCenter (x t) (y t) (T t)
  have canon i : ∀ j,dot (v i) (basisVec (Fin.castAdd 2 j))=0 :=
    mixed_scale_rescaled_pair_normal x y T K w B hT ht hk
      (fun t i=>⟨AwgnFieldToolkit.le_of_lt (hw t i).1,(hw t i).2⟩)
      hu cap v (fun j=>basisVec (Fin.castAdd 2 j)) hraw hv ha i
  have headv i j : v i (Fin.castAdd 2 j)=0 := by
    have E := canon i j
    rwa [basis_dot] at E
  have cp t i j (ne : i≠j) : dot (X t i) (X t j)≤K := by
    obtain ⟨A,B,C,D⟩ := cap t i j ne
    have F := (physical_pair_sharp_box (x t) (y t) (T t) K A B C D).1
    change 0≤K-dot (X t i) (X t j) at F
    grind
  have cross (i j : Fin (4+f)) (ne : i≠j) (z : ω i=0) :
      score (arbitraryOppositePoint (v i)) (arbitraryOppositePoint (v j))≤0 := by
    rw [←arbitrary_opposite_point_score (headv i)]
    have P := limit_mul _ _ _ _ (hwL i) (hwL j)
    rw [z,AwgnFieldToolkit.zero_mul] at P
    exact mixed_scale_cross_limit_nonpositive X w v K
      (fun t i=>AwgnFieldToolkit.le_of_lt (hw t i).1) cp hv ne P
  have positive (i : Fin (4+f)) (h : ∃ j,v i j≠0) : 0<score (arbitraryOppositePoint (v i)) (arbitraryOppositePoint (v i)) := by
    rw [←arbitrary_opposite_point_score (headv i)]
    have H := AwgnFieldProjection.dot_self_nonneg (v i)
    by_cases E : dot (v i) (v i)=0
    · obtain ⟨j,hj⟩ := h
      exact False.elim (hj (AwgnFieldProjection.dot_self_eq_zero _ E j))
    · grind
  have neAB (i j : Fin 2) :
      triA (b:=2) (f:=f) i≠triB (a:=2) (b:=2) (f:=f) j := by
    intro E
    have H := congrArg Fin.val E
    change i.val=2+j.val at H
    omega
  have pol := planar_opposite_finite_polar _ _ (arbitraryOppositePoint (v (triB (a:=2) (b:=2) (f:=f) 0))) hopA
    (cross _ _ (neAB 0 0) (hhA 0)) (cross _ _ (neAB 1 0) (hhA 1))
  have ori := planar_nonzero_perp_of_orthogonal _ _ (positive _ (hnzA 0)) (positive _ (hnzB 0)) pol
  obtain ⟨N,hN⟩ := eventual_axis_independence_of_canonical_limit (fun t=>physicalAxis (x t) (y t)) ha
  obtain ⟨J,hJ⟩ := normal_head_eventually_trivial (fun t=>physicalAxis (x t) (y t)) ha
  let M := N+J
  let τ := fun t=>t+M
  have low := general_physical_four_ray_cross_from_limits (fun t=>x (τ t)) (fun t=>y (τ t))
    (fun t=>T (τ t)) K B (fun t=>w (τ t)) ω
    (divergence_after_common_tail T hT M) (fun t=>ht _) hk (fun t=>hw _)
    (fun i=>convergence_after_common_tail _ _ (hwL i) M) hhA hhB (fun t r=>hfin (τ t) r)
    (fun t=>hu _) (fun t=>cap _) v
    (fun i k=>convergence_after_common_tail _ _ (hraw i k) M)
    (fun i k=>convergence_after_common_tail _ _ (hv i k) M)
    (fun j k=>convergence_after_common_tail _ _ (ha j k) M)
    (fun t=>hN (τ t) (by dsimp [τ,M];omega))
    (fun t=>hJ (τ t) (by dsimp [τ,M];omega))
    hnzA hnzB hopA hopB ori φ hφ0 hφ1
  intro ε hε
  obtain ⟨K₀,H⟩ := low ε hε
  refine ⟨K₀+M,fun t ht=>?_⟩
  have P := H (t-M) (by omega)
  have eq : τ (t-M)=t := by dsimp [τ];omega
  rwa [eq] at P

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
