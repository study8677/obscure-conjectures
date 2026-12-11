import AWGNGeneralPhysicalOppositeBranch
import AWGNTwoRayDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec)

/-- No invertibility assumptions on the time sequence: the axis and head
Gram solves are available on a common sufficiently late tail. -/
theorem general_physical_collinear_two_rays_from_rescaled_limits {k : Nat} (hk₁ : 1≤k)
    (x y : Nat→Fin (2+k)→Fin ((2+k)+2)→R) (T : Nat→R) (K B : R)
    (w : Nat→Fin (2+k)→R) (ω : Fin (2+k)→R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hw : ∀ t i,0<w t i ∧ w t i≤B)
    (hwL : ∀ i,RealConverges (fun t=>w t i) (ω i))
    (hh : ∀ i : Fin 2,ω (generalOppositeAnchor i)=0)
    (hfin : ∀ t r,w t (generalOppositeResidual r)=1)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (v : Fin (2+k)→Fin ((2+k)+2)→R)
    (hraw : ∀ i k,RealConverges (fun t=>pairCenter (x t i) (y t i) k) 0)
    (hv : ∀ i k,RealConverges (fun t=>w t i*scaledCenter (x t) (y t) (T t) i k) (v i k))
    (ha : ∀ j k,RealConverges (fun t=>physicalAxis (x t) (y t) j k) (basisVec (Fin.castAdd 2 j) k))
    (hnz : ∀ i : Fin 2,∃ j,v (generalOppositeAnchor i) j≠0)
    (hdet : PlanarAux.perp (arbitraryOppositePoint (v (generalOppositeAnchor 0)))
      (arbitraryOppositePoint (v (generalOppositeAnchor 1)))=0)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  have canon i : ∀ j,dot (v i) (basisVec (Fin.castAdd 2 j))=0 :=
    mixed_scale_rescaled_pair_normal x y T K w B hT ht hk
      (fun t i=>⟨AwgnFieldToolkit.le_of_lt (hw t i).1,(hw t i).2⟩)
      hu cap v (fun j=>basisVec (Fin.castAdd 2 j)) hraw hv ha i
  have headv i j : v i (Fin.castAdd 2 j)=0 := by
    have H := canon i j
    rwa [basis_dot] at H
  have pos i : 0<PlanarAux.score (arbitraryOppositePoint (v (generalOppositeAnchor i))) (arbitraryOppositePoint (v (generalOppositeAnchor i))) := by
    rw [←arbitrary_opposite_point_score (headv (generalOppositeAnchor i))]
    have H := AwgnFieldProjection.dot_self_nonneg (v (generalOppositeAnchor i))
    by_cases E : dot (v (generalOppositeAnchor i)) (v (generalOppositeAnchor i))=0
    · obtain ⟨j,hj⟩ := hnz i
      exact False.elim (hj (AwgnFieldProjection.dot_self_eq_zero _ E j))
    · grind
  let X := fun t=>scaledCenter (x t) (y t) (T t)
  have cp t i j (ne : i≠j) : dot (X t i) (X t j)≤K := by
    obtain ⟨A,B,C,D⟩ := cap t i j ne
    have F := (physical_pair_sharp_box (x t) (y t) (T t) K A B C D).1
    change 0≤K-dot (X t i) (X t j) at F
    grind
  have cross : PlanarAux.score (arbitraryOppositePoint (v (generalOppositeAnchor 0))) (arbitraryOppositePoint (v (generalOppositeAnchor 1)))≤0 := by
    rw [←arbitrary_opposite_point_score (headv (generalOppositeAnchor 0))]
    have P := limit_mul _ _ _ _ (hwL (generalOppositeAnchor 0)) (hwL (generalOppositeAnchor 1))
    rw [hh 0,AwgnFieldToolkit.zero_mul] at P
    exact mixed_scale_cross_limit_nonpositive X w v K (fun t i=>AwgnFieldToolkit.le_of_lt (hw t i).1) cp hv (by intro E; have H := congrArg Fin.val E; simp [generalOppositeAnchor] at H) P
  have hop := PlanarAux.collinear_nonacute_nonzero_are_opposite _ _ (pos 0) (pos 1) cross hdet
  obtain ⟨N,hN⟩ := eventual_axis_independence_of_canonical_limit (fun t=>physicalAxis (x t) (y t)) ha
  obtain ⟨J,hJ⟩ := normal_head_eventually_trivial (fun t=>physicalAxis (x t) (y t)) ha
  let M := N+J
  let τ := fun t=>t+M
  have low := general_physical_two_opposite_closed_from_limits hk₁ (fun t=>x (τ t)) (fun t=>y (τ t))
    (fun t=>T (τ t)) K B (fun t=>w (τ t)) ω
    (divergence_after_common_tail T hT M) (fun t=>ht _) hk (fun t=>hw _)
    (fun i=>convergence_after_common_tail _ _ (hwL i) M) hh (fun t=>hfin _)
    (fun t=>hu _) (fun t=>cap _) v
    (fun i k=>convergence_after_common_tail _ _ (hraw i k) M)
    (fun i k=>convergence_after_common_tail _ _ (hv i k) M)
    (fun j k=>convergence_after_common_tail _ _ (ha j k) M)
    (fun t=>hN (τ t) (by dsimp [τ,M];omega))
    (fun t=>hJ (τ t) (by dsimp [τ,M];omega))
    hnz hop φ hφ0 hφ1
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
