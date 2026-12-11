import AWGNMixedScaleNormalLimits
import AWGNPlanarPolarBranches
import AWGNPackedPairSiteMass

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec)

theorem physical_two_independent_ray_lower
    (x y : Nat→Fin 5→Fin (5+2)→R) (T : Nat→R) (K B : R)
    (w : Nat→Fin 5→R) (w0 : Fin 5→R)
    (hT : DivergesPositively T) (hT0 : ∀ n,0<T n) (hK : 0≤K)
    (hw : ∀ t i,0≤w t i ∧ w t i≤B)
    (hwL : ∀ i,RealConverges (fun t=>w t i) (w0 i))
    (z₀ : w0 0=0) (z₁ : w0 1=0)
    (hw₁ : ∀ t,w t 2=1 ∧ w t 3=1 ∧ w t 4=1)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (v : Fin 5→Fin (5+2)→R)
    (hraw : ∀ i k,RealConverges (fun t=>pairCenter (x t i) (y t i) k) 0)
    (hv : ∀ i k,RealConverges (fun t=>w t i*scaledCenter (x t) (y t) (T t) i k) (v i k))
    (ha : ∀ j k,RealConverges (fun t=>physicalAxis (x t) (y t) j k) (basisVec (Fin.castAdd 2 j) k))
    (hdet : PlanarAux.perp (normalPoint (v 0)) (normalPoint (v 1))≠0)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      24-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  let X := fun t=>scaledCenter (x t) (y t) (T t)
  have H := mixed_scale_rescaled_pair_normal x y T K w B hT hT0 hK hw hu cap v
    (fun j=>basisVec (Fin.castAdd 2 j)) hraw hv ha
  have V (i j : Fin 5) : v i (Fin.castAdd 2 j)=0 := by
    have G := H i j
    rwa [basis_dot] at G
  have hc t i j (ne : i≠j) : dot (X t i) (X t j)≤K := by
    obtain ⟨A,B,C,D⟩ := cap t i j ne
    have F := (physical_pair_sharp_box (x t) (y t) (T t) K A B C D).1
    change 0≤K-dot (X t i) (X t j) at F
    grind
  have cross (i j : Fin 5) (ne : i≠j) (z : w0 i=0) :
      PlanarAux.score (normalPoint (v i)) (normalPoint (v j))≤0 := by
    rw [←normal_point_score (V i)]
    have P := limit_mul _ _ _ _ (hwL i) (hwL j)
    rw [z,AwgnFieldToolkit.zero_mul] at P
    exact mixed_scale_cross_limit_nonpositive X w v K (fun t i=>(hw t i).1) hc hv ne P
  have aa := cross 0 1 (by decide) z₀
  have p₂ := cross 0 2 (by decide) z₀
  have p₃ := cross 0 3 (by decide) z₀
  have p₄ := cross 0 4 (by decide) z₀
  have q₂ := cross 1 2 (by decide) z₁
  have q₃ := cross 1 3 (by decide) z₁
  have q₄ := cross 1 4 (by decide) z₁
  have A := PlanarAux.planar_nonacute_rays_acute_polar _ _ _ _ aa hdet p₂ q₂ p₃ q₃
  have B := PlanarAux.planar_nonacute_rays_acute_polar _ _ _ _ aa hdet p₂ q₂ p₄ q₄
  have C := PlanarAux.planar_nonacute_rays_acute_polar _ _ _ _ aa hdet p₃ q₃ p₄ q₄
  rw [←normal_point_score (V 2)] at A B
  rw [←normal_point_score (V 3)] at C
  let e : PlanarAux.Edge := ⟨(2,3),by decide⟩
  let f : PlanarAux.Edge := ⟨(2,4),by decide⟩
  let g : PlanarAux.Edge := ⟨(3,4),by decide⟩
  have hv₂ j : RealConverges (fun t=>X t 2 j) (v 2 j) := by
    have O := hv 2 j
    have F : (fun t=>w t 2*X t 2 j)=(fun t=>X t 2 j) := by
      funext t; rw [(hw₁ t).1]; grind
    rwa [F] at O
  have hv₃ j : RealConverges (fun t=>X t 3 j) (v 3 j) := by
    have O := hv 3 j
    have F : (fun t=>w t 3*X t 3 j)=(fun t=>X t 3 j) := by
      funext t; rw [(hw₁ t).2.1]; grind
    rwa [F] at O
  have hv₄ j : RealConverges (fun t=>X t 4 j) (v 4 j) := by
    have O := hv 4 j
    have F : (fun t=>w t 4*X t 4 j)=(fun t=>X t 4 j) := by
      funext t; rw [(hw₁ t).2.2]; grind
    rwa [F] at O
  have L := limit_add _ _ _ _
    (limit_add _ _ _ _
      (limit_dot _ _ _ _ hv₂ hv₃) (limit_dot _ _ _ _ hv₂ hv₄))
    (limit_dot _ _ _ _ hv₃ hv₄)
  intro ε hε
  obtain ⟨N,HN⟩ := L (ε/8) (by grind)
  refine ⟨N,fun t ht=>?_⟩
  have Z := HN t ht
  have G := three_centroid_edges_bound_paired_sites φ (T t*T t) (x t) (y t) hφ0 hφ1
    (show e≠f by decide) (show e≠g by decide) (show f≠g by decide)
  dsimp [e,f,g] at G
  have vx i j : dot (X t i) (X t j) =
    (T t*T t)*dot (pairCenter (x t i) (y t i)) (pairCenter (x t j) (y t j)) :=
    scale_center_dot (x t) (y t) (T t) i j
  dsimp only at Z
  rw [vx 2 3,vx 2 4,vx 3 4] at Z
  have J := Z.2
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
