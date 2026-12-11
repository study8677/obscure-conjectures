import AWGNMixedScaleNormalLimits
import AWGNPlanarPolarBranches
import AWGNPhysicalSingleResidual
import AWGNPhysicalThreeResidualEdges

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates basisVec finSum CoordinateIndependent)

theorem three_spanning_rays_residual_dot_zero
    (x y : Nat→Fin 5→Fin (5+2)→R) (T : Nat→R) (K B : R)
    (w : Nat→Fin 5→R) (ω : Fin 5→R)
    (hT : DivergesPositively T) (hT0 : ∀ n,0<T n) (hK : 0≤K)
    (hw : ∀ t i,0≤w t i ∧ w t i≤B)
    (hwL : ∀ i,RealConverges (fun t=>w t i) (ω i))
    (hh : ∀ i : Fin 3,ω (spanThreeIndex i)=0)
    (hfin : ∀ t r,w t (twoResidualIndex r)=1)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (v : Fin 5→Fin (5+2)→R)
    (hraw : ∀ i k,RealConverges (fun t=>pairCenter (x t i) (y t i) k) 0)
    (hv : ∀ i k,RealConverges (fun t=>w t i*scaledCenter (x t) (y t) (T t) i k) (v i k))
    (ha : ∀ j k,RealConverges (fun t=>physicalAxis (x t) (y t) j k) (basisVec (Fin.castAdd 2 j) k))
    (p q u : R) (hp : 0<p) (hq : 0<q) (h_u : 0<u)
    (hdet : PlanarAux.perp (normalPoint (v (spanThreeIndex 0))) (normalPoint (v (spanThreeIndex 1)))≠0)
    (h₁ : p*(normalPoint (v (spanThreeIndex 0))).x+q*(normalPoint (v (spanThreeIndex 1))).x+
      u*(normalPoint (v (spanThreeIndex 2))).x=0)
    (h₂ : p*(normalPoint (v (spanThreeIndex 0))).y+q*(normalPoint (v (spanThreeIndex 1))).y+
      u*(normalPoint (v (spanThreeIndex 2))).y=0) :
    RealConverges (fun t=>dot (scaledCenter (x t) (y t) (T t) (twoResidualIndex 0))
      (scaledCenter (x t) (y t) (T t) (twoResidualIndex 1))) 0 := by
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
  have cross (i : Fin 3) (j : Fin 2) :
      PlanarAux.score (normalPoint (v (spanThreeIndex i))) (normalPoint (v (twoResidualIndex j)))≤0 := by
    rw [←normal_point_score (V _)]
    have P := limit_mul _ _ _ _ (hwL (spanThreeIndex i)) (hwL (twoResidualIndex j))
    rw [hh i,AwgnFieldToolkit.zero_mul] at P
    exact mixed_scale_cross_limit_nonpositive X w v K (fun t i=>(hw t i).1) hc hv
      (span_three_ne_residual i j) P
  have zero r : (normalPoint (v (twoResidualIndex r))).x=0 ∧
      (normalPoint (v (twoResidualIndex r))).y=0 :=
    PlanarAux.planar_positive_span_polar_zero _ _ _ _ p q u hp hq h_u hdet h₁ h₂ (cross 0 r) (cross 1 r) (cross 2 r)
  have form r k : RealConverges (fun t=>X t (twoResidualIndex r) k) (v (twoResidualIndex r) k) := by
    have G := hv (twoResidualIndex r) k
    have E : (fun t=>w t (twoResidualIndex r)*X t (twoResidualIndex r) k)=(fun t=>X t (twoResidualIndex r) k) := by
      funext t
      rw [hfin t r]
      grind
    rwa [E] at G
  have J := limit_dot _ _ _ _ (form 0) (form 1)
  have E : dot (v (twoResidualIndex 0)) (v (twoResidualIndex 1))=0 := by
    rw [normal_point_score (V _)]
    unfold PlanarAux.score
    have j0 := zero 0
    have j1 := zero 1
    grind
  rwa [E] at J

/-- Final assembly of the three-heavy spanning branch, once the exact balanced
projected convex combination and the two small profile coefficients are provided. -/
theorem physical_three_spanning_projection_lower
    (x y : Nat→Fin 5→Fin (5+2)→R) (T LA : Nat→R) (K : R)
    (ht : ∀ t,0<T t) (hk : 0≤K) (hLA : ∀ t,0≤LA t)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (α : Nat→Fin 3→R) (hα : ∀ t i,0≤α t i) (hm : ∀ t,finSum (α t)=1)
    (h : ∀ t,CoordinateIndependent (physicalAxis (x t) (y t)))
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    let X := fun t=>scaledCenter (x t) (y t) (T t)
    let V := fun t=>physicalAxis (x t) (y t)
    let N := fun t=>siteProfile (X t)
    let s := fun t=>(1:R)/T t
    let C := K+1
    let A := fun t=>coordinates (fun i=>X t (spanThreeIndex i)) (α t)
    let P := fun t=>2*C*finSum (fun i=>α t i*N t (spanThreeIndex i))
    let SF := fun t=>finSum (fun r : Fin 2=>N t (twoResidualIndex r)*N t (twoResidualIndex r))
    (∀ t i,N t (spanThreeIndex i)≤LA t*α t i)→
    (∀ t,(C*s t*s t)*finSum (fun i=>N t i*N t i)≤1/2)→
    RealConverges (fun t=>P t*s t*s t*LA t) 0→
    (∀ r : Fin 2,RealConverges (fun t=>P t*(C*N t (twoResidualIndex r))*s t*s t*SF t) 0)→
    (∀ t k,orthogonalResidual (V t) (h t) (A t) k=0)→
    RealConverges (fun t=>dot (X t (twoResidualIndex 0)) (X t (twoResidualIndex 1))) 0→
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      24-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  intro X V N s C A P SF bal sm hA hB zeroProjection rz
  apply physical_three_weighted_residual_edges_lower x y T α hα hm φ hφ0 hφ1 _ rz
  intro r
  let W := fun t=>dot (orthogonalResidual (V t) (h t) (A t))
    (orthogonalResidual (V t) (h t) (X t (twoResidualIndex r)))
  have W0 : W=fun _=>0 := by
    funext t
    have E : orthogonalResidual (V t) (h t) (A t)=fun _=>0 := funext (zeroProjection t)
    dsimp only [W]
    rw [E,dot_comm,AwgnFieldProjection.dot_zero_right]
  have L := physical_single_residual_limit (a:=3) (f:=2) x y T LA K ht hk hLA hu cap α hα hm r h
    bal sm hA (hB r) (show ∃ L : R,∃ N : Nat,∀ t,N≤t→L≤W t from
      ⟨0,0,fun t _=>by rw [W0]; exact AwgnFieldToolkit.le_refl⟩)
  change RealConverges (fun t=>dot (A t) (X t (twoResidualIndex r))-W t) 0 at L
  rw [W0] at L
  have E : (fun t=>dot (A t) (X t (twoResidualIndex r))-0)=
      (fun t=>dot (A t) (X t (twoResidualIndex r))) := funext (fun _=>by grind)
  rwa [E] at L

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
