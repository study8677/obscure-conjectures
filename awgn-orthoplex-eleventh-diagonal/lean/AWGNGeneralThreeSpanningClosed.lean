import AWGNSpanningConvexWeights
import AWGNGeneralPhysicalThreeSpanning

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates basisVec finSum finSum_scale CoordinateIndependent)

/-- The positive-span three-ray branch: weights, cancellations, finite
residual transfer and smallness are derived, not supplied hypotheses. -/
theorem general_physical_three_spanning_closed_from_limits {f : Nat}
    (x y : Nat→Fin (3+f)→Fin ((3+f)+2)→R) (T : Nat→R) (K B : R)
    (w : Nat→Fin (3+f)→R) (ω : Fin (3+f)→R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hw : ∀ t i,0<w t i ∧ w t i≤B)
    (hwL : ∀ i,RealConverges (fun t=>w t i) (ω i))
    (hh : ∀ i : Fin 3,ω (generalThreeAnchor i)=0)
    (hfin : ∀ t r,w t (generalThreeResidual r)=1)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (v : Fin (3+f)→Fin ((3+f)+2)→R)
    (hraw : ∀ i k,RealConverges (fun t=>pairCenter (x t i) (y t i) k) 0)
    (hv : ∀ i k,RealConverges (fun t=>w t i*scaledCenter (x t) (y t) (T t) i k) (v i k))
    (ha : ∀ j k,RealConverges (fun t=>physicalAxis (x t) (y t) j k) (basisVec (Fin.castAdd 2 j) k))
    (hind : ∀ t,CoordinateIndependent (physicalAxis (x t) (y t)))
    (hhead : ∀ t,TrivialKernel (normalHead (physicalAxis (x t) (y t))))
    (hnz : ∀ i : Fin 3,∃ j,v (generalThreeAnchor i) j≠0)
    (p q u : R) (hp : 0<p) (hq : 0<q) (h_u : 0<u)
    (hdet : PlanarAux.perp (arbitraryOppositePoint (v (generalThreeAnchor 0))) (arbitraryOppositePoint (v (generalThreeAnchor 1)))≠0)
    (h₁ : p*(arbitraryOppositePoint (v (generalThreeAnchor 0))).x+q*(arbitraryOppositePoint (v (generalThreeAnchor 1))).x+
      u*(arbitraryOppositePoint (v (generalThreeAnchor 2))).x=0)
    (h₂ : p*(arbitraryOppositePoint (v (generalThreeAnchor 0))).y+q*(arbitraryOppositePoint (v (generalThreeAnchor 1))).y+
      u*(arbitraryOppositePoint (v (generalThreeAnchor 2))).y=0)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((f+1:Nat):R)*((f+1:Nat):R)-((f+1:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  let X := fun t=>scaledCenter (x t) (y t) (T t)
  let V := fun t=>physicalAxis (x t) (y t)
  let N := fun t=>siteProfile (X t)
  let s := fun t=>(1:R)/T t
  let C : R := K+1
  let Y := fun t (i : Fin 3)=>orthogonalResidual (V t) (hind t) (X t (generalThreeAnchor i))
  let Z := fun t=>C*s t*s t*finSum (fun i=>N t i*N t i)
  have canon i : ∀ j,dot (v i) (basisVec (Fin.castAdd 2 j))=0 :=
    mixed_scale_rescaled_pair_normal x y T K w B hT ht hk
      (fun t i=>⟨AwgnFieldToolkit.le_of_lt (hw t i).1,(hw t i).2⟩)
      hu cap v (fun j=>basisVec (Fin.castAdd 2 j)) hraw hv ha i
  have proj := mixed_scale_projection_convergence V X w v hind ha hv canon
  have hshr := scaled_site_profile_near_zero x y T ht hT hraw
  have hZ : RealConverges Z 0 := by
    have P := limit_finSum (fun t i=>(s t*N t i)*(s t*N t i)) (fun _=>(0:R)*0)
       (fun i=>limit_mul _ _ _ _ (hshr i) (hshr i))
    have Q := limit_mul _ _ _ _ (limit_const C) P
    simp only [AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.mul_zero] at Q
    have E : (fun t=>C*finSum (fun i=>(s t*N t i)*(s t*N t i)))=Z := by
      funext t
      have F : (fun i=>(s t*N t i)*(s t*N t i))=(fun i=>(s t*s t)*(N t i*N t i)) := by
        funext i
        grind
      rw [F,AwgnFieldProjection.finSum_scale]
      dsimp [Z]
      grind
    rwa [E] at Q
  obtain ⟨J₀,H₀⟩ := hZ (1/2) (by grind)
  have zsmall t (H : J₀≤t) : Z t≤1/2 := by
    have P := (H₀ t H).1
    grind
  have n0 t i : 0≤N t i := by have H := site_profile_ge_one (X t) i;grind
  have WN i : RealConverges (fun t=>w t (generalThreeAnchor i)*N t (generalThreeAnchor i))
      (coordSize (v (generalThreeAnchor i))) := by
    have P := weighted_site_profile_limit X (fun t=>w t (generalThreeAnchor i)) (ω (generalThreeAnchor i))
      (v (generalThreeAnchor i)) (generalThreeAnchor i)
      (fun t=>AwgnFieldToolkit.le_of_lt (hw t _).1) (hwL _) (hv _)
    rw [hh i,AwgnFieldToolkit.zero_add] at P
    exact P
  obtain ⟨J₁,α,LA,hα,hm,hLA,bal,cancel,lbudget⟩ := span_convex_weights_common_tail
    (fun t=>V (t+J₀)) (fun t=>Y (t+J₀)) (fun t=>hhead (t+J₀))
    (fun t i j=>orthogonal_residual_spec (V (t+J₀)) (hind (t+J₀)) (X (t+J₀) (generalThreeAnchor j)) i)
    (fun t i=>w (t+J₀) (generalThreeAnchor i)) (fun t i=>N (t+J₀) (generalThreeAnchor i))
    (fun t=>s (t+J₀)) C (fun t i=>(hw (t+J₀) _).1)
    (fun t i=>n0 (t+J₀) _) (fun t=>AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ (ht (t+J₀))))
    (by dsimp [C];grind)
    (arbitraryOppositePoint (v (generalThreeAnchor 0))) (arbitraryOppositePoint (v (generalThreeAnchor 1))) (arbitraryOppositePoint (v (generalThreeAnchor 2)))
    (fun i=>coordSize (v (generalThreeAnchor i)))
    (convergence_after_common_tail _ _ (proj (generalThreeAnchor 0) (Fin.natAdd (3+f) (0:Fin 2))) J₀)
    (convergence_after_common_tail _ _ (proj (generalThreeAnchor 0) (Fin.natAdd (3+f) (1:Fin 2))) J₀)
    (convergence_after_common_tail _ _ (proj (generalThreeAnchor 1) (Fin.natAdd (3+f) (0:Fin 2))) J₀)
    (convergence_after_common_tail _ _ (proj (generalThreeAnchor 1) (Fin.natAdd (3+f) (1:Fin 2))) J₀)
    (convergence_after_common_tail _ _ (proj (generalThreeAnchor 2) (Fin.natAdd (3+f) (0:Fin 2))) J₀)
    (convergence_after_common_tail _ _ (proj (generalThreeAnchor 2) (Fin.natAdd (3+f) (1:Fin 2))) J₀)
    (fun i=>convergence_after_common_tail _ _ (WN i) J₀)
    (fun i=>site_l1_positive_of_nonzero _ (hnz i))
    (fun i=>convergence_after_common_tail _ _ (hshr (generalThreeAnchor i)) J₀)
    p q u hp hq h_u hdet h₁ h₂
  let τ := fun t : Nat=>(t+J₁)+J₀
  have hfinN r : RealConverges (fun t=>N t (generalThreeResidual r)) (1+coordSize (v (generalThreeResidual r))) := by
    have E : ∀ k,RealConverges (fun t=>X t (generalThreeResidual r) k) (v (generalThreeResidual r) k) := by
      intro k
      have P := hv (generalThreeResidual r) k
      have H : (fun t=>w t (generalThreeResidual r)*X t (generalThreeResidual r) k)=
          fun t=>X t (generalThreeResidual r) k := by
        funext t
        rw [hfin t r]
        grind
      rwa [H] at P
    exact limit_add _ _ _ _ (limit_const 1) (coord_size_general_limit _ _ E)
  have hF := finite_receiver_product_budget_limit (a:=3) (f:=f)
    (fun t=>N (τ t)) (fun t=>s (τ t)) α (fun r=>1+coordSize (v (generalThreeResidual r))) C
    (fun t=>AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ (ht (τ t))))
    (fun t=>n0 (τ t)) hα hm
    (fun i=>convergence_after_common_tail _ _ (convergence_after_common_tail _ _ (hshr i) J₀) J₁)
    (fun r=>convergence_after_common_tail _ _ (convergence_after_common_tail _ _ (hfinN r) J₀) J₁)
  have zr := general_three_spanning_rays_residual_dot_zero x y T K B w ω hT ht hk
    (fun t i=>⟨AwgnFieldToolkit.le_of_lt (hw t i).1,(hw t i).2⟩) hwL hh hfin hu cap v hraw hv ha
    p q u hp hq h_u hdet h₁ h₂
  have zeroProj t k :
      orthogonalResidual (V (τ t)) (hind (τ t))
        (coordinates (fun i=>X (τ t) (generalThreeAnchor i)) (α t)) k=0 := by
    have G := weighted_projection_residual_commute (V (τ t)) (hind (τ t))
      (fun i=>X (τ t) (generalThreeAnchor i)) (α t)
    have Cx : coordinates (Y (τ t)) (α t)=fun _=>0 := cancel t
    exact (congrFun G k).trans (congrFun Cx k)
  have low := general_three_spanning_projection_lower
    (fun t=>x (τ t)) (fun t=>y (τ t)) (fun t=>T (τ t)) LA K
    (fun t=>ht (τ t)) hk hLA (fun t=>hu (τ t)) (fun t=>cap (τ t)) α hα hm
    (fun t=>hind (τ t)) φ hφ0 hφ1 bal
    (fun t=>zsmall (τ t) (by dsimp [τ];omega)) lbudget hF zeroProj
    (fun i j=>convergence_after_common_tail _ _ (convergence_after_common_tail _ _ (zr i j) J₀) J₁)
  intro ε hε
  obtain ⟨Nn,H⟩ := low ε hε
  refine ⟨Nn+J₁+J₀,fun t ht=>?_⟩
  let z := t-(J₁+J₀)
  have z0 : Nn≤z := by dsimp [z];omega
  have eq : τ z=t := by dsimp [τ,z];omega
  have P := H z z0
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
