import AWGNConvexOppositePairRetune
import AWGNVanishingOwnerRowCoupling
import AWGNDualOwnRowsAssembly

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)

theorem orthogonal_residual_zero_limit {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (hW : ∀ t,CoordinateIndependent (W t)) (h0 : CoordinateIndependent W0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Q : Nat→Fin d→R) (QL : ∀ j,RealConverges (fun t=>Q t j) 0) :
    ∀ j,RealConverges (fun t=>orthogonalResidual (W t) (hW t) (Q t) j) 0 := by
  intro j
  have c := vanishing_input_projection_coefficients W W0 hW h0 WL Q QL
  have L := limit_finSum (fun t i=>projectionCoefficients (W t) (hW t) (Q t) i*W t i j)
    (fun i=>0*W0 i j) (fun i=>limit_mul _ _ _ _ (c i) (WL i j))
  simp only [AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero] at L
  have H := limit_sub _ _ _ _ (QL j) L
  simpa only [orthogonalResidual,coordinates,show (0:R)-0=0 by grind only] using H

theorem reference_dot_own_projection {n d : Nat}
    (W : Fin n→Fin d→R) (h : CoordinateIndependent W) (E U : Fin d→R)
    (en : ∀ i,dot E (W i)=0) :
    dot E U=dot E (orthogonalResidual W h U) := by
  unfold orthogonalResidual
  rw [AwgnFieldProjection.dot_sub,AwgnFieldProjection.dot_coordinates]
  simp only [en,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
  grind only

set_option maxHeartbeats 2200000 in
theorem physical_convex_pair_ray_retune {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (hW : ∀ t,CoordinateIndependent (W t)) (h0 : CoordinateIndependent W0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→Fin 2→Fin d→R) (E : Nat→Fin d→R)
    (β inv : Nat→Fin 2→R) (v : Fin 2→Fin d→R) (e : Fin d→R) (D : Fin 2→R)
    (bp : ∀ t i,0<β t i) (ip : ∀ t i,0<inv t i)
    (bm : ∀ t,finSum (β t)=1)
    (density : ∀ i,RealConverges (fun t=>inv t i/β t i) (D i))
    (zL : ∀ i j,RealConverges (fun t=>inv t i*Z t i j) (v i j))
    (eL : ∀ j,RealConverges (fun t=>E t j) (e j))
    (en : ∀ t i,dot (E t) (W t i)=0)
    (pos : 0<dot e (v 0)) (neg : dot e (v 1)<0)
    (QL : ∀ j,RealConverges (fun t=>orthogonalResidual (W t) (hW t) (coordinates (Z t) (β t)) j) 0) :
    ∃ J : Nat,∃ γ : Nat→Fin 2→R,
      (∀ t,finSum (γ t)=1) ∧
      (∀ t i,0<γ t i ∧ β (t+J) i≤2*γ t i ∧ γ t i≤2*β (t+J) i) ∧
      (∀ t,dot (E (t+J)) (coordinates (Z (t+J)) (γ t))=0) ∧
      ∀ j,RealConverges (fun t=>orthogonalResidual (W (t+J)) (hW (t+J)) (coordinates (Z (t+J)) (γ t)) j) 0 := by
  let U := fun t=>coordinates (Z t) (β t)
  let Q := fun t=>orthogonalResidual (W t) (hW t) (U t)
  have L := limit_dot E Q e (fun _=>0) eL QL
  rw [AwgnFieldProjection.dot_zero_right] at L
  have eq : (fun t=>dot (E t) (U t))=(fun t=>dot (E t) (Q t)) :=
    funext (fun t=>reference_dot_own_projection _ _ _ _ (en t))
  obtain ⟨J,γ,m,gp,c,δ⟩ := moving_convex_pair_ray_retune Z E β inv v e D bp ip bm density zL eL pos neg
    (by change RealConverges (fun t=>dot (E t) (U t)) 0; rwa [eq])
  let M := fun t=>coordinates (Z (t+J)) (γ t)
  let C := fun t j=>M t j-U (t+J) j
  have F t : M t=(fun j=>U (t+J) j+C t j) := by funext j;dsimp [C];grind only
  have PL := orthogonal_residual_zero_limit (fun t=>W (t+J)) W0 (fun t=>hW (t+J)) h0
    (fun i j=>convergence_after_common_tail _ _ (WL i j) J) C δ
  refine ⟨J,γ,m,gp,c,fun j=>?_⟩
  have H := limit_add _ _ _ _ (convergence_after_common_tail _ _ (QL j) J) (PL j)
  rw [AwgnFieldToolkit.zero_add] at H
  change RealConverges (fun t=>orthogonalResidual (W (t+J)) (hW (t+J)) (M t) j) 0
  have E' : (fun t=>orthogonalResidual (W (t+J)) (hW (t+J)) (M t) j)=
      (fun t=>orthogonalResidual (W (t+J)) (hW (t+J)) (U (t+J)) j+
        orthogonalResidual (W (t+J)) (hW (t+J)) (C t) j) := by
    funext t
    rw [F t,orthogonal_residual_add_vectors]
  rwa [E']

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
