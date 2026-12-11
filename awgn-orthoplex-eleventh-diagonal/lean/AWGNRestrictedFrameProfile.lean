import AWGNPhysicalOwnRowsUniform
import AWGNSingletonMixedCompactDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)
open AwgnFieldToolkit (mul_le_mul_of_nonneg_left)

theorem any_owner_subframe_preserves_normalized_limit {n r d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (p : Fin r→Fin n) (pinj : ∀ i j,p i=p j→i=j)
    (hW : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (s : Nat→R) (N : Nat→Fin n→R) (A : Nat→Fin d→R) (M w : Nat→R)
    (H Q : R) (v : Fin d→R) (nv : R)
    (shrN : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (w0 : ∀ t,0≤w t) (wn : RealConverges (fun t=>w t*M t) nv)
    (vl : ∀ j,RealConverges (fun t=>w t*A t j) (v j))
    (gc : ∀ t i j,realAbs (axisDefect (W t) i j)≤H*(s t*N t i)*(s t*N t j))
    (xc : ∀ t j,realAbs (dot (A t) (W t j))≤Q*(s t*N t j)*M t) :
    ∀ j,RealConverges (fun t=>w t*orthogonalResidual (fun i=>W t (p i)) (hW t) (A t) j) (v j) := by
  let E := fun t i=>W t (p i)
  have D t i j : axisDefect (E t) i j=axisDefect (W t) (p i) (p j) := by
    by_cases h : i=j
    · subst j
      simp [axisDefect,E]
    · have J : p i≠p j := fun D=>h (pinj i j D)
      simp [axisDefect,E,h,J]
  have gc' i j : RealConverges (fun t=>H*(s t*N t (p i))*(s t*N t (p j))) 0 := by
    have A := limit_mul _ _ _ _ (limit_const H) (shrN (p i))
    rw [AwgnFieldToolkit.mul_zero] at A
    have B := limit_mul _ _ _ _ A (shrN (p j))
    rwa [AwgnFieldToolkit.zero_mul] at B
  have xc' i : RealConverges (fun t=>Q*(s t*N t (p i))*(w t*M t)) 0 := by
    have A := limit_mul _ _ _ _ (limit_const Q) (shrN (p i))
    rw [AwgnFieldToolkit.mul_zero] at A
    have B := limit_mul _ _ _ _ A wn
    rwa [AwgnFieldToolkit.zero_mul] at B
  have box t i : realAbs (dot (E t i) (fun j=>w t*A t j))≤Q*(s t*N t (p i))*(w t*M t) := by
    rw [dot_scale_right_real,site_abs_mul_nonnegative _ _ (w0 t),dot_comm]
    have H := mul_le_mul_of_nonneg_left (xc t (p i)) (w0 t)
    dsimp [E]
    grind only
  have P := normalized_profile_limit_through_moving_frame E (fun i=>W0 (p i))
    (fun t j=>w t*A t j) v (fun i=>WL (p i)) vl
    (fun t i j=>H*(s t*N t (p i))*(s t*N t (p j))) (fun t i=>Q*(s t*N t (p i))*(w t*M t))
    gc' xc' ⟨0,fun t _=>⟨fun i j=>by rw [D];exact gc t (p i) (p j),box t⟩⟩
  intro j
  have Eq : (fun t=>movingResidual E (fun t j=>w t*A t j) t j)=
      (fun t=>w t*orthogonalResidual (E t) (hW t) (A t) j) := by
    funext t
    rw [moving_residual_eq_registered E _ t (hW t),fixed_frame_residual_scale]
  have PJ := P j
  rwa [Eq] at PJ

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
