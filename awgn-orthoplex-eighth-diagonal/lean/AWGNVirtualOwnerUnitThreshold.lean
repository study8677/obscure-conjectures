import AWGNThreeOwnerVirtualMassRatioLimits
import AWGNEighthExteriorVirtualFiniteReceiver

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel)

set_option maxHeartbeats 1000000 in
theorem virtual_singleton_weight_eventually_at_least_unit
    (w lam z s nu : Nat→R)
    (wp : ∀ t,0<w t) (lp : ∀ t,0<lam t) (zp : ∀ t,0<z t) (sp : ∀ t,0<s t)
    (nuE : ∀ t,nu t=z t*lam t/w t)
    (wL : RealConverges (fun t=>w t/lam t) 0)
    (sL : RealConverges (fun t=>s t/z t) 0) :
    ∃ J : Nat,∀ t,1≤nu (t+J)/s (t+J) := by
  have H := limit_mul _ _ _ _ wL sL
  rw [AwgnFieldToolkit.zero_mul] at H
  obtain ⟨J,h⟩ := H 1 (by grind only)
  refine ⟨J,fun t=>?_⟩
  let T := t+J
  have P := (h T (by dsimp [T];omega)).2
  have WP := (dual_positive_quantities_nonzero _ _ (wp T) (lp T)).2.2.2
  have SP := (dual_positive_quantities_nonzero _ _ (sp T) (zp T)).2.2.2
  have qp : 0<nu T := by
    rw [nuE]
    exact (dual_positive_quantities_nonzero _ _ (mul_pos (zp T) (lp T)) (wp T)).2.2.2
  have RP := (dual_positive_quantities_nonzero _ _ qp (sp T)).2.2.2
  have I := (div_mul_cancel (a:=w T) (show lam T≠0 by have Z:=lp T;grind only))
  have L := (div_mul_cancel (a:=s T) (show z T≠0 by have Z:=zp T;grind only))
  have Rm := (div_mul_cancel (a:=nu T) (show s T≠0 by have Z:=sp T;grind only))
  have NU := (div_mul_cancel (a:=z T*lam T) (show w T≠0 by have Z:=wp T;grind only))
  have E : (nu T/s T)*(w T/lam T)*(s T/z T)=1 := by
    have U : ((nu T/s T)*(w T/lam T)*(s T/z T))*(lam T*z T)=nu T*w T := by
      calc
        _ = ((nu T/s T)*s T)*((w T/lam T)*lam T) := by
          have Q : ((nu T/s T)*(w T/lam T)*(s T/z T))*(lam T*z T)=
              ((nu T/s T)*((s T/z T)*z T))*((w T/lam T)*lam T) := by grind only
          rw [Q,L]
        _ = _ := by rw [Rm,I]
    rw [←nuE T] at NU
    have D := mul_pos (lp T) (zp T)
    apply AwgnFieldToolkit.le_antisymm <;> apply PlanarAux.planar_le_of_pos_mul_right D <;>
      rw [U,NU] <;> grind only
  have B := mul_le_mul_of_nonneg_left (show (w T/lam T)*(s T/z T)≤1 by grind only) (le_of_lt RP)
  change (1:R)≤nu T/s T
  grind only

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
