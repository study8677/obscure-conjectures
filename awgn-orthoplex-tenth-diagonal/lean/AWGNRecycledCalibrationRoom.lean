import AWGNScaledOwnerEntryBounds
import AWGNPairFirstRecycledBalance

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg div_mul_cancel)

theorem recycled_calibration_scaled_room (X g lam w α θ : Nat→R) (c : R)
    (X0 : ∀ t,0≤X t) (gp : ∀ t,0<g t) (lp : ∀ t,0<lam t) (wp : ∀ t,0<w t)
    (ap : ∀ t,0<α t) (tp : ∀ t,0<θ t)
    (cmp : ∀ t,lam t*α t≤2*θ t) (cp : 0<c)
    (cal : RealConverges (fun t=>g t*lam t/w t) c)
    (prior : RealConverges (fun t=>X t/(w t*α t)) 0) :
    RealConverges (fun t=>X t/(g t*θ t)) 0 := by
  have Rl := convergent_inverse_of_positive_limit _ _ cp cal
  have M := limit_mul _ _ _ _ prior Rl
  rw [AwgnFieldToolkit.zero_mul] at M
  have E : (fun t=>X t/(w t*α t)*(1/(g t*lam t/w t)))=(fun t=>X t/(g t*(lam t*α t))) := by
    funext t
    have ga : 0<g t*(lam t*α t) := mul_pos (gp t) (mul_pos (lp t) (ap t))
    have wa : 0<w t*α t := mul_pos (wp t) (ap t)
    have glw : 0<g t*lam t/w t := (dual_positive_quantities_nonzero _ _ (mul_pos (gp t) (lp t)) (wp t)).2.2.2
    have d1 := div_mul_cancel (a:=X t) (show w t*α t≠0 by grind only)
    have d2 := div_mul_cancel (a:=(1:R)) (show g t*lam t/w t≠0 by grind only)
    have d3 := div_mul_cancel (a:=g t*lam t) (show w t≠0 by have h:=wp t;grind only)
    have d4 := div_mul_cancel (a:=X t) (show g t*(lam t*α t)≠0 by grind only)
    have d5 := div_mul_cancel (a:=(1:R)) (show g t*(lam t*α t)≠0 by grind only)
    have Q : (X t/(w t*α t)*(1/(g t*lam t/w t)))*(g t*(lam t*α t))=X t := by grind only
    have W := congrArg (fun z:R=>z*(1/(g t*(lam t*α t)))) Q
    grind only
  rw [E] at M
  apply scaled_bound_limit_zero _ _ (dual_scale_const_limit _ 2 M)
    (fun t=>frame_div_nonnegative _ _ (X0 t) (mul_pos (gp t) (tp t)))
  intro t
  have u := mul_pos (gp t) (mul_pos (lp t) (ap t))
  have v := mul_pos (gp t) (tp t)
  have d1 := div_mul_cancel (a:=X t) (show g t*θ t≠0 by grind only)
  have d2 := div_mul_cancel (a:=X t) (show g t*(lam t*α t)≠0 by grind only)
  have c1 := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (cmp t) (le_of_lt (gp t))
  have c2 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right c1 (X0 t)
  apply positive_scale_le_cancel (mul_pos u v)
  grind only

theorem recycled_calibration_singleton_room (X g μ z : Nat→R) (c P : R)
    (gp : ∀ t,0<g t) (mp : ∀ t,0<μ t) (zp : ∀ t,0<z t) (cp : 0<c)
    (cal : RealConverges (fun t=>g t*μ t/z t) c)
    (prior : RealConverges (fun t=>X t/z t) P) :
    RealConverges (fun t=>X t/(g t*μ t)) (P/c) := by
  have Rl := convergent_inverse_of_positive_limit _ _ cp cal
  have M := limit_mul _ _ _ _ prior Rl
  have E : (fun t=>X t/z t*(1/(g t*μ t/z t)))=(fun t=>X t/(g t*μ t)) := by
    funext t
    have zg := mul_pos (gp t) (mp t)
    have r : 0<g t*μ t/z t := (dual_positive_quantities_nonzero _ _ zg (zp t)).2.2.2
    have z1 := div_mul_cancel (a:=X t) (show z t≠0 by have H:=zp t;grind only)
    have z2 := div_mul_cancel (a:=g t*μ t) (show z t≠0 by have H:=zp t;grind only)
    have z3 := div_mul_cancel (a:=(1:R)) (show g t*μ t/z t≠0 by grind only)
    have z4 := div_mul_cancel (a:=X t) (show g t*μ t≠0 by grind only)
    have z5 := div_mul_cancel (a:=(1:R)) (show g t*μ t≠0 by grind only)
    have Q : (X t/z t*(1/(g t*μ t/z t)))*(g t*μ t)=X t := by grind only
    have W := congrArg (fun u:R=>u*(1/(g t*μ t))) Q
    grind only
  have eq : P*(1/c)=P/c := by grind only
  rwa [E,eq] at M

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
