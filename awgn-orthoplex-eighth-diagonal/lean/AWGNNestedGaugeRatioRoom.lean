import AWGNNestedGaugeCalibration

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel)

set_option maxHeartbeats 1800000 in
theorem nested_room_from_pointwise_comparison
    (s x y : Nat→R) (C : R) (s0 : ∀ t,0≤s t)
    (xp : ∀ t,0<x t) (yp : ∀ t,0<y t) (_C0 : 0≤C)
    (comp : ∀ t,x t≤C*y t)
    (L : RealConverges (fun t=>s t/x t) 0) :
    RealConverges (fun t=>s t/y t) 0 := by
  have T := dual_scale_const_limit _ C L
  apply scaled_bound_limit_zero _ _ T (fun t=>frame_div_nonnegative _ _ (s0 t) (yp t))
  intro t
  have x0 := le_of_lt (xp t)
  have y0 := le_of_lt (yp t)
  have S := div_mul_cancel (a:=s t) (show x t≠0 by have P:=xp t;grind only)
  have X := div_mul_cancel (a:=s t) (show y t≠0 by have P:=yp t;grind only)
  have P := mul_le_mul_of_nonneg_left (comp t) (frame_div_nonnegative _ _ (s0 t) (xp t))
  apply positive_scale_le_cancel (yp t)
  grind only

set_option maxHeartbeats 1800000 in
theorem nested_fine_room_product
    (s g κ x : Nat→R) (gp : ∀ t,0<g t) (kp : ∀ t,0<κ t) (xp : ∀ t,0<x t)
    (L : RealConverges (fun t=>s t/(g t*x t)) 0) (M : RealConverges (fun t=>g t/κ t) 0) :
    RealConverges (fun t=>s t/(κ t*x t)) 0 := by
  have T := limit_mul _ _ _ _ L M
  simp only [AwgnFieldToolkit.zero_mul] at T
  have eq t : (s t/(g t*x t))*(g t/κ t)=s t/(κ t*x t) := by
    have g0 := mul_pos (gp t) (xp t)
    have k0 := mul_pos (kp t) (xp t)
    have K := div_mul_cancel (a:=g t) (show κ t≠0 by have P:=kp t;grind only)
    have Q := div_mul_cancel (a:=s t) (show g t*x t≠0 by grind only)
    have R := div_mul_cancel (a:=s t) (show κ t*x t≠0 by grind only)
    have S := div_mul_cancel (a:=1) (show κ t*x t≠0 by grind only)
    have E := congrArg (fun u:R=>u*(1/(κ t*x t))) (show
      ((s t/(g t*x t))*(g t/κ t))*(κ t*x t)=(s t/(κ t*x t))*(κ t*x t) by grind only)
    grind only
  simpa only [eq] using T

set_option maxHeartbeats 1800000 in
theorem nested_room_product_unscale
    (s κ x : Nat→R) (kp : ∀ t,0<κ t) (xp : ∀ t,0<x t) (L : R)
    (H : RealConverges (fun t=>s t/(κ t*x t)) 0) (K : RealConverges κ L) :
    RealConverges (fun t=>s t/x t) 0 := by
  have T := limit_mul _ _ _ _ H K
  rw [AwgnFieldToolkit.zero_mul] at T
  have eq t : (s t/(κ t*x t))*κ t=s t/x t := by
    have p := mul_pos (kp t) (xp t)
    have Q := div_mul_cancel (a:=s t) (show κ t*x t≠0 by grind only)
    have xn : x t≠0 := by have P:=xp t;grind only
    have R := div_mul_cancel (a:=s t) xn
    have S := div_mul_cancel (a:=1) xn
    have E := congrArg (fun u:R=>u*(1/x t)) (show
      ((s t/(κ t*x t))*κ t)*x t=(s t/x t)*x t by grind only)
    grind only
  simpa only [eq] using T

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
