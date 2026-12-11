import AWGNNestedHistoricalRoom
import AWGNNestedRawScoreEndpoint

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

private theorem nZ (x : R) (p : 0<x) : x≠0 := by grind only

set_option maxHeartbeats 2000000 in
theorem nested_free_left_blend_scale (s κ u r v : Nat→R) (c U : R)
    (kp : ∀ t,0<κ t) (up : ∀ t,0<u t) (vp : ∀ t,0<v t)
    (room : RealConverges (fun t=>s t/v t) 0)
    (fine : RealConverges (fun t=>s t/(κ t*v t)) 0)
    (uL : RealConverges u U)
    (rL : RealConverges (fun t=>κ t*r t/u t) c) :
    RealConverges (fun t=>s t*(1+r t)/v t) 0 := by
  have P := limit_mul _ _ _ _ (limit_mul _ _ _ _ fine rL) uL
  simp only [AwgnFieldToolkit.zero_mul] at P
  have T := limit_add _ _ _ _ room P
  simp only [AwgnFieldToolkit.add_zero] at T
  have E t : s t/v t+(s t/(κ t*v t)*(κ t*r t/u t))*u t=s t*(1+r t)/v t := by
    have A := div_mul_cancel (a:=s t) (nZ _ (vp t))
    have B := div_mul_cancel (a:=s t) (nZ _ (mul_pos (kp t) (vp t)))
    have C := div_mul_cancel (a:=κ t*r t) (nZ _ (up t))
    have D := div_mul_cancel (a:=s t*(1+r t)) (nZ _ (vp t))
    have H := div_mul_cancel (a:=1) (nZ _ (vp t))
    have G := congrArg (fun x:R=>x*(1/v t)) (show
      (s t/v t+(s t/(κ t*v t)*(κ t*r t/u t))*u t)*v t=(s t*(1+r t)/v t)*v t from
      calc
        _ = s t/v t*v t+(s t/(κ t*v t)*(κ t*v t))*((κ t*r t/u t)*u t/κ t) := by
          have F:= div_mul_cancel (a:=(κ t*r t/u t)*u t) (nZ _ (kp t))
          grind only
        _ = s t+s t*(κ t*r t/κ t) := by rw [A,B,C]
        _ = _ := by
          have Q:=div_mul_cancel (a:=κ t*r t) (nZ _ (kp t))
          have I:=div_mul_cancel (a:=1) (nZ _ (kp t))
          grind only)
    grind only
  simpa only [E] using T

set_option maxHeartbeats 1500000 in
theorem nested_free_right_blend_scale (s κ u r : Nat→R) (c K : R)
    (kp : ∀ t,0<κ t) (up : ∀ t,0<u t) (rp : ∀ t,0<r t) (cp : 0<c)
    (sL : RealConverges s 0) (room : RealConverges (fun t=>s t/u t) 0)
    (κL : RealConverges κ K) (rL : RealConverges (fun t=>κ t*r t/u t) c) :
    RealConverges (fun t=>s t*(1+r t)/r t) 0 := by
  have P := limit_mul _ _ _ _ (limit_mul _ _ _ _ room κL)
    (convergent_inverse_of_positive_limit _ _ cp rL)
  simp only [AwgnFieldToolkit.zero_mul] at P
  have T := limit_add _ _ _ _ sL P
  simp only [AwgnFieldToolkit.add_zero] at T
  have E t : s t+(s t/u t*κ t)*(1/(κ t*r t/u t))=s t*(1+r t)/r t := by
    have A := div_mul_cancel (a:=s t) (nZ _ (up t))
    have B := div_mul_cancel (a:=κ t*r t) (nZ _ (up t))
    have C := div_mul_cancel (a:=1) (nZ _ ((dual_positive_quantities_nonzero _ _
      (mul_pos (kp t) (rp t)) (up t)).2.2.2))
    have D := div_mul_cancel (a:=s t*(1+r t)) (nZ _ (rp t))
    have I := div_mul_cancel (a:=1) (nZ _ (rp t))
    have J := div_mul_cancel (a:=1) (nZ _ (up t))
    have K := congrArg (fun x:R=>x*(1/u t)) B
    have H := congrArg (fun x:R=>x*(1/r t)) (show
      (s t+(s t/u t*κ t)*(1/(κ t*r t/u t)))*r t=(s t*(1+r t)/r t)*r t by
      grind only)
    grind only
  simpa only [E] using T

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
