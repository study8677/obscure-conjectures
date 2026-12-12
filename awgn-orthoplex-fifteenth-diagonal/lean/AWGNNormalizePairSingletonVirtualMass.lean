import AWGNCommonVirtualOwnerGauge

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (div_mul_cancel mul_pos le_of_lt)

set_option maxHeartbeats 1700000 in
theorem normalize_pair_singleton_virtual_masses
    (s w z r : Nat→R) (c : R)
    (sL : RealConverges (fun t=>s t/w t) 0)
    (wL : RealConverges w 0) (zL : RealConverges z 0)
    (s0 : ∀ t,0≤s t) (wp : ∀ t,0<w t) (zp : ∀ t,0<z t) (rp : ∀ t,0<r t)
    (rL : RealConverges (fun t=>w t*r t/z t) c) :
    let l := fun t=>(1:R)/(1+r t)
    let m := fun t=>r t*l t
    let η := fun t=>l t/w t
    let C := fun t=>w t*r t/z t
    (∀ t,0<l t ∧ 0<m t ∧ l t+m t=1) ∧
    (∀ t,0<η t ∧ 0<C t ∧ l t=η t*w t ∧ m t=η t*z t*C t) ∧
    RealConverges (fun t=>1/η t) 0 ∧ RealConverges (fun t=>s t*η t) 0 := by
  intro l m η C
  have ls t : l t*(1+r t)=1 := div_mul_cancel (by have Q:=rp t;grind only)
  have lp t : 0<l t := inverse_positive_of_positive _ (by have H:=rp t;grind only)
  have mp t : 0<m t := mul_pos (rp t) (lp t)
  have ηp t : 0<η t := (dual_positive_quantities_nonzero _ _ (lp t) (wp t)).2.2.2
  have Cp t : 0<C t := (dual_positive_quantities_nonzero _ _ (mul_pos (wp t) (rp t)) (zp t)).2.2.2
  have ηE t : η t*w t=l t := div_mul_cancel (by have H:=wp t;grind only)
  have cE t : C t*z t=w t*r t := div_mul_cancel (by have H:=zp t;grind only)
  have lm t : l t+m t=1 := by have H:=ls t;dsimp only [m];grind only
  refine ⟨fun t=>⟨lp t,mp t,lm t⟩,fun t=>⟨ηp t,Cp t,(ηE t).symm,?_⟩,?_,?_⟩
  · have H:=ηE t;have J:=cE t;dsimp only [m];grind only
  · have L := limit_add _ _ _ _ wL (limit_mul _ _ _ _ zL rL)
    rw [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] at L
    have E : (fun t=>w t+z t*C t)=(fun t=>1/η t) := by
      funext t
      have H:=ls t;have J:=ηE t;have P:=cE t
      have Q := div_mul_cancel (a:=1) (show η t≠0 by have I:=ηp t;grind only)
      have B := congrArg (fun u:R=>u*(1/η t)) (show (w t+z t*C t)*η t=1 by grind only)
      grind only
    rwa [E] at L
  · apply scaled_bound_limit_zero _ _ sL (fun t=>AwgnFieldToolkit.mul_nonneg (s0 t) (le_of_lt (ηp t)))
    intro t
    have H := lm t
    have B : l t≤1 := by have X:=mp t;grind only
    have P := AwgnFieldToolkit.mul_le_mul_of_nonneg_left B (s0 t)
    have V := div_mul_cancel (a:=s t) (show w t≠0 by have I:=wp t;grind only)
    have Q:=ηE t
    apply positive_scale_le_cancel (wp t)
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
