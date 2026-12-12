import AWGNEighthExteriorAntipodalDualFullRate
import AWGNPhysicalPairFullDensityRoom

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
open AwgnFieldToolkit (le_of_lt div_mul_cancel)

set_option maxHeartbeats 1200000 in
theorem divergent_dual_effective_rate_room {d : Nat}
    (P : Nat→Fin d→R) (x : Fin d→R)
    (w u lam mu k : Nat→R) (c : R)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (lp : ∀ t,0<lam t) (mp : ∀ t,0<mu t)
    (kp : ∀ t,0<k t) (cp : 0<c) (xp : 0<dot x x)
    (rL : RealConverges (fun t=>w t*(mu t/lam t)/u t) c)
    (old : ∀ j,RealConverges (fun t=>(w t/lam t)*P t j) 0)
    (new : ∀ j,RealConverges (fun t=>k t*P t j) (x j)) :
    RealConverges (fun t=>w t/(k t*lam t)) 0 ∧
    RealConverges (fun t=>u t/(k t*mu t)) 0 := by
  have nz : ∃ j,x j≠0 := by
    apply Classical.byContradiction
    intro N
    have E : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>N ⟨j,h⟩))
    rw [E,AwgnFieldProjection.dot_zero_right] at xp
    grind only
  obtain ⟨j,nz⟩ := nz
  have wr := vanishing_to_nonzero_scale_ratio (fun t=>P t j) (fun t=>w t/lam t) k _ nz kp (old j) (new j)
  have eqW : (fun t=>(w t/lam t)/k t)=(fun t=>w t/(k t*lam t)) := by
    funext t
    have a := div_mul_cancel (a:=w t) (show lam t≠0 by have J:=lp t;grind only)
    have b := div_mul_cancel (a:=w t/lam t) (show k t≠0 by have J:=kp t;grind only)
    have c := div_mul_cancel (a:=w t) (show k t*lam t≠0 by have J:=kp t;have K:=lp t;grind only)
    have D := div_mul_cancel (a:=1) (show k t*lam t≠0 by have J:=kp t;have K:=lp t;grind only)
    have X : (((w t/lam t)/k t)*(k t*lam t))=(w t/(k t*lam t))*(k t*lam t) := by grind only
    have Y := congrArg (fun r:R=>r*(1/(k t*lam t))) X
    grind only
  refine ⟨by rwa [eqW] at wr,?_⟩
  have Rinv := convergent_inverse_of_positive_limit _ _ cp rL
  have C := limit_mul _ _ _ _ wr Rinv
  have V : (fun t=>((w t/lam t)/k t)*(1/(w t*(mu t/lam t)/u t)))=
      (fun t=>u t/(k t*mu t)) := by
    funext t
    have ln : lam t≠0 := by have H:=lp t;grind only
    have mn : mu t≠0 := by have H:=mp t;grind only
    have kn : k t≠0 := by have H:=kp t;grind only
    have un : u t≠0 := by have H:=up t;grind only
    have pA := div_mul_cancel (a:=w t) ln
    have pB := div_mul_cancel (a:=mu t) ln
    have pC := div_mul_cancel (a:=w t*(mu t/lam t)) un
    have pD := div_mul_cancel (a:=w t/lam t) kn
    have S : 0<w t*(mu t/lam t)/u t := (dual_positive_quantities_nonzero _ _
      (AwgnFieldToolkit.mul_pos (wp t) (dual_positive_quantities_nonzero _ _ (mp t) (lp t)).2.2.2) (up t)).2.2.2
    have K := div_mul_cancel (a:=1) (show w t*(mu t/lam t)/u t≠0 by grind only)
    have T := div_mul_cancel (a:=u t) (show k t*mu t≠0 by grind only)
    have I := div_mul_cancel (a:=1) (show k t*mu t≠0 by grind only)
    have key : (w t*(mu t/lam t))=(w t/lam t)*mu t := by grind only
    have M : (((w t/lam t)/k t)*(1/(w t*(mu t/lam t)/u t)))*(k t*mu t)=u t := by
      calc
        _ = (1/(w t*(mu t/lam t)/u t))*((((w t/lam t)/k t)*k t)*mu t) := by grind only
        _ = (1/(w t*(mu t/lam t)/u t))*(w t*(mu t/lam t)) := by rw [pD,←key]
        _ = _ := by grind only
    have Q := congrArg (fun r:R=>r*(1/(k t*mu t))) (M.trans T.symm)
    grind only
  rwa [V,AwgnFieldToolkit.zero_mul] at C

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
