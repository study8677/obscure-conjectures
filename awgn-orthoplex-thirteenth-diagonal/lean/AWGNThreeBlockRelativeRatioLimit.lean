import AWGNThreeBlockEntryRateAssembly
import AWGNCompactMixedScaleProfiles

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum coordinates)

theorem ratio_limit_of_two_relative_limits
    (w u v lam mu nu : Nat→R)
    (_wp : ∀ t,0<w t) (up : ∀ t,0<u t) (vp : ∀ t,0<v t)
    (lp : ∀ t,0<lam t) (mp : ∀ t,0<mu t)
    (c d : R) (cp : 0<c)
    (ab : RealConverges (fun t=>w t*(mu t/lam t)/u t) c)
    (ac : RealConverges (fun t=>w t*(nu t/lam t)/v t) d) :
    RealConverges (fun t=>u t*(nu t/mu t)/v t) (d/c) := by
  apply recovery_limit_when_weight_positive _ _ c d cp ab
  have eq t : (w t*(mu t/lam t)/u t)*(u t*(nu t/mu t)/v t)=w t*(nu t/lam t)/v t := by
    let p := mu t/lam t
    let q := nu t/mu t
    let r := nu t/lam t
    have ln : lam t≠0 := by have H:=lp t;grind only
    have A : p*lam t=mu t := AwgnFieldToolkit.div_mul_cancel ln
    have B : q*mu t=nu t := AwgnFieldToolkit.div_mul_cancel (show mu t≠0 by have H:=mp t;grind only)
    have C : r*lam t=nu t := AwgnFieldToolkit.div_mul_cancel ln
    have P : p*q=r := by
      have Z : (p*q-r)*lam t=0 := by grind only
      have F := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) ln
      have K := congrArg (fun z:R=>z*(1/lam t)) Z
      grind only
    let M := w t*p/u t
    let N := u t*q/v t
    let T := w t*r/v t
    have M1 : M*u t=w t*p := AwgnFieldToolkit.div_mul_cancel (show u t≠0 by have H:=up t;grind only)
    have vn : v t≠0 := by have H:=vp t;grind only
    have N1 : N*v t=u t*q := AwgnFieldToolkit.div_mul_cancel vn
    have T1 : T*v t=w t*r := AwgnFieldToolkit.div_mul_cancel vn
    have X : (M*N-T)*v t=0 := by grind only
    have U := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) vn
    have K := congrArg (fun z:R=>z*(1/v t)) X
    change M*N=T
    grind only
  simpa only [eq] using ac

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
