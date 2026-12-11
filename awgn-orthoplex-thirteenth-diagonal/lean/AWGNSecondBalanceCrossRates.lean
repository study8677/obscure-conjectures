import AWGNStableSecondBalance
import AWGNSecondBalanceCrossRows

namespace AwgnCompletion
local notation "R" => RatCompletion

/-- The opposite cross-deficit and the second mixing ratio cancel each
other's bad rates: the two weighted Gram-cross budgets both vanish. -/
theorem second_balance_cross_relative_rates
    (s w u α r D : Nat→R) (J q : R) (qp : 0<q)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (ap : ∀ t,0<α t) (rp : ∀ t,0<r t)
    (Dl : RealConverges (fun t=>w t*u t*D t) J)
    (rl : RealConverges (fun t=>w t*r t/u t) q)
    (sa : RealConverges (fun t=>s t/(w t*α t)) 0)
    (su : RealConverges (fun t=>s t/u t) 0) :
    RealConverges (fun t=>s t*s t*D t*r t/(α t*α t)) 0 ∧
    RealConverges (fun t=>s t*s t*D t/r t) 0 := by
  let f := fun t=>s t/(w t*α t)
  let b := fun t=>s t/u t
  let x := fun t=>w t*u t*D t
  let y := fun t=>w t*r t/u t
  have yn t : y t≠0 := by
    have E : y t*u t=w t*r t := AwgnFieldToolkit.div_mul_cancel (by have T:=up t;grind only)
    have P := AwgnFieldToolkit.mul_pos (wp t) (rp t)
    intro F
    rw [F,AwgnFieldToolkit.zero_mul] at E
    grind only
  have Q := stable_ratio_from_scaled_limits x y (fun _=>1) J q qp
    (by simpa only [Lean.Grind.Semiring.one_mul] using Dl)
    (by simpa only [Lean.Grind.Semiring.one_mul] using rl)
    ⟨0,fun t _=>yn t⟩
  have F := limit_mul _ _ _ _ sa sa
  rw [AwgnFieldToolkit.zero_mul] at F
  have H := limit_mul _ _ _ _ F (limit_mul _ _ _ _ Dl rl)
  rw [AwgnFieldToolkit.zero_mul] at H
  have B := limit_mul _ _ _ _ su su
  rw [AwgnFieldToolkit.zero_mul] at B
  have G := limit_mul _ _ _ _ B Q
  rw [AwgnFieldToolkit.zero_mul] at G
  refine ⟨?_,?_⟩
  · have E : (fun t=>f t*f t*(x t*y t))=(fun t=>s t*s t*D t*r t/(α t*α t)) := by
      funext t
      have non : α t*α t≠0 := by have P:=AwgnFieldToolkit.mul_pos (ap t) (ap t);grind only
      have F : f t*(w t*α t)=s t :=
        AwgnFieldToolkit.div_mul_cancel (by have P:=AwgnFieldToolkit.mul_pos (wp t) (ap t);grind only)
      have Y : y t*u t=w t*r t := AwgnFieldToolkit.div_mul_cancel (by have T:=up t;grind only)
      have C : (f t*f t*(x t*y t))*(α t*α t)=s t*s t*D t*r t := by
        calc
          _=(f t*(w t*α t))*(f t*(w t*α t))*D t*r t := by
            unfold x
            have J : w t*u t*D t*y t=w t*D t*(y t*u t) := by grind only
            rw [J,Y]
            grind only
          _=_ := by rw [F]
      have D' : (s t*s t*D t*r t/(α t*α t))*(α t*α t)=s t*s t*D t*r t :=
        AwgnFieldToolkit.div_mul_cancel non
      have M := congrArg (fun z:R=>z*((1:R)/(α t*α t))) (C.trans D'.symm)
      have S : ((1:R)/(α t*α t))*(α t*α t)=1 := AwgnFieldToolkit.div_mul_cancel non
      grind only
    rw [←E]
    exact H
  · have E : (fun t=>b t*b t*(x t/y t))=(fun t=>s t*s t*D t/r t) := by
      funext t
      have B : b t*u t=s t := AwgnFieldToolkit.div_mul_cancel (by have T:=up t;grind only)
      have Y : y t*u t=w t*r t := AwgnFieldToolkit.div_mul_cancel (by have T:=up t;grind only)
      have X : (x t/y t)*y t=x t := AwgnFieldToolkit.div_mul_cancel (yn t)
      have C : (x t/y t)*(w t*r t)=w t*(u t*u t*D t) := by
        rw [←Y]
        calc
          _=((x t/y t)*y t)*u t := by grind only
          _=_ := by rw [X];unfold x;grind only
      have wN : w t≠0 := by have T:=wp t;grind only
      have T := congrArg (fun z:R=>z*((1:R)/w t)) C
      have W : ((1:R)/w t)*w t=1 := AwgnFieldToolkit.div_mul_cancel wN
      have D' : (x t/y t)*r t=u t*u t*D t := by grind only
      have Z : (b t*b t*(x t/y t))*r t=s t*s t*D t := by
        calc
          _=b t*b t*((x t/y t)*r t) := by grind only
          _=_ := by rw [D'];grind only
      have rN : r t≠0 := by have T:=rp t;grind only
      have J' : (s t*s t*D t/r t)*r t=s t*s t*D t := AwgnFieldToolkit.div_mul_cancel rN
      have W' := congrArg (fun z:R=>z*((1:R)/r t)) (Z.trans J'.symm)
      have R' : ((1:R)/r t)*r t=1 := AwgnFieldToolkit.div_mul_cancel rN
      grind only
    rw [←E]
    exact G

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
