import AWGNTwoOwnerExternalCross
import AWGNGeneralMacroDeficitLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
open AwgnFieldToolkit (mul_nonneg div_mul_cancel)

/-- The raw crossed deficit keeps its exact normalized limit even when the
two macro scales differ and the unscaled deficit diverges. -/
theorem crossed_owner_deficit_limit {d : Nat}
    (U V P Q : Nat→Fin d→R) (w u a : Nat→R) (K : R) (p q : Fin d→R)
    (wl : RealConverges w 0) (ul : RealConverges u 0)
    (w0 : ∀ t,0≤w t) (u0 : ∀ t,0≤u t) (al : RealConverges a 0) (a0 : ∀ t,0≤a t)
    (pl : ∀ j,RealConverges (fun t=>w t*P t j) (p j))
    (ql : ∀ j,RealConverges (fun t=>u t*Q t j) (q j))
    (cap : ∀ t,dot (U t) (V t)≤K)
    (err : ∀ t,realAbs (dot (U t) (V t)-dot (P t) (Q t))≤a t*(K-dot (U t) (V t))) :
    RealConverges (fun t=>w t*u t*(K-dot (U t) (V t))) (-(dot p q)) := by
  have V' := limit_dot _ _ _ _ pl ql
  have E : (fun t=>dot (fun j=>w t*P t j) (fun j=>u t*Q t j))=
      (fun t=>w t*u t*dot (P t) (Q t)) := by
    funext t
    rw [dot_scale_left_real,dot_scale_right_real]
    grind only
  rw [E] at V'
  have wuL := limit_mul _ _ _ _ wl ul
  rw [AwgnFieldToolkit.zero_mul] at wuL
  have KL := limit_mul _ _ _ _ wuL (limit_const K)
  rw [AwgnFieldToolkit.zero_mul] at KL
  have H := weighted_deficit_same_limit_under_relative_error (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Q t))
    a (fun t=>w t*u t) K (dot p q) 0 al a0 KL (fun t=>mul_nonneg (w0 t) (u0 t)) V' cap err
  simpa only [show (0:R)-dot p q= -(dot p q) by grind only] using H

/-- The cross-induced owner cost in the convex mixture, relative to
the same group's share of the finite receiver's score deficit. The
opposite group may grow at an arbitrarily different rate. -/
theorem opposing_macro_cross_axis_rate
    (s w u α p q D : Nat→R) (a b c : R)
    (wn : ∀ t,w t≠0) (αn : ∀ t,α t≠0) (qn : ∀ t,q t≠0)
    (wp : RealConverges (fun t=>w t*p t) a)
    (uq : RealConverges (fun t=>u t*q t) b) (bp : 0<b)
    (dL : RealConverges (fun t=>w t*u t*D t) c)
    (room : RealConverges (fun t=>s t/(w t*α t)) 0) :
    RealConverges (fun t=>(p t/q t)*(s t*s t*D t/(α t*α t))) 0 := by
  let X := fun t=>(p t/q t)*(s t*s t*D t/(α t*α t))
  have R1 := limit_mul _ _ _ _ room room
  rw [AwgnFieldToolkit.zero_mul] at R1
  have R2 := limit_mul _ _ _ _ R1 dL
  rw [AwgnFieldToolkit.zero_mul] at R2
  have R3 := limit_mul _ _ _ _ R2 wp
  rw [AwgnFieldToolkit.zero_mul] at R3
  have id (s w u α p q D : R) (wn : w≠0) (αn : α≠0) (qn : q≠0) :
      (u*q)*((p/q)*(s*s*D/(α*α)))=(s/(w*α))*(s/(w*α))*(w*u*D)*(w*p) := by
    have nz (r s : R) (rn : r≠0) (sn : s≠0) : r*s≠0 := by
      have E := div_mul_cancel (a:=1) rn
      intro H
      have F := congrArg (fun x:R=>(1/r)*x) H
      grind only
    have L := div_mul_cancel (a:=p) qn
    have M := div_mul_cancel (a:=s*s*D) (nz α α αn αn)
    have N := div_mul_cancel (a:=s) (nz w α wn αn)
    have N2 := congrArg (fun v:R=>v*((s/(w*α))*(w*α))) N
    rw [N] at N2
    have U := congrArg (fun v:R=>v*(u*D*p)) N2
    grind only
  have Eq : (fun t=>(u t*q t)*X t)=(fun t=>(s t/(w t*α t))*(s t/(w t*α t))*(w t*u t*D t)*(w t*p t)) :=
    funext (fun t=>id _ _ _ _ _ _ _ (wn t) (αn t) (qn t))
  rw [←Eq] at R3
  have recov := recovery_limit_when_weight_positive _ _ _ _ bp uq R3
  simpa only [show (0:R)/b=0 by grind only] using recov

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
