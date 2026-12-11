import AWGNOpposingMacroWeightedCrossRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (div_mul_cancel)

/-- Exact corrected mixing ratio, rather than scalar projection ratio,
still leaves both crossed owner charges vanishing. -/
theorem corrected_dual_ratio_cross_room
    (s w u r α β D : Nat→R) (c g : R) (cp : 0<c)
    (wn : ∀ t,w t≠0) (un : ∀ t,u t≠0) (rn : ∀ t,r t≠0)
    (αn : ∀ t,α t≠0) (βn : ∀ t,β t≠0)
    (rL : RealConverges (fun t=>w t*r t/u t) c)
    (dL : RealConverges (fun t=>w t*u t*D t) g)
    (αL : RealConverges (fun t=>s t/(w t*α t)) 0)
    (βL : RealConverges (fun t=>s t/(u t*β t)) 0) :
    RealConverges (fun t=>r t*(s t*s t*D t/(α t*α t))) 0 ∧
    RealConverges (fun t=>(s t*s t*D t/(β t*β t))/r t) 0 := by
  have nz (a b : R) (an : a≠0) (bn : b≠0) : a*b≠0 := by
    have E := div_mul_cancel (a:=1) an
    intro H
    have F := congrArg (fun x:R=>(1/a)*x) H
    grind only
  have core (s w α D : R) (wn : w≠0) (αn : α≠0) :
      (s/(w*α))*(s/(w*α))*w*w*D=s*s*D/(α*α) := by
    have J := div_mul_cancel (a:=s) (nz _ _ wn αn)
    have K := congrArg (fun z:R=>z*((s/(w*α))*(w*α))) J
    rw [J] at K
    have R0 := div_mul_cancel (a:=s*s*D) (nz _ _ αn αn)
    have R1 := div_mul_cancel (a:=1) (nz _ _ αn αn)
    have T := congrArg (fun z:R=>z*D) K
    have Eq : ((s/(w*α))*(s/(w*α))*w*w*D)*(α*α)=(s*s*D/(α*α))*(α*α) := by grind only
    have H := congrArg (fun z:R=>z*(1/(α*α))) Eq
    grind only
  have a2 := limit_mul _ _ _ _ αL αL
  have b2 := limit_mul _ _ _ _ βL βL
  rw [AwgnFieldToolkit.zero_mul] at a2 b2
  have aD := limit_mul _ _ _ _ a2 dL
  have bD := limit_mul _ _ _ _ b2 dL
  rw [AwgnFieldToolkit.zero_mul] at aD bD
  constructor
  · have H := limit_mul _ _ _ _ aD rL
    rw [AwgnFieldToolkit.zero_mul] at H
    have E : (fun t=>(s t/(w t*α t))*(s t/(w t*α t))*(w t*u t*D t)*(w t*r t/u t))=
        (fun t=>r t*(s t*s t*D t/(α t*α t))) := by
      funext t
      have T := div_mul_cancel (a:=w t*r t) (un t)
      rw [←core (s t) (w t) (α t) (D t) (wn t) (αn t)]
      grind only
    rwa [E] at H
  · let X := fun t=>(s t*s t*D t/(β t*β t))/r t
    have E : (fun t=>(w t*r t/u t)*X t)=(fun t=>(s t/(u t*β t))*(s t/(u t*β t))*(w t*u t*D t)) := by
      funext t
      have T := div_mul_cancel (a:=w t*r t) (un t)
      have J := div_mul_cancel (a:=s t*s t*D t/(β t*β t)) (rn t)
      have H := core (s t) (u t) (β t) (D t) (un t) (βn t)
      have E : ((w t*r t/u t)*X t)*u t=((s t/(u t*β t))*(s t/(u t*β t))*(w t*u t*D t))*u t := by
        dsimp [X] at *
        grind only
      have U := div_mul_cancel (a:=1) (un t)
      have P := congrArg (fun z:R=>z*(1/u t)) E
      grind only
    rw [←E] at bD
    have H := recovery_limit_when_weight_positive _ _ _ _ cp rL bD
    simpa only [show (0:R)/c=0 by grind only] using H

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
