import AWGNOwnRowExternalAxisLimit

namespace AwgnCompletion
local notation "R" => RatCompletion

/-- With the physical inverse-temperature rate, the exterior-axis coefficient
is little-o of the receiver's own compact weight, even for a heavy receiver. -/
theorem own_row_rate_ratio_vanishes
    (s n w a : Nat→R) (S G : R)
    (wn : ∀ t,w t*n t=1) (wp : ∀ t,0<w t)
    (sn : RealConverges (fun t=>s t*n t) 0)
    (al : RealConverges a 0) :
    RealConverges (fun t=>(s t*(S+G*a t))/w t) 0 := by
  have l := limit_mul _ _ _ _ (limit_const G) al
  rw [AwgnFieldToolkit.mul_zero] at l
  have h := limit_add _ _ _ _ (limit_const S) l
  rw [AwgnFieldToolkit.add_zero] at h
  have H := limit_mul _ _ _ _ sn h
  rw [AwgnFieldToolkit.zero_mul] at H
  have eq : (fun t=>s t*n t*(S+G*a t))=(fun t=>(s t*(S+G*a t))/w t) := by
    funext t
    have e : (1:R)/w t*w t=1 := AwgnFieldToolkit.div_mul_cancel (by have M:=wp t;grind only)
    have P := wn t
    have E : n t=(1:R)/w t := by
      have F := congrArg (fun y:R=>((1:R)/w t)*y) P
      grind only
    rw [E]
    grind only
  rwa [eq] at H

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
