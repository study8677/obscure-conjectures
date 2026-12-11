import AWGNRescaledOpposingDeficit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
open AwgnFieldToolkit (mul_nonneg)

 /-- Exact normalized raw upper-cap deficit with no prior bound on
the unnormalized negative scores. -/
theorem macro_deficit_product_limit_general {d : Nat}
    (U P S : Nat→Fin d→R) (w u a : Nat→R) (K : R) (v q : Fin d→R)
    (wl : RealConverges w 0) (ul : RealConverges u 0)
    (w0 : ∀ t,0≤w t) (u0 : ∀ t,0≤u t) (al : RealConverges a 0) (a0 : ∀ t,0≤a t)
    (pl : ∀ j,RealConverges (fun t=>w t*P t j) (v j))
    (sl : ∀ j,RealConverges (fun t=>u t*S t j) (q j))
    (cap : ∀ t,dot (U t) (S t)≤K)
    (err : ∀ t,realAbs (dot (U t) (S t)-dot (P t) (S t))≤a t*(K-dot (U t) (S t))) :
    RealConverges (fun t=>w t*u t*(K-dot (U t) (S t))) (-(dot v q)) := by
  have V := limit_dot _ _ _ _ pl sl
  have E : (fun t=>dot (fun j=>w t*P t j) (fun j=>u t*S t j))=
      (fun t=>w t*u t*dot (P t) (S t)) := by
    funext t
    rw [dot_scale_left_real,dot_scale_right_real]
    grind only
  rw [E] at V
  have J := limit_mul _ _ _ _ wl ul
  rw [AwgnFieldToolkit.zero_mul] at J
  have Z := limit_mul _ _ _ _ J (limit_const K)
  rw [AwgnFieldToolkit.zero_mul] at Z
  have H := weighted_deficit_same_limit_under_relative_error (fun t=>dot (U t) (S t)) (fun t=>dot (P t) (S t))
     a (fun t=>w t*u t) K (dot v q) 0 al a0 Z (fun t=>mul_nonneg (w0 t) (u0 t)) V cap err
  simpa only [show (0:R)-dot v q= -(dot v q) by grind only] using H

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
