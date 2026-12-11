import AWGNOwnRowsCompactProfiles

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left)

theorem weighted_deficit_same_limit_under_relative_error
    (U V a w : Nat→R) (K L M : R)
    (al : RealConverges a 0) (a0 : ∀ t,0≤a t)
    (wl : RealConverges (fun t=>w t*K) M) (w0 : ∀ t,0≤w t)
    (vu : RealConverges (fun t=>w t*V t) L) (cap : ∀ t,U t≤K)
    (err : ∀ t,realAbs (U t-V t)≤a t*(K-U t)) :
    RealConverges (fun t=>w t*(K-U t)) (M-L) := by
  let X := fun t=>w t*(U t-K)
  let Y := fun t=>w t*(V t-K)
  have Yl : RealConverges Y (L-M) := by
    have H := limit_sub _ _ _ _ vu wl
    have E : (fun t=>w t*V t-w t*K)=Y := by funext t;dsimp [Y];grind only
    rwa [E] at H
  have X0 t : X t≤0 := by
    have B := mul_le_mul_of_nonneg_left (cap t) (w0 t)
    dsimp [X]
    grind only
  have ER t : realAbs (X t-Y t)≤a t*(0-X t)+(fun _ : Nat=>(0:R)) t := by
    have eq : X t-Y t=w t*(U t-V t) := by dsimp [X,Y];grind only
    rw [eq,site_abs_mul_nonnegative _ _ (w0 t)]
    have H := mul_le_mul_of_nonneg_left (err t) (w0 t)
    dsimp [X]
    grind only
  have Lx := raw_score_limit_of_projected 0 (L-M) al (limit_const 0) a0
    (fun _=>AwgnFieldToolkit.le_refl) X0 Yl ER
  have L' := limit_neg _ _ Lx
  have E : (fun t=> -(X t))=(fun t=>w t*(K-U t)) := by funext t;dsimp [X];grind only
  rw [E,show -(L-M)=M-L by grind only] at L'
  exact L'

/-- In the opposing mixed residual the macro/singleton deficit grows
at the product of their true scales, not the rate of the original pair. -/
theorem opposing_macro_deficit_product_limit {d : Nat}
    (U P S : Nat→Fin d→R) (w u a : Nat→R) (K c : R) (q : Fin d→R)
    (wl : RealConverges w 0) (ul : RealConverges u 0)
    (w0 : ∀ t,0≤w t) (u0 : ∀ t,0≤u t) (al : RealConverges a 0) (a0 : ∀ t,0≤a t)
    (pl : ∀ j,RealConverges (fun t=>w t*P t j) (-(c*q j)))
    (sl : ∀ j,RealConverges (fun t=>u t*S t j) (q j))
    (cap : ∀ t,dot (U t) (S t)≤K)
    (err : ∀ t,realAbs (dot (U t) (S t)-dot (P t) (S t))≤a t*(K-dot (U t) (S t))) :
    RealConverges (fun t=>w t*u t*(K-dot (U t) (S t))) (c*dot q q) := by
  have V := limit_dot _ _ _ _ pl sl
  have Q : (fun j=> -(c*q j))=(fun j=>(-c)*q j) := by funext j;grind only
  rw [Q,dot_scale_left_real] at V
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
     a (fun t=>w t*u t) K ((-c)*dot q q) 0 al a0 Z (fun t=>mul_nonneg (w0 t) (u0 t)) V cap err
  have N : 0-(-c)*dot q q=c*dot q q := by grind only
  rwa [N] at H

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
