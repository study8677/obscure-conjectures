import AWGNOwnRowExternalAxis
import AWGNMacroScoreTransfer
import AWGNFrameNormalizedProfileLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

theorem external_axis_compact_limit_zero
    (U V E a b w u : Nat→R) (K W S L Z : R)
    (al : RealConverges a 0) (wl : RealConverges w W) (ul : RealConverges u S)
    (bl : RealConverges (fun t=>b t/u t) 0)
    (w0 : ∀ t,0≤w t) (b0 : ∀ t,0≤b t) (up : ∀ t,0<u t) (cap : ∀ t,U t≤K)
    (vl : RealConverges (fun t=>w t*u t*V t) L)
    (el : RealConverges (fun t=>w t*E t) Z)
    (err : ∀ t,realAbs (U t-V t)≤a t*(K-U t))
    (axe : ∀ t,realAbs (E t)≤b t*(K-U t)) : Z=0 := by
  let Q := fun t=>w t*u t*(K-V t)
  have Ql : RealConverges Q (W*S*K-L) := by
    have H := limit_mul _ _ _ _ wl ul
    have G := limit_sub _ _ _ _ (limit_mul _ _ _ _ H (limit_const K)) vl
    have I : (fun t=>w t*u t*K-w t*u t*V t)=Q := by funext t;dsimp [Q];grind only
    rwa [I] at G
  let B := fun t=>2*(b t/u t)*Q t
  have Bl : RealConverges B 0 := by
    have H := limit_mul _ _ _ _ (limit_const (2:R)) bl
    rw [AwgnFieldToolkit.mul_zero] at H
    have G := limit_mul _ _ _ _ H Ql
    rwa [AwgnFieldToolkit.zero_mul] at G
  obtain ⟨N,H⟩ := al (1/2) (by grind only)
  apply frame_zero_limit_of_absolute_envelope _ _ _ el Bl
  refine ⟨N,fun t ht=>?_⟩
  have E0 : u t≠0 := by have J:=up t;grind only
  have A : a t≤1/2 := by have J:=(H t ht).1;grind only
  have D : 0≤K-U t := by have J:=cap t;grind only
  have B1 := mul_le_mul_of_nonneg_right A D
  have F := err t
  have F' := (realAbs_bounds (U t-V t)).2.1
  have D' : K-U t≤2*(K-V t) := by grind only
  rw [site_abs_mul_nonnegative _ _ (w0 t)]
  have X := mul_le_mul_of_nonneg_left (axe t) (w0 t)
  have Y := mul_le_mul_of_nonneg_left D' (mul_nonneg (w0 t) (b0 t))
  have Eq : (b t/u t)*u t=b t := AwgnFieldToolkit.div_mul_cancel E0
  calc
    w t*realAbs (E t)≤w t*(b t*(K-U t)) := X
    _=w t*b t*(K-U t) := by grind only
    _≤w t*b t*(2*(K-V t)) := Y
    _=((b t/u t)*u t)*(w t*(2*(K-V t))) := by rw [Eq];grind only
    _=B t := by dsimp [B,Q];grind only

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
