import AWGNOneSidedMacroLine
import AWGNBalancedScaleBudget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_right)

/-- A vanishing multiple of a now-controlled common deficit is a
vanishing additive error for every other raw score. -/
theorem relative_tail_with_controlled_companion {K L : R} {V : Nat→R}
    (vL : RealConverges V L) (vc : ∀ t,V t≤K)
    (U P a b c : Nat→R) (uc : ∀ t,U t≤K)
    (a0 : ∀ t,0≤a t) (b0 : ∀ t,0≤b t) (c0 : ∀ t,0≤c t)
    (aL : RealConverges a 0) (bL : RealConverges b 0) (cL : RealConverges c 0)
    (e : ∀ t,realAbs (U t-P t)≤a t*(K-U t)+b t+c t*(K-V t)) :
    RelativeScoreTail U P K := by
  have dL : RealConverges (fun t=>K-V t) (K-L) := limit_sub _ _ _ _ (limit_const K) vL
  have h := limit_mul _ _ _ _ cL dL
  rw [AwgnFieldToolkit.zero_mul] at h
  have add := limit_add _ _ _ _ bL h
  rw [AwgnFieldToolkit.zero_add] at add
  refine ⟨uc,a,fun t=>b t+c t*(K-V t),a0,fun t=>?_,aL,add,fun t=>?_⟩
  · have X := mul_nonneg (c0 t) (show 0≤K-V t by have H:=vc t;grind only)
    have Y := b0 t
    grind only
  · have H:=e t
    grind only

theorem bounded_companion_scaled_entry {K L : R} (V U u a h : Nat→R)
    (vL : RealConverges V L) (uc : ∀ t,U t≤K)
    (u0 : ∀ t,0≤u t) (uL : RealConverges u 0)
    (_a0 : ∀ t,0≤a t) (h0 : ∀ t,0≤h t) (hL : RealConverges h 0)
    (marginal : ∀ t,a t*(K-U t)≤K-V t) (density : ∀ t,u t≤h t*a t) :
    RealConverges (fun t=>u t*U t) 0 := by
  have dL : RealConverges (fun t=>K-V t) (K-L) := limit_sub _ _ _ _ (limit_const K) vL
  have hh := limit_mul _ _ _ _ hL dL
  rw [AwgnFieldToolkit.zero_mul] at hh
  have non t : 0≤K-U t := by have H:=uc t;grind only
  have h := nonnegative_squeeze_zero (fun t=>u t*(K-U t)) (fun t=>h t*(K-V t)) hh
    (fun t=>mul_nonneg (u0 t) (non t)) (fun t=>by
      have A := mul_le_mul_of_nonneg_right (density t) (non t)
      have B := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (marginal t) (h0 t)
      grind only)
  have k := limit_mul _ _ _ _ uL (limit_const K)
  rw [AwgnFieldToolkit.zero_mul] at k
  have H := limit_sub _ _ _ _ k h
  have E : (fun t=>u t*K-u t*(K-U t))=(fun t=>u t*U t) := funext (fun t=>by grind only)
  rwa [E,show (0:R)-0=0 by grind only] at H

/-- A moving reference with a positive limiting scalar product
detects a zero amplitude without any assumed boundedness of that
amplitude. -/
theorem moving_ray_zero_amplitude {d : Nat}
    (P Y : Nat→Fin d→R) (a : Nat→R) (e y : Fin d→R) (E : Nat→Fin d→R)
    (ray : ∀ t j,P t j=a t*E t j)
    (eL : ∀ j,RealConverges (fun t=>E t j) (e j))
    (yL : ∀ j,RealConverges (fun t=>Y t j) (y j))
    (pos : 0<dot e y) (score : RealConverges (fun t=>dot (P t) (Y t)) 0) :
    RealConverges a 0 ∧ ∀ j,RealConverges (fun t=>P t j) 0 := by
  have q := limit_dot _ _ _ _ eL yL
  have v : RealConverges (fun t=>dot (E t) (Y t)*a t) 0 := by
    have eq t : dot (P t) (Y t)=dot (E t) (Y t)*a t := by
      rw [show P t=(fun j=>a t*E t j) from funext (ray t),dot_scale_left_real]
      grind only
    have eq' := funext eq
    rwa [eq'] at score
  have h := recovery_limit_when_weight_positive _ _ _ _ pos q v
  rw [show (0:R)/dot e y=0 by grind only] at h
  refine ⟨h,fun j=>?_⟩
  have l := limit_mul _ _ _ _ h (eL j)
  simpa only [AwgnFieldToolkit.zero_mul,←ray] using l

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
