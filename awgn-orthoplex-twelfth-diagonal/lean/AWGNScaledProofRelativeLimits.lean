import AWGNCoupledPhysicalDeficitLimits
import AWGNEighthMacroPolarProjectionLine
import AWGNEighthTwoBoundedMacrosCommonLine

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

theorem scaled_raw_dot_limit_of_relative_chip
    (raw projected w e a : Nat→R) (K W q : R)
    (w0 : ∀ t,0≤w t) (wL : RealConverges w W) (pL : RealConverges (fun t=>w t*projected t) q)
    (cap : ∀ t,raw t≤K)
    (e0 : ∀ t,0≤e t) (a0 : ∀ t,0≤a t) (eL : RealConverges e 0) (aL : RealConverges a 0)
    (err : ∀ t,realAbs (w t*(raw t-projected t))≤e t*(w t*(K-raw t))+a t) :
    RealConverges (fun t=>w t*raw t) q := by
  let X := fun t=>w t*(raw t-K)
  let Y := fun t=>w t*(projected t-K)
  have hK := limit_mul _ _ _ _ wL (limit_const K)
  have YL : RealConverges Y (q-W*K) := by
    have J := limit_sub _ _ _ _ pL hK
    have F : (fun t=>w t*projected t-w t*K)=Y := by funext t;dsimp [Y];grind only
    rwa [F] at J
  have X0 t : X t≤0 := by
    have H:=AwgnFieldToolkit.mul_le_mul_of_nonneg_left (cap t) (w0 t)
    dsimp [X];grind only
  have E t : realAbs (X t-Y t)≤e t*(0-X t)+a t := by
    have J : X t-Y t=w t*(raw t-projected t) := by dsimp [X,Y];grind only
    have F : (0:R)-X t=w t*(K-raw t) := by dsimp [X];grind only
    rw [J,F];exact err t
  have XL := raw_score_limit_of_projected 0 (q-W*K) eL aL e0 a0 X0 YL E
  have XX := limit_add _ _ _ _ XL hK
  have eq : (fun t=>X t+w t*K)=(fun t=>w t*raw t) := by funext t;dsimp [X];grind only
  rw [eq,show q-W*K+W*K=q by grind only] at XX
  exact XX

theorem compact_zero_scale_dot_polar
    (raw w : Nat→R) (K x : R) (wp : ∀ t,0≤w t) (wL : RealConverges w 0)
    (cap : ∀ t,raw t≤K) (h : RealConverges (fun t=>w t*raw t) x) : x≤0 := by
  by_cases X : x≤0
  · exact X
  · have y : 0<x/2 := (dual_positive_quantities_nonzero _ _ (show 0<x by grind only) (show (0:R)<2 by grind only)).2.2.2
    obtain ⟨J,JL⟩ := h _ y
    have K0 := limit_mul _ _ _ _ wL (limit_const K)
    rw [AwgnFieldToolkit.zero_mul] at K0
    obtain ⟨N,NL⟩ := K0 _ y
    have H := (JL (J+N) (by omega)).2
    have L := (NL (J+N) (by omega)).1
    have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (cap (J+N)) (wp (J+N))
    have Y := AwgnFieldToolkit.div_mul_cancel (a:=x) (b:=2) (by grind only)
    grind only

theorem relative_score_tail_from_common_limit
    (raw projected : Nat→R) (K L : R) (cap : ∀ t,raw t≤K)
    (rL : RealConverges raw L) (pL : RealConverges projected L) :
    RelativeScoreTail raw projected K := by
  have H := limit_sub _ _ _ _ rL pL
  rw [show L-L=0 by grind only] at H
  have A := limit_real_abs_general _ _ H
  have Z : realAbs (0:R)=0 := by unfold realAbs;split <;> grind only
  rw [Z] at A
  exact ⟨cap,fun _=>0,fun t=>realAbs (raw t-projected t),fun _=>AwgnFieldToolkit.le_refl,
    fun _=>(realAbs_bounds _).1,limit_const 0,A,fun t=>by grind only⟩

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
