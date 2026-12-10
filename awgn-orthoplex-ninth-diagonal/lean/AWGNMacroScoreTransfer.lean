import AWGNMultiscaleDeficitLimits

namespace AwgnCompletion
local notation "R" => RatCompletion

/-- A projected score with finite limit determines the raw score, even when
the raw score initially has only an upper bound. -/
theorem raw_score_limit_of_projected {U V a b : Nat→R} (K L : R)
    (ha : RealConverges a 0) (hb : RealConverges b 0)
    (ha0 : ∀ t,0≤a t) (hb0 : ∀ t,0≤b t) (hU : ∀ t,U t≤K)
    (hV : RealConverges V L)
    (err : ∀ t,realAbs (U t-V t)≤a t*(K-U t)+b t) :
    RealConverges U L := by
  obtain ⟨N,hN⟩ := hV 1 (by grind)
  have lower : ∃ N,∀ t,N≤t→L-1≤V t := ⟨N,fun t ht=>by have P := (hN t ht).2; grind⟩
  have h := vanishing_projection_error_from_bounded_projected K (L-1) ha hb ha0 hb0 hU lower err
  have J := limit_add _ _ _ _ h hV
  have E : (fun t=>U t-V t+V t)=U := by funext t;grind only
  rwa [E,AwgnFieldToolkit.zero_add] at J

/-- At a diverging macro scale, a relative projection allowance cannot
produce a positive limiting directional score. No lower bound on raw
unscaled scores and no relative-rate assumption are needed. -/
theorem normalized_projected_score_nonpositive {U V a b w : Nat→R} (K L : R)
    (ha : RealConverges a 0) (hb : RealConverges b 0)
    (hw0 : ∀ t,0≤w t) (hw : RealConverges w 0) (hU : ∀ t,U t≤K)
    (hV : RealConverges (fun t=>w t*V t) L)
    (err : ∀ t,realAbs (U t-V t)≤a t*(K-U t)+b t) : L≤0 := by
  have J := limit_mul w (fun t=>K+b t) 0 (K+0) hw
    (limit_add _ _ _ _ (limit_const K) hb)
  rw [AwgnFieldToolkit.zero_mul] at J
  apply limit_preserves_le _ _ L 0 hV J
  obtain ⟨N,hN⟩ := ha 1 (by grind)
  refine ⟨N,fun t ht=>AwgnFieldToolkit.mul_le_mul_of_nonneg_left ?_ (hw0 t)⟩
  have P : a t≤1 := by have H := (hN t ht).1; grind
  have Q := AwgnFieldToolkit.mul_le_mul_of_nonneg_right P
    (show 0≤K-U t by have H:=hU t;grind only)
  have B := (realAbs_bounds (U t-V t)).2.1
  have E := err t
  grind only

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
