import AWGNOwnRowsCompactProfiles

namespace AwgnCompletion
local notation "R" => RatCompletion

/-- Compact profiles may be reweighted by the exact inverse physical
profile without changing either limit, provided the old profiles have
the canonical total mass. -/
theorem inverse_profile_preserves_limits {m d : Nat}
    (Z : Nat→Fin m→Fin d→R) (w : Nat→R) (i : Fin m) (ω : R) (v : Fin d→R)
    (w0 : ∀ t,0≤w t) (wl : RealConverges w ω)
    (vl : ∀ j,RealConverges (fun t=>w t*Z t i j) (v j))
    (mass : ω+coordSize v=1) :
    RealConverges (fun t=>compactSiteWeight (Z t) i) ω ∧
    ∀ j,RealConverges (fun t=>compactSiteWeight (Z t) i*Z t i j) (v j) := by
  let u := fun t=>compactSiteWeight (Z t) i
  let N := fun t=>siteProfile (Z t) i
  have H := weighted_site_profile_limit Z w ω v i w0 wl vl
  rw [mass] at H
  have scl t : w t*N t*u t=w t := by
    have T := compact_weight_profile_mass (Z t) i
    change u t*N t=1 at T
    grind only
  constructor
  · have W : RealConverges (fun t=>(w t*N t)*u t) ω := by
      have E : (fun t=>(w t*N t)*u t)=w := funext scl
      rwa [E]
    have L := recovery_limit_when_weight_positive _ _ 1 ω (by grind only) H W
    have E : ω/1=ω := by grind only
    rwa [E] at L
  · intro j
    have W : RealConverges (fun t=>(w t*N t)*(u t*Z t i j)) (v j) := by
      have E : (fun t=>(w t*N t)*(u t*Z t i j))=(fun t=>w t*Z t i j) := by
        funext t
        have X:=scl t
        grind only
      rw [E]; exact vl j
    have L := recovery_limit_when_weight_positive _ _ 1 (v j) (by grind only) H W
    have E : v j/1=v j := by grind only
    rwa [E] at L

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
