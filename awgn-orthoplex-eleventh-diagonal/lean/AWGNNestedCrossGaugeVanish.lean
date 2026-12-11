import AWGNVirtualTwoScaleEntry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (le_of_lt mul_nonneg)

set_option maxHeartbeats 1400000 in
/-- Cross-layer entries use the fine compact scale of the already merged
macro. Only the physical scalar limit needs to be bounded. -/
theorem nested_cross_gram_and_source_vanish
    (G X s g h ρ σ mass η : Nat→R) (C lo hi : R)
    (sp : ∀ t,0<s t) (gp : ∀ t,0<g t) (hp : ∀ t,0<h t)
    (ρp : ∀ t,0<ρ t) (σp : ∀ t,0<σ t) (m0 : ∀ t,0≤mass t) (ηp : ∀ t,0<η t)
    (lop : 0<lo) (hi0 : 0≤hi) (C0 : 0≤C)
    (l : ∀ t,lo*η t*g t≤ρ t*s t) (r : ∀ t,σ t*s t≤hi*η t*h t)
    (rm : ∀ t,mass t≤hi*η t*h t)
    (GB : ∀ t,realAbs (G t)*(g t*h t)≤C*(s t*s t))
    (XB : ∀ t,realAbs (X t)*(g t*h t)≤C*s t)
    (room : RealConverges (fun t=>s t/g t) 0) :
    RealConverges (fun t=>realAbs (G t)*σ t/ρ t) 0 ∧
    RealConverges (fun t=>mass t*realAbs (X t)/ρ t) 0 := by
  have TL := virtual_scale_square_vanishes s g (C*hi/lo) room
  have pos (u v w : R) (a : 0≤u) (b : 0≤v) (c : 0<w) : 0≤u*v/w := by
    have t := mul_nonneg (mul_nonneg a b) (le_of_lt (inverse_positive_of_positive _ c))
    grind only
  refine ⟨?_,?_⟩
  · apply scaled_bound_limit_zero _ _ TL
      (fun t=>pos _ _ _ (realAbs_bounds _).1 (le_of_lt (σp t)) (ρp t))
    intro t
    exact virtual_cross_gram_entry _ _ _ _ _ _ _ _ _ _ (realAbs_bounds _).1 (sp t)
      (gp t) (hp t) (ρp t) (ηp t) lop hi0 C0 (GB t) (l t) (r t)
  · apply scaled_bound_limit_zero _ _ TL
      (fun t=>pos _ _ _ (m0 t) (realAbs_bounds _).1 (ρp t))
    intro t
    exact virtual_cross_source_entry _ _ _ _ _ _ _ _ _ _ (realAbs_bounds _).1 (sp t)
      (gp t) (hp t) (ρp t) (ηp t) lop hi0 C0 (XB t) (l t) (rm t)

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
