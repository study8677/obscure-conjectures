import AWGNBoundedPhysicalFourthDiagonal

namespace AwgnCompletion
local notation "R" => RatCompletion

theorem weighted_projection_cap (K η actual projected : R)
    (hη : η≤1) (hu : actual≤K)
    (herr : projected-actual≤η*(1+K-actual)) :
    projected≤K+η := by
  have X := AwgnFieldToolkit.mul_nonneg (show 0≤1-η by grind) (show 0≤K-actual by grind)
  grind

theorem weighted_projection_bounded_transfer (K η actual projected L : R)
    (hη0 : 0≤η) (hη : η≤1/2) (hL : L≤projected) (hK : L≤K+1)
    (herr : projected-actual≤η*(1+K-actual)) :
    projected-2*η*(1+K-L)≤actual := by
  by_cases D : projected≤actual
  · have T := AwgnFieldToolkit.mul_nonneg hη0 (show 0≤1+K-L by grind)
    grind
  · have H := AwgnFieldToolkit.mul_nonneg (show 0≤1-2*η by grind) (show 0≤projected-actual by grind)
    have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hL hη0
    grind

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
