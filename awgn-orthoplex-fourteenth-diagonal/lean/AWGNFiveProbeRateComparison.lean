import AWGNFiveProbeCover

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (le_of_lt mul_pos)

theorem five_probe_rate_comparison (u x a b c d e : R)
    (up : 0<u) (xp : 0<x) (ap : 0<a) (bp : 0<b) (cp : 0<c) (dp : 0<d) (ep : 0<e)
    (small : 2*x≤u) :
    0<(a+b+c+d+e)*u+(a-e)*x ∧
    (a+b+c+d+e)*u≤2*((a+b+c+d+e)*u+(a-e)*x) ∧
    (a+b+c+d+e)*u+(a-e)*x≤2*((a+b+c+d+e)*u) := by
  have A := AwgnFieldToolkit.mul_le_mul_of_nonneg_left small (le_of_lt ep)
  have B := AwgnFieldToolkit.mul_le_mul_of_nonneg_left small (le_of_lt ap)
  have U := mul_pos (show 0<a+b+c+d+e by grind only) up
  have J := mul_pos bp up
  have L := mul_pos ap up
  have C := mul_pos cp up
  have D := mul_pos dp up
  have Ce := mul_pos ep up
  have Da := mul_pos ap xp
  have De := mul_pos ep xp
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
          throwError "unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
