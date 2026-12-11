import AWGNActualTwoOppositePairsAssembly
import AWGNPhysicalDualReceiverUnordered

namespace AwgnCompletion

theorem proved_physical_dual_receiver_engine : PhysicalDualReceiverEngine :=
  @physical_dual_balanced_receiver_limit_unordered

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
