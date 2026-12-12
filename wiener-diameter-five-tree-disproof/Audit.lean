import Lean
import Statement
import TreeAttainment

private def projectModules : Array Lean.Name := #[`GraphDistance,`Counterexample,`TreeCenter,`TreeLayout,`FiniteSums,`TreeCounts,`TreeUpper,`Statement,`TreeAttainment]
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut counts : Std.HashMap Lean.Name Nat := {}
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.header.moduleNames[idx.toNat]!
      if projectModules.contains modName then
        if let .axiomInfo _ := info then
          throwError "local axiom: {name}"
        for ax in ← Lean.collectAxioms name do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "disallowed transitive axiom {ax} in {name}"
        counts := counts.insert modName (counts.getD modName 0 + 1)
  for name in projectModules do
    let count := counts.getD name 0
    if count == 0 then
      throwError "axiom audit unexpectedly found no declarations in {name}"
    logInfo m!"{name}: audited {count} constants"
