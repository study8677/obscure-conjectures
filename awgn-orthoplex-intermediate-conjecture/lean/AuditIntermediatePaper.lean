import AWGNConjectureOneExactRange
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  let mut mods : NameSet := {}
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless #[`Init, `Lean, `Std].contains mod.getRoot do
      if let .axiomInfo _ := info then throwError "project assumption: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError m!"unapproved dependency {ax} in {name}"
      n := n + 1
      mods := mods.insert mod
  logInfo m!"Full intermediate paper closure audit: {n} declarations in {mods.toList.length} project modules"
