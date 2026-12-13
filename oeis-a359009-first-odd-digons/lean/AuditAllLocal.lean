import A359009Closed

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  let mut modules : NameSet := {}
  for (name, info) in env.constants.toList do
    let some ix := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[ix.toNat]!
    unless #[`Lean,`Init,`Std].contains mod.getRoot do
      if let .axiomInfo _ := info then throwError "custom axiom"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"forbidden axiom {ax} from {name}"
      modules := modules.insert mod
      count := count+1
  logInfo m!"audited {count} declarations over {modules.toList.length} source modules"
