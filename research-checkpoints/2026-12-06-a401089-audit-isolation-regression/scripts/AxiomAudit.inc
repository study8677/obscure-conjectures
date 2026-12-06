open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut scanned : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then
        throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "disallowed transitive axiom {ax} in {name}"
      scanned := scanned + 1
  if scanned == 0 then
    throwError "axiom audit unexpectedly found no local declarations"
  logInfo m!"audited {scanned} local constants"
