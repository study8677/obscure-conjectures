import Lean
import LowSpanCodes

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mods := env.allImportedModuleNames
  let mut n : Nat := 0
  for (decl, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? decl then
      if mods[idx.toNat]? == some `LowSpanCodes then
        if let .axiomInfo _ := info then throwError "local axiom: {decl}"
        for a in (← Lean.collectAxioms decl) do
          unless #[`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "forbidden axiom {a} in {decl}"
        n := n+1
  unless n > 0 do throwError "module was not audited"
  logInfo m!"LowSpanCodes: {n} compiled local declarations audited"
