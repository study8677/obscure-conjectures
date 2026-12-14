import Order279Complete
import Lean
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  let mut mods : NameSet := {}
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless #[`Init, `Lean, `Std].contains m.getRoot do
      if let .axiomInfo _ := info then throwError "custom axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError "{name} depends on disallowed axiom {ax}"
      n := n+1
      mods := mods.insert m
  logInfo m!"Order279 audit: {n} declarations in {mods.toList.length} project modules"
