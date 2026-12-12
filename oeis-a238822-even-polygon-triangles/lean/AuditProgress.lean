import EvenPolygonCount
import TriangleGeometry
import TriangleCodes
import RadiusHalfCounts
import AmbientRootSufficiency
import OppositeRadii
import FoldRadii
import ExceptionalOrbit
import ConjugateResidues
import OrderedChordPairs
import UnlabelledChords
import SixRootScope
import QuadRelations
import SelfRootTheorem

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  let mut modules : NameSet := {}
  for (name, info) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[index.toNat]!
    unless #[`Lean,`Init,`Std].contains mod.getRoot do
      if let .axiomInfo _ := info then throwError "custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} from {name}"
      modules := modules.insert mod
      count := count + 1
  unless modules.toList.length=66 do
    throwError m!"unexpected module coverage: {modules.toList.length}"
  logInfo m!"audited {count} declarations in {modules.toList.length} exploratory and inherited modules"
