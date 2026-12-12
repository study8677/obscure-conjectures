import A238822Even

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mods := #[
    `EvenChordCube, `PrimitivePolynomial, `PolynomialFrobenius, `RootCharacterSum, `CRTCharacter,
    `PrimitiveGram, `GramTensor, `GenericGram, `TreeReduction, `SixRootSplit,
    `PolynomialRootBound, `RadixBridge, `MonicRemainder, `FixedRootTables, `ScaledTable,
    `ScaledRootLink, `BlockDecomposition, `ScaleResidue, `ScaleAdmissible, `UniformBlock,
    `ThreeUnitRoots, `ZeroRootBlocks, `ShiftedPhases, `ShiftedBlocks, `TripleBlocks,
    `FullRootClass, `FamilyLists, `CountConcurrent, `OrderedCircle, `ComplexPair,
    `SupportFourier, `SupportGeometry, `RationalCauchy, `CirclePolynomials, `EvenChordGeometry,
    `IndexedCount, `EquilateralIntersections, `PhasePolynomial, `RealizedIndexedCount, `UnlabelledChords,
    `NormalizeTriangle, `LiteralGeometry, `DirectionClasses, `CanonicalLabels, `TriangleRealization,
    `LiteralIndexed, `PlacedUniqueness, `LiteralCount, `A238822Even]
  let mut c : Std.HashMap Name Nat := {}
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.header.moduleNames[idx.toNat]!
      if mods.contains modName then
        if let .axiomInfo _ := info then
          throwError "local axiom: {name}"
        for dep in ← Lean.collectAxioms name do
          unless #[`propext,`Classical.choice,`Quot.sound].contains dep do
            throwError "disallowed axiom {dep} in {name}"
        c := c.insert modName (c.getD modName 0+1)
  for m in mods do
    let n := c.getD m 0
    if n=0 then throwError "module missing: {m}"
    logInfo m!"{m}: audited {n} constants"
