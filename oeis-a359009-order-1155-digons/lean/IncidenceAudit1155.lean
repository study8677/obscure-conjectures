import EndpointProvider1155
import GeometricCut1155
import PhaseHigh1155
import RootBoxCutTable1155

namespace A359AllOrder
open IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion

theorem certified_physical_digon_corners1155 (P : Polygon 1155)
    (w : Point R) (wa : away P.carriers w)
    (two : twoBoundaryEdges (regularBoundary P.carriers P.marks w)) :
    ∃ (A B : Carrier) (p q x y : Point R), A∈P.carriers ∧ B∈P.carriers ∧ A≠B ∧
      regular P.carriers P.marks p ∧ regular P.carriers P.marks q ∧
      A.has p ∧ B.has q ∧ x≠y ∧ A.has x ∧ A.has y ∧ B.has x ∧ B.has y ∧
      (let E := ConnectedComponent (regular P.carriers P.marks) p
       let G := ConnectedComponent (regular P.carriers P.marks) q
       BoxClosure E x ∧ BoxClosure E y ∧ BoxClosure G x ∧ BoxClosure G y ∧
       (∀ z,E z→onFrontier (ConnectedComponent (away P.carriers) w) z) ∧
       (∀ z,G z→onFrontier (ConnectedComponent (away P.carriers) w) z)) :=
  any_digon_has_two_shared_corners1155 P (has_regular_edge_ends1155 P) w wa two

#print axioms certified_physical_digon_corners1155
end A359AllOrder

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if !#[`CountIndex1155,`CutResidual1155,`CrossPowerProduct1155,`ShellInteger1155,
         `ShellConcavity1155,`GeometricCut1155,`PhaseHigh1155,`RootBoxCutTable1155,
         `TwoSupports1155,`CrossLocally1155,`CircleStraighten1155,`NearStraighten1155,
         `LocalSidePatches1155,`LoneFront1155,`SideClosure1155,`WholeEdges1155,`FiniteScalarGap1155,
         `CurveGap1155,`SharedCorner1155,`EndpointProvider1155].contains mod then continue
    if let .axiomInfo _ := info then throwError "unexpected local assumption: {name}"
    for ax in ← Lean.collectAxioms name do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError m!"unapproved dependency {ax} in {name}"
    checked := checked+1
  unless checked>0 do throwError "empty audit"
  logInfo m!"1155 recovered geometry: audited all {checked} declarations across the recovery modules"
