import AWGNThreeRayPairsExplicit
import AWGNTwelfthOpposedLoneGuardCanonical
import AWGNThreeRayPlaneCircuit
import AWGNTwelfthOpposedLoneGuardTriangleTerminal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 23000000 in
theorem RankThreeOpposedTwoGuardPacket.opposed_lone_guard_until_pairs {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacket H (fun _=>k)) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (d : Fin B.b)
    (qd : ∀ a,dot (P.cov j).pk.val (v (B.D a))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) : 
    let p := (P.cov k).pk
    let z := Fin.lastCases (motive:=fun _=>Fin (n+6)→R) (v (B.D d))
      (Fin.cases R0.x (fun _ : Fin 1=>p.val))
    let g := Fin.lastCases (motive:=fun _=>R) 0
      (Fin.cases R0.Ω (fun _ : Fin 1=>p.weight))
    Nonempty (ThreeGroupSizedSubtargetWitness (fun D=>D∈base) Z B.F (f+1)) ∨
    OneMacroTerminalSixResidual base Z B.F (f+1) ∨
    (PlanePairSupport z g y 0 1 ∨ PlanePairSupport z g y 0 2 ∨ PlanePairSupport z g y 1 2) := by
  intro p z g
  rcases R0.opposed_lone_guard_canonical ki kj rank d qd sp yl with proper|pairs|⟨oz,kz,yz,tri,ind⟩
  · exact Or.inl proper
  · obtain ⟨b,e,ne,eq⟩ := pairs
    exact Or.inr (Or.inr (plane_pair_support_explicit z g y b e ne eq))
  · exact Or.inr (Or.inl (R0.opposed_guard_triangle_closes ki kj rank d (qd d) oz kz tri ind K0 sp yl yz))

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
