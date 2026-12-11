import AWGNFourteenthOpposedTwoGuardPairTerminal
import AWGNFourteenthOpposedRetainedBothGuardsCircuit
import AWGNOpposedTwoGuardFiniteSupports
import AWGNAppendGuardSizedWitness
import AWGNFourteenthOpposedNormalPlaneFrame
import AWGNCompactNormalDimensionNoGuards
import AWGNPreparedFamilyRelativeScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 23000000 in
theorem RankThreeOpposedTwoGuardPacketSeven.opposed_two_guard_all_routes_closed {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacketSeven H (fun _=>k)) (oldG : opposedInitialBlendGaugeHistorySeven H) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ a,dot (P.cov j).pk.val (v (B.D a))=0)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (opp : ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  rcases R0.opposed_two_guard_pair_only oldG ki kj rank hb qd iz jz r rp opp K0 sp yl with (direct|two|one)|⟨_,a,I,c,af,Ii,Iz,cp,cz,ci,out,someMacro,notBoth⟩
  · exact Or.inl (by simpa only [hb] using direct)
  · exact Or.inr (Or.inr (Or.inl two))
  · exact Or.inr (Or.inr (Or.inr one))
  · subst a
    exact Or.inr (R0.opposed_two_guard_pair_terminal oldG ki kj rank hb qd iz jz r rp opp K0 sp yl I c Ii Iz cp cz ci out someMacro notBoth)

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
