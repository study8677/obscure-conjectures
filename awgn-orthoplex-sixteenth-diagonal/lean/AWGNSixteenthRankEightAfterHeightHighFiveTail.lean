import AWGNSixteenthRankEightAfterHeightHighSixTail
import AWGNSixteenthHeightHighFiveTailEnergy
import AWGNDependentFamilySubtargetEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum joinVectors dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 8000000 in
theorem sixteenth_rank_eight_reduce_after_height_high_five_tail {r : Nat} (hr : 5≤r)
    (K : R) (hk : 0≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (remaining : ∀ (V : Fin (r+r+12)→Fin (r+14)→R)
      (Z : Nat→Fin (r+r+12)→Fin (r+14)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (r+14))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (r+r+12)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=r+6 → C.regularBlocks=[] →
      ∀ (w : Nat→CentroidBlock (r+r+12)→R) (ω : CentroidBlock (r+r+12)→R)
        (v : CentroidBlock (r+r+12)→Fin (r+14)→R),
        (∀ t D,0≤w t D)→(∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))→
        (∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*U t*D.center Z t j) (v D j))→
        (∀ D∈centroidBlocks C,ω D+coordSize (v D)=1)→
        (∀ D∈centroidBlocks C,0<ω D→∀ j,RealConverges (fun t=>U t*D.center Z t j) (v D j/ω D))→
        ∀ (h f : Nat), 7≤h → h≤12 → f+h-8=r-2 →
        ∀ (σ : Nat→Nat), StrictSteps σ →
        ∀ (B : LowFamilyLabelsAnyResidual (n:=r+6) (f:=f) (zdim:=8) (centroidBlocks C) ω v h)
          (P : VariableSimplexFrameAnyResidual (n:=r+6) (zdim:=8) (fun D=>D∈centroidBlocks C)
            (fun t=>centroidCodeScaled Z U (σ t)) (fun t=>(1:R)/U (σ t)) K B.A ω v B.l),
          ¬(11≤h ∧ B.a=5) → ¬(11≤h ∧ B.a=6) → ¬(h=10 ∧ B.q=3 ∧ B.b=4 ∧ B.a=3) → ¬(h=10 ∧ B.q=3 ∧ B.b=3 ∧ B.a=4) → ¬(h=10 ∧ B.q=4 ∧ B.b=2 ∧ B.a=4) → ¬(h=10 ∧ B.q+B.b=5 ∧ B.a=5 ∧ (B.q=3∨B.q=4)) → ¬(h=10 ∧ B.q=3 ∧ B.b=1 ∧ B.a=6) → ¬(h=10 ∧ B.q=5 ∧ B.b=0) → ¬(h=9 ∧ B.q=3 ∧ B.b=3) → ¬(h=9 ∧ B.q=4 ∧ B.b=1) → ¬(h=9 ∧ B.q=3 ∧ B.b=2) → ¬(h=9 ∧ B.q=3 ∧ B.b=1) → ¬(h=9 ∧ B.q=2 ∧ B.b=5) → ¬(h=9 ∧ B.q=2 ∧ B.b=3) → ¬(h=9 ∧ B.q=2 ∧ B.b=4) → ¬(h=9 ∧ B.q=2 ∧ B.b=2) → ¬(h=9 ∧ B.q=2 ∧ B.b=1) → ¬(h=8 ∧ B.q=2 ∧ B.b=4) → ¬(h=8 ∧ B.q=3 ∧ B.b=2) → ¬(h=8 ∧ B.q=2 ∧ B.b=3) → ¬(h=8 ∧ B.q=3 ∧ B.b=1) → ¬(h=9 ∧ B.q=4 ∧ B.b=0) → ¬(h=10 ∧ B.q=4 ∧ B.b=0) → ¬(h=9 ∧ B.q=3 ∧ B.b=0) → ¬(h=8 ∧ B.q=2 ∧ B.b=2) → ¬(h=8 ∧ B.q=3 ∧ B.b=0) → ¬(h=8 ∧ B.q=4 ∧ B.b=0) → ¬(h=7 ∧ B.q=3 ∧ B.b=1) → ¬(h=7 ∧ B.q=2 ∧ B.b=3) → ¬(h=7 ∧ B.q=2 ∧ B.b=2) → ¬(B.a=7 ∧ B.b=0) → ¬(h=7 ∧ B.q=3 ∧ B.b=0) → (h≤8 → ¬(B.q=2 ∧ B.b=1)) → ¬(B.q=2 ∧ B.b=0) → B.a+B.b<8 → B.dependent P → (h=2*B.q+B.b→∀ i,B.k i=1) →
          (h=2*B.q+B.b+1→∃ i,B.k i=2 ∧ ∀ j,j≠i→B.k j=1) →
          (∀ i j,RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (v (B.F i) j/ω (B.F i))) →
          ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
            4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t)))) :
    SixteenthRemainingEight r K φ := by
  apply sixteenth_rank_eight_reduce_after_height_high_six_tail hr K hk φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg w ω v w0 wl vl mass fin h f hl hi key σ ss B P nonHighSix nonTenThreeCoverFourRaw nonTenThreeCoverThreeRaw nonTenSixCompact nonTenFiveCompact nonTenThreeCoversOneRaw nonTenPureFive nonNineThreePairsThreeGuards nonNineFourOne nonNineThreeTwoGuards nonNineThreeLoneGuard nonNineTwoFiveGuards nonNineTwoThreeGuards nonNineTwoFourGuards nonNineTwoTwoGuards nonNineTwoLoneGuard nonFourGuards nonThreePairsTwoGuards nonThreeGuard nonThreeMacroLoneGuard nonNinePureFour nonTenPureFour nonNinePureThree nonTwoMacros nonPureThree nonFourPairs nonThreePairs nonThreeGuards nonTwoGuards nonPureRank nonPure narrow easy unsat dep pairs tri yL
  by_cases hit : 11≤h ∧ B.a=5
  · obtain ⟨hh,ha⟩ := hit
    have hb : B.b≤2 := by omega
    exact sixteenth_height_high_five_tail_energy hr K hk φ hφ0 hφ1 C full ho reg Z hZ U Up key σ ss
      B P hh hb ha yL
  · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg w ω v w0 wl vl mass fin
      h f hl hi key σ ss B P hit nonHighSix nonTenThreeCoverFourRaw nonTenThreeCoverThreeRaw nonTenSixCompact nonTenFiveCompact nonTenThreeCoversOneRaw nonTenPureFive nonNineThreePairsThreeGuards nonNineFourOne nonNineThreeTwoGuards nonNineThreeLoneGuard nonNineTwoFiveGuards nonNineTwoThreeGuards nonNineTwoFourGuards nonNineTwoTwoGuards nonNineTwoLoneGuard nonFourGuards nonThreePairsTwoGuards nonThreeGuard nonThreeMacroLoneGuard nonNinePureFour nonTenPureFour nonNinePureThree nonTwoMacros nonPureThree nonFourPairs nonThreePairs nonThreeGuards nonTwoGuards nonPureRank nonPure narrow easy unsat dep pairs tri yL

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
