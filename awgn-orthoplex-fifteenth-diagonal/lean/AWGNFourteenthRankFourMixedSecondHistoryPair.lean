import AWGNFourteenthHistoryOneCoverOpposedTwoRetainedLineCloses
import AWGNFourteenthLastDisjointTerminalSevenResidual
import AWGNFourteenthRankFiveMixedPairCoversLine
import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthHistoryOneCoverOpposedArbitraryRetained

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_mixed_second_history_pair {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k l r : Fin B.q) (ki : k≠i) (li : l≠i) (ri : r≠i)
    (lk : l≠k) (rk : r≠k) (lr : l≠r)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (rank : (B.k i+B.k k)+(B.k l+B.k r)=4)
    (d : Fin B.b) (iz : (P.cov i).pk.weight=0) (ρ : R) (ρp : 0<ρ)
    (first : ∀ u,(P.cov i).pk.val u+ρ*v (B.D d) u=0)
    (H : LowOneGuardInitialActivationSevenResidual B i j d P y)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (xz : X.weight=0) (kz : (P.cov k).pk.weight=0)
    (u : R) (up : 0<u) (opp : ∀ a,X.val a+u*(P.cov k).pk.val a=0)
    (klP : dot (P.cov k).pk.val (P.cov l).pk.val=0)
    (krP : dot (P.cov k).pk.val (P.cov r).pk.val=0)
    (ky : ∀ a,dot (P.cov k).pk.val (y a)=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  classical
  let stage (z : Fin B.q) (zi : z≠i) := Classical.choice
    (B.low_one_guard_initial_activation i z (Ne.symm zi) d P iz ρ ρp first K0 sp y yl)
  have cross δ ds (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
      (B.opposedSites l r) (B.opposedProbes l r (P.cov r).pk.val)) (Y : HistoricalCompactOn L P.W0 ω v δ) :=
    historical_compact_orthogonal_opposed_guardSevenResidual B P (B.opposedSites l r)
      (B.opposedProbes l r (P.cov r).pk.val) L δ ds Y i d
      (fun a b=>Fin.addCases (motive:=fun b=>B.A i a≠B.opposedSites l r b)
        (fun b=>by simpa only [opposedSites,Fin.addCases_left] using B.dis i l (Ne.symm li) a b)
        (fun b=>by simpa only [opposedSites,Fin.addCases_right] using B.dis i r (Ne.symm ri) a b) b)
      (fun b=>Fin.addCases (motive:=fun b=>B.D d≠B.opposedSites l r b)
        (fun b=>by simpa only [opposedSites,Fin.addCases_left] using B.da d l b)
        (fun b=>by simpa only [opposedSites,Fin.addCases_right] using B.da d r b) b)
      iz ρ ρp first sp
  exact B.history_one_cover_opposed_two_retained_line_closes k l r lk rk lr P K0 sp y yl (by omega)
    H.stage H.mem H.inj (stage k ki).jdis (stage l li).jdis (stage r ri).jdis H.fdis H.pInd H.pW H.pY
    (stage k ki).pTail (stage l li).pTail (stage r ri).pTail σ ss X xz kz u up opp klP krP ky
    (stage k ki).pJ (stage l li).pJ (stage r ri).pJ cross

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
