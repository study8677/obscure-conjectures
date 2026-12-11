import AWGNAlignedThreeHistoryFullSpanSeven
import AWGNThreeHistoryCommonTail
import AWGNAlignedTwoHistoryCoverFamilyLineSeven
import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthMixedPairHistoricalCross
import AWGNFourteenthAlignedDisjointGuardActivationSevenResidual
import AWGNFourteenthLastDisjointTerminalSevenResidual
import AWGNHistoryCoverOppositionWithRetainedHistoryFullSpan
import AWGNAlignedTwoHistoryOppositionRetainedFullSpan
import AWGNThreePlaneOpposedPairOrientation
import AWGNAlignedTwoHistoriesOneCoverLine
import AWGNFourteenthBothGuardsSecondaryPlane
import AWGNFourteenthLowOneGuardInitialActivationSevenResidual
import AWGNFourteenthOpposedBlendHistoricalStage
import AWGNAlignHistoricalOffsetActivation
import AWGNAlignedTwoHistoryCoverFullSpanSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_two_disjoint_mixed_and_pure_pairs {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i k m₀ m₁ : Fin B.q) (ik : i≠k) (d g : Fin B.b) (dg : d≠g)
    (mi : m₀≠i) (mk : m₀≠k) (ni : m₁≠i) (nk : m₁≠k) (mn : m₀≠m₁)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : (B.k i+B.k k)+(B.k m₀+B.k m₁)=4)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0)
    (kz : (P.cov k).pk.weight=0) (r : R) (rp : 0<r)
    (cd : ∀ a,(P.cov k).pk.val a+r*v (B.D g) a=0) :
    ∀ (_mz : (P.cov m₀).pk.weight=0) (_nz : (P.cov m₁).pk.weight=0)
      (c : R),0<c→(∀ a,(P.cov m₀).pk.val a+c*(P.cov m₁).pk.val a=0)→
      Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  classical
  intro mz nz c cp mnOpp
  obtain ⟨H⟩ := B.low_one_guard_initial_activation i k ik d P iz u up ab K0 sp y yl
  obtain ⟨RH,La,Ra,tEq,_,dis,ED⟩ := H.align_second_disjoint_guard g ik dg r rp kz cd K0 sp yl
  have time t : Ra.σ t=La.σ t := congrFun tEq.symm t
  obtain ⟨C⟩ := B.pair_opposed_initial_blend m₀ m₁ mn P mz nz c cp mnOpp K0 sp y yl
  let U₀ := C.stageAfter sp 0
  have shift t : U₀.σ t=t+C.J := by simp [U₀,FourteenthOpposedInitialBlendSevenResidual.stageAfter]
  obtain ⟨L,M,U,lm,lu⟩ := align_third_offset_to_two_histories La Ra U₀ time C.J shift
  let M' := M.withExactScheduleSix L.σ lm
  let U' := U.withExactScheduleSix L.σ lu
  obtain ⟨δ,ds,⟨X⟩,⟨Y⟩,⟨Z'⟩⟩ := three_histories_compact_on_common_tail L M' U' P.WL
    H.mem H.inj RH.mem RH.inj C.mem C.inj sp ω v P.iw P.iv
  let A := B.activatesOneSites i d
  let Mb := B.activatesOneSites k g
  let E := B.activatesOneProbes i d
  let D := B.activatesOneProbes k g
  have jM z (zk : z≠k) a b : B.A z a≠Mb b :=
    Fin.addCases (motive:=fun b=>B.A z a≠Mb b)
      (fun b=>by simpa only [Mb,activatesOneSites,Fin.addCases_left] using B.dis z k zk a b)
      (fun _=>by simpa only [Mb,activatesOneSites,Fin.addCases_right] using Ne.symm (B.da g z a)) b
  have jA z (zi : z≠i) a b : B.A z a≠A b :=
    Fin.addCases (motive:=fun b=>B.A z a≠A b)
      (fun b=>by simpa only [A,activatesOneSites,Fin.addCases_left] using B.dis z i zi a b)
      (fun _=>by simpa only [A,activatesOneSites,Fin.addCases_right] using Ne.symm (B.da d z a)) b
  have dM b : B.D d≠Mb b := Fin.addCases (motive:=fun b=>B.D d≠Mb b)
    (fun b=>by simpa only [Mb,activatesOneSites,Fin.addCases_left] using B.da d k b)
    (fun _=>by simpa only [Mb,activatesOneSites,Fin.addCases_right] using fun h=>dg (B.di h)) b
  have gA b : B.D g≠A b := Fin.addCases (motive:=fun b=>B.D g≠A b)
    (fun b=>by simpa only [A,activatesOneSites,Fin.addCases_left] using B.da g i b)
    (fun _=>by simpa only [A,activatesOneSites,Fin.addCases_right] using fun h=>dg (B.di h.symm)) b
  have xD := B.mixed_pair_historical_cross P k g kz r rp cd L δ ds X (jA k (Ne.symm ik)) gA sp
  have yE := B.mixed_pair_historical_cross P i d iz u up ab M' δ ds Y (jM i ik) dM sp
  let Uc := B.opposedSites m₀ m₁
  let T := B.opposedProbes m₀ m₁ (P.cov m₁).pk.val
  have jU z (z₀ : z≠m₀) (z₁ : z≠m₁) a b : B.A z a≠Uc b :=
    Fin.addCases (motive:=fun b=>B.A z a≠Uc b)
      (fun b=>by simpa only [Uc,opposedSites,Fin.addCases_left] using B.dis z m₀ z₀ a b)
      (fun b=>by simpa only [Uc,opposedSites,Fin.addCases_right] using B.dis z m₁ z₁ a b) b
  have dU z b : B.D z≠Uc b :=
    Fin.addCases (motive:=fun b=>B.D z≠Uc b)
      (fun b=>by simpa only [Uc,opposedSites,Fin.addCases_left] using B.da z m₀ b)
      (fun b=>by simpa only [Uc,opposedSites,Fin.addCases_right] using B.da z m₁ b) b
  have zuE := B.mixed_pair_historical_cross P i d iz u up ab U' δ ds Z' (jU i (Ne.symm mi) (Ne.symm ni)) (dU d) sp
  have zuD := B.mixed_pair_historical_cross P k g kz r rp cd U' δ ds Z' (jU k (Ne.symm mk) (Ne.symm nk)) (dU g) sp
  have xa := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P L δ ds X m₀ m₁ (jA m₀ mi) (jA m₁ ni) mz nz c cp mnOpp sp
  have ya := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P M' δ ds Y m₀ m₁ (jM m₀ mk) (jM m₁ nk) mz nz c cp mnOpp sp
  let J := joinVectors E D
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd RH.pInd ED
  have JW a b : dot (P.W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using H.pW a b)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_right] using (show dot (P.W0 a) (D b)=0 from RH.pW a b)) b
  have JY a b : dot (J a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (y b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using H.pY a b)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using RH.pY a b) a
  have JX a : dot (J a) X.val=0 := Fin.addCases (motive:=fun a=>dot (J a) X.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using X.orthE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using xD a) a
  have JZ a : dot (J a) Y.val=0 := Fin.addCases (motive:=fun a=>dot (J a) Y.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using yE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Y.orthE a) a
  have ma a b : Mb a≠A b := Ne.symm (dis b a)
  have ua a b : Uc a≠A b := Fin.addCases (motive:=fun a=>Uc a≠A b)
    (fun a=>by simpa only [Uc,opposedSites,Fin.addCases_left] using jA m₀ mi a b)
    (fun a=>by simpa only [Uc,opposedSites,Fin.addCases_right] using jA m₁ ni a b) a
  have ub a b : Uc a≠Mb b := Fin.addCases (motive:=fun a=>Uc a≠Mb b)
    (fun a=>by simpa only [Uc,opposedSites,Fin.addCases_left] using jM m₀ mk a b)
    (fun a=>by simpa only [Uc,opposedSites,Fin.addCases_right] using jM m₁ nk a b) a
  let Ip z (zi : z≠i) := Classical.choice (B.low_one_guard_initial_activation i z (Ne.symm zi) d P iz u up ab K0 sp y yl)
  let Kp z (zk : z≠k) := Classical.choice (B.low_one_guard_initial_activation k z (Ne.symm zk) g P kz r rp cd K0 sp y yl)
  have ET a b : dot (E a) (T b)=0 :=
    Fin.cases (motive:=fun b=>dot (E a) (T b)=0) ((Ip m₁ ni).pJ a)
      (fun b=>Fin.addCases (motive:=fun b=>dot (E a) (T b.succ)=0)
        (fun b=>by simpa only [T,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using (Ip m₀ mi).pTail a b.succ)
        (fun b=>by simpa only [T,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using (Ip m₁ ni).pTail a b.succ) b) b
  have DT a b : dot (D a) (T b)=0 :=
    Fin.cases (motive:=fun b=>dot (D a) (T b)=0) ((Kp m₁ nk).pJ a)
      (fun b=>Fin.addCases (motive:=fun b=>dot (D a) (T b.succ)=0)
        (fun b=>by simpa only [T,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using (Kp m₀ mk).pTail a b.succ)
        (fun b=>by simpa only [T,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using (Kp m₁ nk).pTail a b.succ) b) b
  have JT a b : dot (J a) (T b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (T b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using ET a b)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using DT a b) a
  let N := joinVectors J T
  have Ni : CoordinateIndependent N := AwgnFieldProjection.independent_orthogonal_join _ _ Ji C.pInd JT
  have NW a b : dot (P.W0 a) (N b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (N b)=0)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_left] using JW a b)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_right] using C.pW a b) b
  have lift z (jz : ∀ a,dot (J a) z=0) (tz : ∀ a,dot (T a) z=0) a : dot (N a) z=0 :=
    Fin.addCases (motive:=fun a=>dot (N a) z=0)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using jz a)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_right] using tz a) a
  have JZ' a : dot (J a) Z'.val=0 := Fin.addCases (motive:=fun a=>dot (J a) Z'.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using zuE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using zuD a) a
  have dim : ((B.k i+1)+(B.k k+1))+((B.k m₀+B.k m₁)+1)=7 := by omega
  exact aligned_three_history_full_span_terminal_seven L M lm δ ds X Y H.mem RH.mem ma
    Uc C.mem ua ub U lu Z' B.F B.fm B.fi H.fdis RH.fdis C.fdis y yl dim Ni NW
    (lift _ JX xa) (lift _ JZ ya) (lift _ JZ' Z'.orthE)
    (fun a b=>lift _ (JY · b) (C.pY · b) a) P.WL sp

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
