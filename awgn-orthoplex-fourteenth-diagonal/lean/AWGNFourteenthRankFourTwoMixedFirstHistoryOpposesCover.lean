import AWGNHistoryCoverOppositionWithRetainedHistoryAndCoverFullSpan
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
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_two_mixed_first_history_opposes_cover {m n f h : Nat}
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
    ∀ (La : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
          (B.activatesOneSites i d) (B.activatesOneProbes i d))
      (Ra : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
          (B.activatesOneSites k g) (B.activatesOneProbes k g))
      (time : ∀ t,Ra.σ t=La.σ t) (δ : Nat→Nat), StrictSteps δ →
      ∀ (X' : HistoricalCompactOn La P.W0 ω v δ)
      (Y : HistoricalCompactOn (Ra.withExactScheduleSix La.σ time) P.W0 ω v δ),
      X'.weight=0→(P.cov m₀).pk.weight=0→
      ∀ u₀ : R,0<u₀→(∀ a,X'.val a+u₀*(P.cov m₀).pk.val a=0) →
      (dot (P.cov m₀).pk.val Y.val=0) →
      (dot (P.cov m₀).pk.val (P.cov m₁).pk.val=0) →
      (∀ a,dot (P.cov m₀).pk.val (y a)=0) →
      Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  classical
  intro La Ra time δ ds X' Y xz pz u₀ up₀ rel py pv pf
  obtain ⟨H⟩ := B.low_one_guard_initial_activation i k ik d P iz u up ab K0 sp y yl
  obtain ⟨RH,_,_,_,_,dis,ED⟩ := H.align_second_disjoint_guard g ik dg r rp kz cd K0 sp yl
  let Ra' := Ra.withExactScheduleSix La.σ time
  let A := B.activatesOneSites i d
  let M := B.activatesOneSites k g
  let E := B.activatesOneProbes i d
  let D := B.activatesOneProbes k g
  have jM z (zk : z≠k) a b : B.A z a≠M b :=
    Fin.addCases (motive:=fun b=>B.A z a≠M b)
      (fun b=>by simpa only [M,activatesOneSites,Fin.addCases_left] using B.dis z k zk a b)
      (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using Ne.symm (B.da g z a)) b
  have jA z (zi : z≠i) a b : B.A z a≠A b :=
    Fin.addCases (motive:=fun b=>B.A z a≠A b)
      (fun b=>by simpa only [A,activatesOneSites,Fin.addCases_left] using B.dis z i zi a b)
      (fun _=>by simpa only [A,activatesOneSites,Fin.addCases_right] using Ne.symm (B.da d z a)) b
  have dM b : B.D d≠M b := Fin.addCases (motive:=fun b=>B.D d≠M b)
    (fun b=>by simpa only [M,activatesOneSites,Fin.addCases_left] using B.da d k b)
    (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using fun h=>dg (B.di h)) b
  have gA b : B.D g≠A b := Fin.addCases (motive:=fun b=>B.D g≠A b)
    (fun b=>by simpa only [A,activatesOneSites,Fin.addCases_left] using B.da g i b)
    (fun _=>by simpa only [A,activatesOneSites,Fin.addCases_right] using fun h=>dg (B.di h.symm)) b
  have yE := B.mixed_pair_historical_cross P i d iz u up ab Ra' δ ds Y (jM i ik) dM sp
  have tailGeom z := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k z)=>⟨z,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have ma a b : M a≠A b := Ne.symm (dis b a)
  let Ip z (zi : z≠i) := Classical.choice (B.low_one_guard_initial_activation i z (Ne.symm zi) d P iz u up ab K0 sp y yl)
  let Kp z (zk : z≠k) := Classical.choice (B.low_one_guard_initial_activation k z (Ne.symm zk) g P kz r rp cd K0 sp y yl)
  let T z (b : Fin (B.k z)) := v (B.A z b.succ)
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have TW z a b : dot (P.W0 a) (T z b)=0 :=
    geo.2.1 _ (B.am z b.succ) _ _ (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am z b.succ)) a
  have TY z a b : dot (T z a) (y b)=0 := by
    simpa only [T,Fin.addCases_right] using (tailGeom z).2.1 a (Fin.natAdd B.q b)
  have TC z a b : dot (T z a) (P.cov b).pk.val=0 := by
    simpa only [T,Fin.addCases_left] using (tailGeom z).2.1 a (Fin.castAdd f b)
  have az b : dot (T m₀ b) Y.val=0 :=
    Y.orthogonalPositiveCore (B.A m₀) (B.am m₀) (B.az m₀) (jM m₀ mk)
      (B.l m₀) (B.lp m₀) (B.lz m₀) b.succ
  have anti : X'.val=(fun a=> -(u₀*(P.cov m₀).pk.val a)) :=
    funext (fun a=>awgn_add_eq_zero_negative _ _ (rel a))
  have nc t : Ra'.σ t=La.σ t := rfl
  exact history_cover_opposition_with_retained_history_and_cover_full_span La Ra' nc δ ds X' Y
    (B.A m₀) (P.cov m₀).pk
    (Classical.choice ((P.cov m₀).centered P.WL P.frame (B.am m₀) pz (B.lp m₀) (B.lm m₀) (B.lz m₀)
      (fun u t=>P.iv _ (B.am m₀ u) t)))
    H.mem H.inj RH.mem RH.inj (B.am m₀) (B.ai m₀)
    ma (fun a b=>Ne.symm (jM m₀ mk b a)) (fun a b=>Ne.symm (jA m₀ mi b a))
    B.F B.fm B.fi H.fdis RH.fdis (fun a=>B.fa a m₀) y yl K0 sp P.WL P.iw P.iv
    u₀ up₀ xz pz anti (by omega) H.pInd H.pW H.pY (B.tail_independent m₀) (TW m₀) (TY m₀)
    (fun a b=>(Ip m₀ mi).pTail a b.succ) (Ip m₀ mi).pJ (TC m₀ · m₀) pf ED
    (fun a b=>(dot_comm _ _).trans ((Kp m₀ mk).pTail b a.succ))
    (fun b=>(dot_comm _ _).trans ((Kp m₀ mk).pJ b)) RH.pInd RH.pW RH.pY yE az py
    (by
      intro L' η es XX a
      let N := entryJoin3 A (B.A m₀) (fun b : Fin 0=>Fin.elim0 b)
      have sep U (uA : ∀ b,U≠A b) (uM : ∀ b,U≠B.A m₀ b) b : U≠N b :=
        Fin.addCases (motive:=fun b=>U≠N b)
          (fun b=>Fin.addCases (motive:=fun b=>U≠N (Fin.castAdd 0 b))
            (fun b=>by simpa only [N,entryJoin3_left] using uA b)
            (fun b=>by simpa only [N,entryJoin3_middle] using uM b) b)
          (fun b=>Fin.elim0 b) b
      exact B.mixed_pair_historical_cross P k g kz r rp cd L' η es XX
        (fun b=>sep _ (jA k (Ne.symm ik) b) (B.dis k m₀ (Ne.symm mk) b))
        (sep _ gA (B.da g m₀)) sp a)
    (B.A m₁) (B.am m₁) (jA m₁ ni) (jM m₁ nk) (B.dis m₁ m₀ (Ne.symm mn)) (B.fa · m₁)
    (P.cov m₁).pk (T m₁) Fin.succ (fun _=>rfl) (B.az m₁) (B.l m₁) (B.lp m₁) (B.lz m₁)
    (B.tail_independent m₁) (TW m₁) (TY m₁) (TC m₁ · m₁)
    (fun a b=>(Ip m₁ ni).pTail a b.succ) (fun a b=>(Kp m₁ nk).pTail a b.succ)
    (fun a b=>B.ao m₀ m₁ mn a.succ b.succ)
    (fun a=>(dot_comm _ _).trans (TC m₁ a m₀))
    (Ip m₁ ni).pJ (Kp m₁ nk).pJ (TC m₀ · m₁) pv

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
