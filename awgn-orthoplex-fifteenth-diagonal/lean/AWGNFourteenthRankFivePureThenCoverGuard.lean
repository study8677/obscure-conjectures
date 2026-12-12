import AWGNFourteenthLowOneGuardInitialActivationSevenResidual
import AWGNFourteenthLastDisjointTerminalSevenResidual
import AWGNFourteenthOpposedBlendHistoricalStage
import AWGNAlignHistoricalOffsetActivation
import AWGNAlignedTwoHistoryCoverFullSpanSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_five_pure_then_cover_guard {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k l : Fin B.q) (ik : i≠k) (jk : j≠k) (ki : k≠i) (kj : k≠j)
    (li : l≠i) (lj : l≠j) (lk : l≠k)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (H : FourteenthOpposedInitialBlendSevenResidual B i j P y)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : (B.k i+B.k j)+(B.k k+B.k l)=5)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn (H.stageAfter sp 0) P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*(P.cov j).pk.val a=0)
    (d : Fin B.b) (kz : (P.cov k).pk.weight=0) (r : R) (rp : 0<r)
    (cd : ∀ a,(P.cov k).pk.val a+r*v (B.D d) a=0)
    (qg : dot (P.cov j).pk.val (v (B.D d))=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  let L := H.stageAfter sp 0
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let Ps := P.rebase τ ts
  have sl a b : RealConverges (fun t=>Z (τ t) (B.F a) b) (y a b) :=
    limit_along_strict_steps _ _ (yl a b) τ ts
  obtain ⟨RH⟩ := B.low_one_guard_initial_activation k l (Ne.symm lk) d Ps kz r rp cd K0
    (fun t=>sp (τ t)) y sl
  let φ := fun t=>σ (RH.stage.σ t)
  have fs : StrictSteps φ := strict_steps_compose_sequences σ RH.stage.σ ss RH.stage.ss
  let La := L.alongSixResidual φ fs
  let Ra := RH.stage.unbaseSixResidual (fr:=P.frame) τ ts
  have time t : Ra.σ t=La.σ t := rfl
  let Ra' := Ra.withExactScheduleSix La.σ time
  obtain ⟨δ,ds,⟨Y⟩⟩ := Ra'.compactOn_some P.WL RH.mem RH.inj sp ω v P.iw P.iv
  let η := fun t=>RH.stage.σ (δ t)
  have es : StrictSteps η := strict_steps_compose_sequences RH.stage.σ δ RH.stage.ss ds
  let Xs := X.along η es
  let X' : HistoricalCompactOn La P.W0 ω v δ :=
    ⟨Xs.weight,Xs.val,Xs.block,Xs.limW,Xs.limV,Xs.global,Xs.mass,Xs.orthW,Xs.orthE,Xs.polar⟩
  have xe' : X'.val=X.val := rfl
  let A := B.opposedSites i j
  let M := B.activatesOneSites k d
  let E := B.opposedProbes i j (P.cov j).pk.val
  let D := B.activatesOneProbes k d
  have jM z (zk : z≠k) a b : B.A z a≠M b :=
    Fin.addCases (motive:=fun b=>B.A z a≠M b)
      (fun b=>by simpa only [M,activatesOneSites,Fin.addCases_left] using B.dis z k zk a b)
      (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using Ne.symm (B.da d z a)) b
  have jA z (zi : z≠i) (zj : z≠j) a b : B.A z a≠A b :=
    Fin.addCases (motive:=fun b=>B.A z a≠A b)
      (fun b=>by simpa only [A,opposedSites,Fin.addCases_left] using B.dis z i zi a b)
      (fun b=>by simpa only [A,opposedSites,Fin.addCases_right] using B.dis z j zj a b) b
  have dA b : B.D d≠A b := Fin.addCases (motive:=fun b=>B.D d≠A b)
    (fun b=>by simpa only [A,opposedSites,Fin.addCases_left] using B.da d i b)
    (fun b=>by simpa only [A,opposedSites,Fin.addCases_right] using B.da d j b) b
  have xD := historical_compact_orthogonal_opposed_guardSevenResidual B P A E L σ ss X k d
    (jA k ki kj) dA kz r rp cd sp
  have yE := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P Ra' δ ds Y i j
    (jM i ik) (jM j jk) iz jz u up ab sp
  have tailGeom z := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k z)=>⟨z,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have tq z (b : Fin (B.k z)) : dot (v (B.A z b.succ)) (P.cov j).pk.val=0 := by
    simpa only [Fin.addCases_left] using (tailGeom z).2.1 b (Fin.castAdd f j)
  have Eo z (zi : i≠z) (zj : j≠z) a (b : Fin (B.k z)) : dot (E a) (v (B.A z b.succ))=0 := by
    refine Fin.cases (motive:=fun a=>dot (E a) (v (B.A z b.succ))=0)
      ((dot_comm _ _).trans (tq z b)) ?_ a
    intro a
    exact Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.A z b.succ))=0)
      (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao i z zi a.succ b.succ)
      (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao j z zj a.succ b.succ) a
  have ED a b : dot (E a) (D b)=0 :=
    Fin.addCases (motive:=fun b=>dot (E a) (D b)=0)
      (fun b=>by simpa only [D,activatesOneProbes,joinVectors,Fin.addCases_left] using Eo k ik jk a b)
      (fun _=>by
        simp only [D,activatesOneProbes,joinVectors,Fin.addCases_right]
        exact Fin.cases (motive:=fun a=>dot (E a) (v (B.D d))=0) qg
          (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.D d))=0)
            (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
            (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ d) a) a) b
  let J := joinVectors E D
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd RH.pInd ED
  have JW a b : dot (P.W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using H.pW a b)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_right,D,Ps,FourteenthVariableSimplexFrameSevenResidual.rebase] using RH.pW a b) b
  have JY a b : dot (J a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (y b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using H.pY a b)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using RH.pY a b) a
  have JX a : dot (J a) X'.val=0 := Fin.addCases (motive:=fun a=>dot (J a) X'.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using X'.orthE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right,xe'] using xD a) a
  have JZ a : dot (J a) Y.val=0 := Fin.addCases (motive:=fun a=>dot (J a) Y.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using yE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Y.orthE a) a
  have ma a b : M a≠A b := Fin.addCases (motive:=fun a=>M a≠A b)
    (fun a=>by simpa only [M,activatesOneSites,Fin.addCases_left] using jA k ki kj a b)
    (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using dA b) a
  let T := fun a : Fin (B.k l)=>v (B.A l a.succ)
  let V := joinVectors J T
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have TW a b : dot (P.W0 a) (T b)=0 :=
    geo.2.1 _ (B.am l b.succ) _ _ (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am l b.succ)) a
  have TY a b : dot (T a) (y b)=0 := by
    simpa only [T,Fin.addCases_right] using (tailGeom l).2.1 a (Fin.natAdd B.q b)
  have TC a b : dot (T a) (P.cov b).pk.val=0 := by
    simpa only [T,Fin.addCases_left] using (tailGeom l).2.1 a (Fin.castAdd f b)
  have JT a b : dot (J a) (T b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (T b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left,T] using Eo l (Ne.symm li) (Ne.symm lj) a b)
    (fun a=>by
      simp only [J,joinVectors,Fin.addCases_right]
      exact RH.pTail a b.succ) a
  have VI : CoordinateIndependent V :=
    AwgnFieldProjection.independent_orthogonal_join _ _ Ji (B.tail_independent l) JT
  have VW a b : dot (P.W0 a) (V b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (V b)=0)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_left] using JW a b)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_right] using TW a b) b
  have ax b : dot (T b) X'.val=0 :=
    X'.orthogonalPositiveCore (B.A l) (B.am l) (B.az l) (jA l li lj)
      (B.l l) (B.lp l) (B.lz l) b.succ
  have az b : dot (T b) Y.val=0 :=
    Y.orthogonalPositiveCore (B.A l) (B.am l) (B.az l) (jM l lk)
      (B.l l) (B.lp l) (B.lz l) b.succ
  have Jc a : dot (J a) (P.cov l).pk.val=0 := Fin.addCases (motive:=fun a=>dot (J a) (P.cov l).pk.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using H.pOther a l li lj)
    (fun a=>by
      simp only [J,joinVectors,Fin.addCases_right]
      exact RH.pJ a) a
  have ext (x : Fin (n+7)→R) (jx : ∀ a,dot (J a) x=0) (tx : ∀ a,dot (T a) x=0) a : dot (V a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (V a) x=0)
      (fun a=>by simpa only [V,joinVectors,Fin.addCases_left] using jx a)
      (fun a=>by simpa only [V,joinVectors,Fin.addCases_right] using tx a) a
  exact aligned_two_history_cover_full_span_terminal_seven La Ra time δ ds X' Y
    H.mem RH.mem ma (B.A l) (B.am l) (jA l li lj) (jM l lk) (P.cov l).pk
    B.F B.fm B.fi H.fdis RH.fdis (fun a=>B.fa a l) y yl T (by omega) VI VW
    (ext _ JX ax) (ext _ JZ az) (ext _ Jc (TC · l)) (fun a b=>ext _ (JY · b) (TY · b) a)
    P.WL sp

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
