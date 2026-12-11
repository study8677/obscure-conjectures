import AWGNAlignedTwoHistoryCoverGuardLineSeven
import AWGNHistoryGuardOppositionWithRetainedHistoryAndCoverFullSpan
import AWGNFourteenthMixedPairHistoricalCross
import AWGNAlignedTwoHistoriesOneGuardLine
import AWGNHistoryGuardOppositionWithRetainedHistoryFullSpan
import AWGNFourteenthOpposedBlendHistoricalStage
import AWGNAlignHistoricalOffsetActivation
import AWGNAlignedTwoHistoryCoverFullSpanSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_mixed_then_disjoint_pure_pair_with_cover_guard {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j₀ k l m₀ : Fin B.q) (ik : i≠k) (il : i≠l) (kl : k≠l) (mi : m₀≠i) (mk : m₀≠k) (ml : m₀≠l) (g d : Fin B.b) (dg₀ : d≠g)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (H : LowOneGuardInitialActivationSevenResidual B i j₀ g P y)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : (B.k i+(B.k k+B.k l))+B.k m₀=4)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*v (B.D g) a=0)
    (gg : dot (v (B.D g)) (v (B.D d))=0)
    (kz : (P.cov k).pk.weight=0) (lz : (P.cov l).pk.weight=0) (r : R) (rp : 0<r)
    (cd : ∀ a,(P.cov k).pk.val a+r*(P.cov l).pk.val a=0)
    (lg : dot (P.cov l).pk.val (v (B.D d))=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) ∨
    ((P.cov m₀).pk.weight=0 ∧ ∃ r:R,0<r ∧ ∀ a,(P.cov m₀).pk.val a+r*v (B.D d) a=0) := by
  obtain ⟨RH⟩ := B.pair_opposed_initial_blend k l kl P kz lz r rp cd K0 sp y yl
  let L := H.stage
  let Q := RH.stageAfter sp 0
  have off t : Q.σ t=t+RH.J := rfl
  obtain ⟨La,Ra,time,Xa,xe,_⟩ := align_historical_offset_activation L Q RH.J off σ ss X
  let Ra' := Ra.withExactScheduleSix La.σ time
  obtain ⟨δ,ds,⟨Y⟩⟩ := Ra'.compactOn_some P.WL RH.mem RH.inj sp ω v P.iw P.iv
  let X' := Xa.along δ ds
  have xe' : X'.val=X.val := xe
  let A := B.activatesOneSites i g
  let M := B.opposedSites k l
  let E := B.activatesOneProbes i g
  let D := B.opposedProbes k l (P.cov l).pk.val
  have jM z (zk : z≠k) (zl : z≠l) a b : B.A z a≠M b :=
    Fin.addCases (motive:=fun b=>B.A z a≠M b)
      (fun b=>by simpa only [M,opposedSites,Fin.addCases_left] using B.dis z k zk a b)
      (fun b=>by simpa only [M,opposedSites,Fin.addCases_right] using B.dis z l zl a b) b
  obtain ⟨Kp⟩ := B.low_one_guard_initial_activation i k ik g P iz u up ab K0 sp y yl
  obtain ⟨Lp⟩ := B.low_one_guard_initial_activation i l il g P iz u up ab K0 sp y yl
  have jA z (zi : i≠z) b c : B.A z b≠A c :=
    Fin.addCases (motive:=fun c=>B.A z b≠A c)
      (fun c=>by simpa only [A,activatesOneSites,Fin.addCases_left] using B.dis z i (Ne.symm zi) b c)
      (fun _=>by simpa only [A,activatesOneSites,Fin.addCases_right] using Ne.symm (B.da g z b)) c
  have gM b : B.D g≠M b := Fin.addCases (motive:=fun b=>B.D g≠M b)
    (fun b=>by simpa only [M,opposedSites,Fin.addCases_left] using B.da g k b)
    (fun b=>by simpa only [M,opposedSites,Fin.addCases_right] using B.da g l b) b
  have xD := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P L σ ss X k l
    Kp.jdis Lp.jdis kz lz r rp cd sp
  have yE := B.mixed_pair_historical_cross P i g iz u up ab Ra' δ ds Y (jM i ik il) gM sp
  have ED a b : dot (E a) (D b)=0 :=
    Fin.cases (motive:=fun b=>dot (E a) (D b)=0) (Lp.pJ a)
      (fun b=>Fin.addCases (motive:=fun b=>dot (E a) (D b.succ)=0)
        (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using Kp.pTail a b.succ)
        (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using Lp.pTail a b.succ) b) b
  let J := joinVectors E D
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd RH.pInd ED
  have JW a b : dot (P.W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using H.pW a b)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_right] using RH.pW a b) b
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
    (fun a=>by simpa only [M,opposedSites,Fin.addCases_left] using jA k ik a b)
    (fun a=>by simpa only [M,opposedSites,Fin.addCases_right] using jA l il a b) a
  let Dg := B.D d
  have dA b : Dg≠A b := Fin.addCases (motive:=fun b=>Dg≠A b)
    (fun b=>by simpa only [Dg,A,activatesOneSites,Fin.addCases_left] using B.da d i b)
    (fun _=>by simpa only [Dg,A,activatesOneSites,Fin.addCases_right] using fun h=>dg₀ (B.di h)) b
  have dM b : Dg≠M b := Fin.addCases (motive:=fun b=>Dg≠M b)
    (fun b=>by simpa only [Dg,M,opposedSites,Fin.addCases_left] using B.da d k b)
    (fun b=>by simpa only [Dg,M,opposedSites,Fin.addCases_right] using B.da d l b) b
  have eg a : dot (E a) (v Dg)=0 :=
    Fin.addCases (motive:=fun a=>dot (E a) (v Dg)=0)
      (fun a=>by simpa only [Dg,E,activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
      (fun _=>by simpa only [Dg,E,activatesOneProbes,joinVectors,Fin.addCases_right] using gg) a
  have dg a : dot (D a) (v Dg)=0 := Fin.cases (motive:=fun a=>dot (D a) (v Dg)=0) lg
    (fun a=>Fin.addCases (motive:=fun a=>dot (D a.succ) (v Dg)=0)
      (fun a=>by simpa only [D,Dg,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed k a.succ d)
      (fun a=>by simpa only [D,Dg,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed l a.succ d) a) a
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have gW a : dot (P.W0 a) (v Dg)=0 := geo.2.1 _ (B.dm d) _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm d)) a
  let T := fun a : Fin (B.k m₀)=>v (B.A m₀ a.succ)
  let V := joinVectors J T
  obtain ⟨Mp⟩ := B.low_one_guard_initial_activation i m₀ (Ne.symm mi) g P iz u up ab K0 sp y yl
  let tailGeom z := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k z)=>⟨z,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have TW a b : dot (P.W0 a) (T b)=0 :=
    geo.2.1 _ (B.am m₀ b.succ) _ _ (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am m₀ b.succ)) a
  have TY a b : dot (T a) (y b)=0 := by
    simpa only [T,Fin.addCases_right] using (tailGeom m₀).2.1 a (Fin.natAdd B.q b)
  have TC a b : dot (T a) (P.cov b).pk.val=0 := by
    simpa only [T,Fin.addCases_left] using (tailGeom m₀).2.1 a (Fin.castAdd f b)
  have Dt a b : dot (D a) (T b)=0 :=
    Fin.cases (motive:=fun a=>dot (D a) (T b)=0) ((dot_comm _ _).trans (TC b l))
      (fun a=>Fin.addCases (motive:=fun a=>dot (D a.succ) (T b)=0)
        (fun a=>by simpa only [D,T,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao k m₀ (Ne.symm mk) a.succ b.succ)
        (fun a=>by simpa only [D,T,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao l m₀ (Ne.symm ml) a.succ b.succ) a) a
  have JT a b : dot (J a) (T b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (T b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left,T] using Mp.pTail a b.succ)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Dt a b) a
  have VI : CoordinateIndependent V :=
    AwgnFieldProjection.independent_orthogonal_join _ _ Ji (B.tail_independent m₀) JT
  have VW a b : dot (P.W0 a) (V b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (V b)=0)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_left] using JW a b)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_right] using TW a b) b
  have ax b : dot (T b) X'.val=0 :=
    X'.orthogonalPositiveCore (B.A m₀) (B.am m₀) (B.az m₀) (jA m₀ (Ne.symm mi))
      (B.l m₀) (B.lp m₀) (B.lz m₀) b.succ
  have az b : dot (T b) Y.val=0 :=
    Y.orthogonalPositiveCore (B.A m₀) (B.am m₀) (B.az m₀) (jM m₀ mk ml)
      (B.l m₀) (B.lp m₀) (B.lz m₀) b.succ
  have Jc a : dot (J a) (P.cov m₀).pk.val=0 := Fin.addCases (motive:=fun a=>dot (J a) (P.cov m₀).pk.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using Mp.pJ a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using RH.pOther a m₀ mk ml) a
  have ext (x : Fin (n+7)→R) (jx : ∀ a,dot (J a) x=0) (tx : ∀ a,dot (T a) x=0) a : dot (V a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (V a) x=0)
      (fun a=>by simpa only [V,joinVectors,Fin.addCases_left] using jx a)
      (fun a=>by simpa only [V,joinVectors,Fin.addCases_right] using tx a) a
  have gn a : dot (J a) (v Dg)=0 := Fin.addCases (motive:=fun a=>dot (J a) (v Dg)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using eg a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using dg a) a
  have di : CoordinateIndependent (fun _ : Fin 1=>v Dg) :=
    independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd (fun _=>d) (fun _ _ _=>Subsingleton.elim _ _)
  have dn : ∃ a,v Dg a≠0 := by
    apply Classical.byContradiction
    intro no
    have zz a : v Dg a=0 := Classical.byContradiction (fun h=>no ⟨a,h⟩)
    have e := di (fun _=>1) (fun a=>by
      change AwgnFieldProjection.finSum (fun _ : Fin 1=>(1:R)*v Dg a)=0
      simp only [zz a,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]) 0
    grind only
  have gp : 0<dot (v Dg) (v Dg) := by
    obtain ⟨a,an⟩ := dn
    have nn := AwgnFieldProjection.dot_self_nonneg (v Dg)
    apply Classical.byContradiction
    intro no
    exact an (AwgnFieldProjection.dot_self_eq_zero (v Dg) (by grind only) a)
  let N₀ := joinVectors P.W0 V
  have N₀i := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 VI VW
  have len : n+6=n+(((B.k i+1)+(B.k k+B.k l+1))+B.k m₀) := by omega
  let N := fun a : Fin (n+6)=>N₀ (Fin.cast len a)
  have ni := independent_rows_cast len N₀ N₀i
  have nor x (w : ∀ a,dot (P.W0 a) x=0) (v : ∀ a,dot (V a) x=0) a : dot (N a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (N₀ a) x=0)
      (fun a=>by simpa only [N₀,joinVectors,Fin.addCases_left] using w a)
      (fun a=>by simpa only [N₀,joinVectors,Fin.addCases_right] using v a) (Fin.cast len a)
  rcases aligned_two_history_cover_guard_line_seven La Ra time δ ds X' Y H.mem RH.mem
    ma (B.A m₀) (B.am m₀) (jA m₀ (Ne.symm mi)) (jM m₀ mk ml)
    (P.cov m₀).pk B.F B.fm B.fi H.fdis RH.fdis (fun a=>B.fa a m₀) y yl
    Dg (B.dm d) dA dM (B.da d m₀) (B.df d) N ni
    (nor _ X'.orthW (ext _ JX ax)) (nor _ Y.orthW (ext _ JZ az)) (nor _ (P.cov m₀).pk.Wval (ext _ Jc (TC · m₀)))
    (fun a b=>nor _ (fun a=>geo.2.2 _ (B.fm b) _ (yl b) a) (ext _ (JY · b) (TY · b)) a)
    (nor _ gW (ext _ gn (fun a=>B.ed m₀ a.succ d))) dn sp
    (B.dz d ▸ P.iw _ (B.dm d)) (P.iv _ (B.dm d)) with win|⟨a,az',t,tp,rel,ext',fy⟩
  · exact Or.inl win
  · have gy a : dot (v Dg) (y a)=0 := (fy a).1
    rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) a with rfl|rfl|rfl
    · apply Or.inr;apply Or.inl
      have nc t : Ra'.σ t=La.σ t := rfl
      have hrel : X'.val=(fun a=> -(t*v Dg a)) := funext (fun a=>awgn_add_eq_zero_negative _ _ (rel a))
      exact history_guard_opposition_with_retained_history_and_cover_full_span La Ra' nc δ ds X' Y
        Dg (B.dm d) (B.dz d) dA dM H.mem H.inj RH.mem RH.inj ma B.F B.fm B.fi H.fdis RH.fdis
        (fun a=>Ne.symm (B.df d a)) y yl K0 sp P.WL P.iw P.iv t tp az' hrel (by omega) H.pInd H.pW H.pY eg gy gp ED
        (fun b=>(dot_comm _ _).trans (dg b)) RH.pInd RH.pW RH.pY yE (ext' 1 (by decide)).1
        (by
          intro L' η es XX a
          let W := appendReservedOwner A Dg
          have dsj z (zi : i≠z) a b : B.A z a≠W b := Fin.addCases (motive:=fun b=>B.A z a≠W b)
            (fun b=>by simpa only [W,append_reserved_owner_left] using jA z zi a b)
            (fun _=>by simpa only [W,append_reserved_owner_right,Dg] using Ne.symm (B.da d z a)) b
          exact historical_compact_orthogonal_to_opposed_simplex_probes_seven B P L' η es XX k l
            (dsj k ik) (dsj l il) kz lz r rp cd sp a)
        (B.A m₀) (B.am m₀) (jA m₀ (Ne.symm mi)) (jM m₀ mk ml) (fun a=>Ne.symm (B.da d m₀ a))
        (fun a=>B.fa a m₀) (P.cov m₀).pk T Fin.succ (fun _=>rfl)
        (B.az m₀) (B.l m₀) (B.lp m₀) (B.lz m₀) (B.tail_independent m₀) TW TY (TC · m₀)
        (fun a b=>Mp.pTail a b.succ) Dt (fun a=>(dot_comm (v Dg) (T a)).trans (B.ed m₀ a.succ d))
        Mp.pJ (fun a=>RH.pOther a m₀ mk ml) (ext' 2 (by decide)).1
    · apply Or.inr;apply Or.inl
      have nc t : La.σ t=Ra'.σ t := rfl
      let AX : HistoricalCompactOn (La.withExactScheduleSix Ra'.σ nc) P.W0 ω v δ := X'
      have hrel : Y.val=(fun a=> -(t*v Dg a)) := funext (fun a=>awgn_add_eq_zero_negative _ _ (rel a))
      exact history_guard_opposition_with_retained_history_and_cover_full_span Ra' La nc δ ds Y AX
        Dg (B.dm d) (B.dz d) dM dA RH.mem RH.inj H.mem H.inj (fun a b=>Ne.symm (ma b a))
        B.F B.fm B.fi RH.fdis H.fdis (fun a=>Ne.symm (B.df d a)) y yl K0 sp P.WL P.iw P.iv t tp az' hrel
        (by omega) RH.pInd RH.pW RH.pY dg gy gp (fun a b=>(dot_comm _ _).trans (ED b a))
        (fun b=>(dot_comm _ _).trans (eg b)) H.pInd H.pW H.pY (fun b=>by simpa only [AX,xe'] using xD b)
        (ext' 0 (by decide)).1 (by
          intro L' η es XX a
          let W := appendReservedOwner M Dg
          have dsj b c : B.A i b≠W c := Fin.addCases (motive:=fun c=>B.A i b≠W c)
            (fun c=>by simpa only [W,append_reserved_owner_left] using jM i ik il b c)
            (fun _=>by simpa only [W,append_reserved_owner_right,Dg] using Ne.symm (B.da d i b)) c
          have gdW b : B.D g≠W b := Fin.addCases (motive:=fun b=>B.D g≠W b)
            (fun b=>by simpa only [W,append_reserved_owner_left] using gM b)
            (fun _=>by simpa only [W,append_reserved_owner_right,Dg] using fun h=>dg₀ (B.di h.symm)) b
          exact B.mixed_pair_historical_cross P i g iz u up ab L' η es XX dsj gdW sp a)
        (B.A m₀) (B.am m₀) (jM m₀ mk ml) (jA m₀ (Ne.symm mi)) (fun a=>Ne.symm (B.da d m₀ a))
        (fun a=>B.fa a m₀) (P.cov m₀).pk T Fin.succ (fun _=>rfl)
        (B.az m₀) (B.l m₀) (B.lp m₀) (B.lz m₀) (B.tail_independent m₀) TW TY (TC · m₀)
        Dt (fun a b=>Mp.pTail a b.succ) (fun a=>(dot_comm (v Dg) (T a)).trans (B.ed m₀ a.succ d))
        (fun a=>RH.pOther a m₀ mk ml) Mp.pJ (ext' 2 (by decide)).1
    · exact Or.inr (Or.inr ⟨az',t,tp,rel⟩)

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
