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
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_mixed_then_pure_retained_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k l m₀ : Fin B.q) (ik : i≠k) (il : i≠l) (kl : k≠l) (d : Fin B.b)
    (mi : m₀≠i) (mk : m₀≠k) (ml : m₀≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (H : LowOneGuardInitialActivationSevenResidual B i j d P y)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : (B.k i+(B.k k+B.k l))+B.k m₀=4)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0)
    (kz : (P.cov k).pk.weight=0) (lz : (P.cov l).pk.weight=0) (r : R) (rp : 0<r)
    (cd : ∀ a,(P.cov k).pk.val a+r*(P.cov l).pk.val a=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  classical
  obtain ⟨RH⟩ := B.pair_opposed_initial_blend k l kl P kz lz r rp cd K0 sp y yl
  classical
  let stage (z : Fin B.q) (zi : z≠i) := Classical.choice
    (B.low_one_guard_initial_activation i z (Ne.symm zi) d P iz u up ab K0 sp y yl)
  let L := H.stage
  let Q := RH.stageAfter sp 0
  have off t : Q.σ t=t+RH.J := rfl
  obtain ⟨La,Ra,time,Xa,xe,_⟩ := align_historical_offset_activation L Q RH.J off σ ss X
  let Ra' := Ra.withExactScheduleSix La.σ time
  obtain ⟨δ,ds,⟨Y⟩⟩ := Ra'.compactOn_some P.WL RH.mem RH.inj sp ω v P.iw P.iv
  let X' := Xa.along δ ds
  have xe' : X'.val=X.val := xe
  let A := B.activatesOneSites i d
  let M := B.opposedSites k l
  let E := B.activatesOneProbes i d
  let D := B.opposedProbes k l (P.cov l).pk.val
  have jM z (zk : z≠k) (zl : z≠l) a b : B.A z a≠M b :=
    Fin.addCases (motive:=fun b=>B.A z a≠M b)
      (fun b=>by simpa only [M,opposedSites,Fin.addCases_left] using B.dis z k zk a b)
      (fun b=>by simpa only [M,opposedSites,Fin.addCases_right] using B.dis z l zl a b) b
  have jA z (zi : z≠i) := (stage z zi).jdis
  have xD := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P L σ ss X k l
    (jA k (Ne.symm ik)) (jA l (Ne.symm il)) kz lz r rp cd sp
  have dM b : B.D d≠M b := Fin.addCases (motive:=fun b=>B.D d≠M b)
    (fun b=>by simpa only [M,opposedSites,Fin.addCases_left] using B.da d k b)
    (fun b=>by simpa only [M,opposedSites,Fin.addCases_right] using B.da d l b) b
  let τ := fun t=>Ra'.σ (δ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences Ra'.σ δ Ra'.ss ds
  have cancel : (P.cov i).pk.val=(fun a=> -(u*v (B.D d) a)) :=
    funext (fun a=>awgn_add_eq_zero_negative _ _ (ab a))
  let S0 := (HistoricalGuardSponsor.ofCover (P.cov i).pk (B.am i) sp (v (B.D d)) u up iz cancel).along τ ts
  have dz := Y.noReturnFromSponsor sp (v (B.D d)) S0 (jM i ik il) (Y.polar _ (B.dm d) dM (B.dz d))
  have cI := Y.orthogonalPositiveCore (B.A i) (B.am i) (B.az i) (jM i ik il) (B.l i) (B.lp i) (B.lz i)
  have yE a : dot (E a) Y.val=0 := Fin.addCases (motive:=fun a=>dot (E a) Y.val=0)
    (fun a=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_left] using cI a.succ)
    (fun _=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_right] using dz) a
  have tailGeom z := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k z)=>⟨z,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have ED a b : dot (E a) (D b)=0 :=
    Fin.cases (motive:=fun b=>dot (E a) (D b)=0) ((stage l (Ne.symm il)).pJ a)
      (fun b=>Fin.addCases (motive:=fun b=>dot (E a) (D b.succ)=0)
        (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left]
          using (stage k (Ne.symm ik)).pTail a b.succ)
        (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right]
          using (stage l (Ne.symm il)).pTail a b.succ) b) b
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
    (fun a=>by simpa only [M,opposedSites,Fin.addCases_left] using jA k (Ne.symm ik) a b)
    (fun a=>by simpa only [M,opposedSites,Fin.addCases_right] using jA l (Ne.symm il) a b) a
  let T := fun a : Fin (B.k m₀)=>v (B.A m₀ a.succ)
  let V := joinVectors J T
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have TW a b : dot (P.W0 a) (T b)=0 :=
    geo.2.1 _ (B.am m₀ b.succ) _ _ (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am m₀ b.succ)) a
  have TY a b : dot (T a) (y b)=0 := by
    simpa only [T,Fin.addCases_right] using (tailGeom m₀).2.1 a (Fin.natAdd B.q b)
  have TC a b : dot (T a) (P.cov b).pk.val=0 := by
    simpa only [T,Fin.addCases_left] using (tailGeom m₀).2.1 a (Fin.castAdd f b)
  have JT a b : dot (J a) (T b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (T b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left,T] using (stage m₀ mi).pTail a b.succ)
    (fun a=>by
      simp only [J,joinVectors,Fin.addCases_right]
      exact Fin.cases (motive:=fun a=>dot (D a) (T b)=0) ((dot_comm _ _).trans (TC b l))
        (fun a=>Fin.addCases (motive:=fun a=>dot (D a.succ) (T b)=0)
          (fun a=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left,T]
            using B.ao k m₀ (Ne.symm mk) a.succ b.succ)
          (fun a=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right,T]
            using B.ao l m₀ (Ne.symm ml) a.succ b.succ) a) a) a
  have VI : CoordinateIndependent V :=
    AwgnFieldProjection.independent_orthogonal_join _ _ Ji (B.tail_independent m₀) JT
  have VW a b : dot (P.W0 a) (V b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (V b)=0)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_left] using JW a b)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_right] using TW a b) b
  have ax b : dot (T b) X'.val=0 :=
    X'.orthogonalPositiveCore (B.A m₀) (B.am m₀) (B.az m₀) (jA m₀ mi)
      (B.l m₀) (B.lp m₀) (B.lz m₀) b.succ
  have az b : dot (T b) Y.val=0 :=
    Y.orthogonalPositiveCore (B.A m₀) (B.am m₀) (B.az m₀) (jM m₀ mk ml)
      (B.l m₀) (B.lp m₀) (B.lz m₀) b.succ
  have Jc a : dot (J a) (P.cov m₀).pk.val=0 := Fin.addCases (motive:=fun a=>dot (J a) (P.cov m₀).pk.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using (stage m₀ mi).pJ a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using RH.pOther a m₀ mk ml) a
  have ext (x : Fin (n+7)→R) (jx : ∀ a,dot (J a) x=0) (tx : ∀ a,dot (T a) x=0) a : dot (V a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (V a) x=0)
      (fun a=>by simpa only [V,joinVectors,Fin.addCases_left] using jx a)
      (fun a=>by simpa only [V,joinVectors,Fin.addCases_right] using tx a) a
  let M' := joinVectors P.W0 V
  have Mi' : CoordinateIndependent M' := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 VI VW
  have len : n+6 = n+(((B.k i+1)+(B.k k+B.k l+1))+B.k m₀) := by omega
  let N := fun a : Fin (n+6)=>M' (Fin.cast len a)
  have ni : CoordinateIndependent N := independent_rows_cast len M' Mi'
  have nor x (w : ∀ a,dot (P.W0 a) x=0) (v : ∀ a,dot (V a) x=0) a : dot (N a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (M' a) x=0)
      (fun a=>by simpa only [M',joinVectors,Fin.addCases_left] using w a)
      (fun a=>by simpa only [M',joinVectors,Fin.addCases_right] using v a) (Fin.cast len a)
  -- The sum of successor arities is definitionally a successor in the last summand.
  rcases aligned_two_histories_one_cover_line La Ra time δ ds X' Y (P.cov m₀).pk
    H.mem RH.mem (B.am m₀) (fun a b=>Ne.symm (ma b a))
    (fun a b=>Ne.symm (jA m₀ mi b a)) (fun a b=>Ne.symm (jM m₀ mk ml b a))
    sp B.F B.fm B.fi H.fdis RH.fdis (fun a=>B.fa a m₀) y yl N ni
    (nor _ X'.orthW (ext _ JX ax)) (nor _ Y.orthW (ext _ JZ az))
    (nor _ (P.cov m₀).pk.Wval (ext _ Jc (TC · m₀)))
    (fun a=>nor _ (fun b=>geo.2.2 _ (B.fm a) _ (yl a) b) (ext _ (JY · a) (TY · a))) with win|circ
  · exact Or.inl win
  · let C : Fin 3→Fin (n+7)→R := Fin.cases X'.val (Fin.cases Y.val (fun _ : Fin 1=>(P.cov m₀).pk.val))
    let g : Fin 3→R := Fin.cases X'.weight (Fin.cases Y.weight (fun _ : Fin 1=>(P.cov m₀).pk.weight))
    have extra : ∃ a b : Fin 3,a≠b ∧ CompactPlaneOpposedExterior C g y a b := circ
    rcases three_plane_opposed_exterior_orient extra with h|h|h
    · obtain ⟨xz,yz,u0,up0,rel,ex,fy⟩ := h
      have anti : X'.val=(fun a=> -(u0*Y.val a)) := funext (fun a=>awgn_add_eq_zero_negative _ _ (rel a))
      exact Or.inr (Or.inl (aligned_two_history_exact_opposition_retained_full_span La Ra time δ ds X' Y
        (by omega) (by omega) H.mem RH.mem H.inj RH.inj ma (B.A m₀) (B.am m₀) (jA m₀ mi) (jM m₀ mk ml)
        (B.az m₀) (B.l m₀) (B.lp m₀) (B.lz m₀) (P.cov m₀).pk
        B.F B.fm B.fi H.fdis RH.fdis (B.fa · m₀) y yl (by omega) Ji JW JZ JY
        (fun a=>(fy a).2) xz yz u0 up0 anti JT (fun a=>(dot_comm _ _).trans (az a)) Jc
        (ex 2 (by decide) (by decide)).2 (B.tail_independent m₀) TW TY (TC · m₀) P.WL sp P.iw P.iv))
    · obtain ⟨xz,pz,u0,up0,rel,ex,fy⟩ := h
      have anti : X'.val=(fun a=> -(u0*(P.cov m₀).pk.val a)) := funext (fun a=>awgn_add_eq_zero_negative _ _ (rel a))
      have nc t : Ra'.σ t=La.σ t := rfl
      exact Or.inr (Or.inr (history_cover_opposition_with_retained_history_full_span La Ra' nc δ ds X' Y
        (B.A m₀) (P.cov m₀).pk
        (Classical.choice ((P.cov m₀).centered P.WL P.frame (B.am m₀) pz (B.lp m₀) (B.lm m₀) (B.lz m₀)
          (fun u t=>P.iv _ (B.am m₀ u) t)))
        H.mem H.inj RH.mem RH.inj (by omega) (B.am m₀) (B.ai m₀)
        ma (fun a b=>Ne.symm (jM m₀ mk ml b a)) (fun a b=>Ne.symm (jA m₀ mi b a))
        B.F B.fm B.fi H.fdis RH.fdis (fun a=>B.fa a m₀) y yl K0 sp P.WL P.iw P.iv
        u0 up0 xz pz anti (by omega) H.pInd H.pW H.pY (B.tail_independent m₀) TW TY
        (fun a b=>(stage m₀ mi).pTail a b.succ) (stage m₀ mi).pJ (TC · m₀) (fun a=>(fy a).2)
        ED
        (fun a b=>(dot_comm _ _).trans (Fin.cases (motive:=fun b=>dot (D b) (T a)=0)
          ((dot_comm _ _).trans (TC a l))
          (fun b=>Fin.addCases (motive:=fun b=>dot (D b.succ) (T a)=0)
            (fun b=>by simpa only [D,T,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left]
              using B.ao k m₀ (Ne.symm mk) b.succ a.succ)
            (fun b=>by simpa only [D,T,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right]
              using B.ao l m₀ (Ne.symm ml) b.succ a.succ) b) b))
        (fun b=>(dot_comm _ _).trans (RH.pOther b m₀ mk ml)) RH.pInd RH.pW RH.pY
        yE az (ex 1 (by decide) (by decide)).2 (by
          intro L' η es XX a
          let N := entryJoin3 A (B.A m₀) (fun b : Fin 0=>Fin.elim0 b)
          have apart z (zd : z≠i) (zr : z≠m₀) a b : B.A z a≠N b :=
            Fin.addCases (motive:=fun b=>B.A z a≠N b)
              (fun b=>Fin.addCases (motive:=fun b=>B.A z a≠N (Fin.castAdd 0 b))
                (fun b=>by simpa only [N,entryJoin3_left] using jA z zd a b)
                (fun b=>by simpa only [N,entryJoin3_middle] using B.dis z m₀ zr a b) b)
              (fun b=>Fin.elim0 b) b
          exact historical_compact_orthogonal_to_opposed_simplex_probes_seven B P L' η es XX k l
            (apart k (Ne.symm ik) (Ne.symm mk)) (apart l (Ne.symm il) (Ne.symm ml)) kz lz r rp cd sp a)))

    · obtain ⟨yz,pz,u0,up0,rel,ex,fy⟩ := h
      have anti : Y.val=(fun a=> -(u0*(P.cov m₀).pk.val a)) := funext (fun a=>awgn_add_eq_zero_negative _ _ (rel a))
      have nc t : La.σ t=Ra'.σ t := rfl
      let AX : HistoricalCompactOn (La.withExactScheduleSix Ra'.σ nc) P.W0 ω v δ := X'
      exact Or.inr (Or.inr (history_cover_opposition_with_retained_history_full_span Ra' La nc δ ds Y AX
        (B.A m₀) (P.cov m₀).pk
        (Classical.choice ((P.cov m₀).centered P.WL P.frame (B.am m₀) pz (B.lp m₀) (B.lm m₀) (B.lz m₀)
          (fun u t=>P.iv _ (B.am m₀ u) t)))
        RH.mem RH.inj H.mem H.inj (by omega) (B.am m₀) (B.ai m₀)
        (fun a b=>Ne.symm (ma b a)) (fun a b=>Ne.symm (jA m₀ mi b a)) (fun a b=>Ne.symm (jM m₀ mk ml b a))
        B.F B.fm B.fi RH.fdis H.fdis (fun a=>B.fa a m₀) y yl K0 sp P.WL P.iw P.iv
        u0 up0 yz pz anti (by omega) RH.pInd RH.pW RH.pY (B.tail_independent m₀) TW TY
        (fun a b=>Fin.cases (motive:=fun a=>dot (D a) (T b)=0)
          ((dot_comm _ _).trans (TC b l))
          (fun a=>Fin.addCases (motive:=fun a=>dot (D a.succ) (T b)=0)
            (fun a=>by simpa only [D,T,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left]
              using B.ao k m₀ (Ne.symm mk) a.succ b.succ)
            (fun a=>by simpa only [D,T,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right]
              using B.ao l m₀ (Ne.symm ml) a.succ b.succ) a) a) (fun a=>RH.pOther a m₀ mk ml) (TC · m₀) (fun a=>(fy a).2)
        (fun a b=>(dot_comm _ _).trans (ED b a)) (fun a b=>(dot_comm _ _).trans ((stage m₀ mi).pTail b a.succ))
        (fun b=>(dot_comm _ _).trans ((stage m₀ mi).pJ b)) H.pInd H.pW H.pY
        (fun b=>by simpa only [AX,xe'] using xD b) ax (ex 0 (by decide) (by decide)).2 (by
          intro L' η es XX a
          let N := entryJoin3 M (B.A m₀) (fun b : Fin 0=>Fin.elim0 b)
          have sep D' (dm : ∀ a,D'≠M a) (dr : ∀ a,D'≠B.A m₀ a) b : D'≠N b :=
            Fin.addCases (motive:=fun b=>D'≠N b)
              (fun b=>Fin.addCases (motive:=fun b=>D'≠N (Fin.castAdd 0 b))
                (fun b=>by simpa only [N,entryJoin3_left] using dm b)
                (fun b=>by simpa only [N,entryJoin3_middle] using dr b) b)
              (fun b=>Fin.elim0 b) b
          exact historical_compact_orthogonal_opposed_guardSevenResidual B P N
            (joinVectors (Fin.cases (P.cov m₀).pk.val (joinVectors D T)) (fun b : Fin 0=>v (Fin.elim0 b)))
            L' η es XX i d
            (fun b=>sep _ (jM i ik il b) (B.dis i m₀ (Ne.symm mi) b))
            (sep _ dM (B.da d m₀)) iz u up ab sp a)))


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
