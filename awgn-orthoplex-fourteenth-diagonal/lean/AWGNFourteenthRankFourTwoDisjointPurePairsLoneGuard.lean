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
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_two_disjoint_pure_pairs_lone_guard {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k l : Fin B.q) (_ij : i≠j) (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) (kl : k≠l) (d : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (H : FourteenthOpposedInitialBlendSevenResidual B i j P y)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : (B.k i+B.k j)+(B.k k+B.k l)=4)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn (H.stageAfter sp 0) P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*(P.cov j).pk.val a=0)
    (kz : (P.cov k).pk.weight=0) (lz : (P.cov l).pk.weight=0) (r : R) (rp : 0<r)
    (cd : ∀ a,(P.cov k).pk.val a+r*(P.cov l).pk.val a=0)
    (qg : dot (P.cov j).pk.val (v (B.D d))=0)
    (lg : dot (P.cov l).pk.val (v (B.D d))=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨ Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  obtain ⟨RH⟩ := B.pair_opposed_initial_blend k l kl P kz lz r rp cd K0 sp y yl
  let L := H.stageAfter sp 0
  let Q := RH.stageAfter sp 0
  have off t : Q.σ t=t+RH.J := rfl
  obtain ⟨La,Ra,time,Xa,xe,_⟩ := align_historical_offset_activation L Q RH.J off σ ss X
  let Ra' := Ra.withExactScheduleSix La.σ time
  obtain ⟨δ,ds,⟨Y⟩⟩ := Ra'.compactOn_some P.WL RH.mem RH.inj sp ω v P.iw P.iv
  let X' := Xa.along δ ds
  have xe' : X'.val=X.val := xe
  let A := B.opposedSites i j
  let M := B.opposedSites k l
  let E := B.opposedProbes i j (P.cov j).pk.val
  let D := B.opposedProbes k l (P.cov l).pk.val
  have jM z (zk : z≠k) (zl : z≠l) a b : B.A z a≠M b :=
    Fin.addCases (motive:=fun b=>B.A z a≠M b)
      (fun b=>by simpa only [M,opposedSites,Fin.addCases_left] using B.dis z k zk a b)
      (fun b=>by simpa only [M,opposedSites,Fin.addCases_right] using B.dis z l zl a b) b
  have jA z (zi : z≠i) (zj : z≠j) a b : B.A z a≠A b :=
    Fin.addCases (motive:=fun b=>B.A z a≠A b)
      (fun b=>by simpa only [A,opposedSites,Fin.addCases_left] using B.dis z i zi a b)
      (fun b=>by simpa only [A,opposedSites,Fin.addCases_right] using B.dis z j zj a b) b
  have xD := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P L σ ss X k l
    (jA k (Ne.symm ik) (Ne.symm jk)) (jA l (Ne.symm il) (Ne.symm jl)) kz lz r rp cd sp
  have yE := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P Ra' δ ds Y i j
    (jM i ik il) (jM j jk jl) iz jz u up ab sp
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
    Fin.cases (motive:=fun b=>dot (E a) (D b)=0) (H.pOther a l (Ne.symm il) (Ne.symm jl))
      (fun b=>Fin.addCases (motive:=fun b=>dot (E a) (D b.succ)=0)
        (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using Eo k ik jk a b)
        (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using Eo l il jl a b) b) b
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
    (fun a=>by simpa only [M,opposedSites,Fin.addCases_left] using jA k (Ne.symm ik) (Ne.symm jk) a b)
    (fun a=>by simpa only [M,opposedSites,Fin.addCases_right] using jA l (Ne.symm il) (Ne.symm jl) a b) a
  let Dg := B.D d
  have dA b : Dg≠A b := Fin.addCases (motive:=fun b=>Dg≠A b)
    (fun b=>by simpa only [Dg,A,opposedSites,Fin.addCases_left] using B.da d i b)
    (fun b=>by simpa only [Dg,A,opposedSites,Fin.addCases_right] using B.da d j b) b
  have dM b : Dg≠M b := Fin.addCases (motive:=fun b=>Dg≠M b)
    (fun b=>by simpa only [Dg,M,opposedSites,Fin.addCases_left] using B.da d k b)
    (fun b=>by simpa only [Dg,M,opposedSites,Fin.addCases_right] using B.da d l b) b
  have eg a : dot (E a) (v Dg)=0 := Fin.cases (motive:=fun a=>dot (E a) (v Dg)=0) qg
    (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (v Dg)=0)
      (fun a=>by simpa only [E,Dg,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
      (fun a=>by simpa only [E,Dg,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ d) a) a
  have dg a : dot (D a) (v Dg)=0 := Fin.cases (motive:=fun a=>dot (D a) (v Dg)=0) lg
    (fun a=>Fin.addCases (motive:=fun a=>dot (D a.succ) (v Dg)=0)
      (fun a=>by simpa only [D,Dg,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed k a.succ d)
      (fun a=>by simpa only [D,Dg,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed l a.succ d) a) a
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have gW a : dot (P.W0 a) (v Dg)=0 := geo.2.1 _ (B.dm d) _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm d)) a
  let WJ := joinVectors P.W0 J
  have WI := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 Ji JW
  have len : n+6=n+((B.k i+B.k j+1)+(B.k k+B.k l+1)) := by omega
  let N := fun a : Fin (n+6)=>WJ (Fin.cast len a)
  have ni := independent_rows_cast len WJ WI
  have norm z (w : ∀ a,dot (P.W0 a) z=0) (j : ∀ a,dot (J a) z=0) a : dot (N a) z=0 :=
    Fin.addCases (motive:=fun a=>dot (WJ a) z=0)
      (fun a=>by simpa only [WJ,joinVectors,Fin.addCases_left] using w a)
      (fun a=>by simpa only [WJ,joinVectors,Fin.addCases_right] using j a) (Fin.cast len a)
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
  rcases aligned_two_histories_one_guard_line La Ra time δ ds X' Y Dg (B.dm d)
    H.mem RH.mem (fun a b=>Ne.symm (ma b a)) dA dM sp B.F B.fm B.fi H.fdis RH.fdis (B.df d) y yl N ni
    (norm _ X'.orthW JX) (norm _ Y.orthW JZ) (norm _ gW gn)
    (fun a=>norm _ (fun b=>geo.2.2 _ (B.fm a) _ (yl a) b) (JY · a))
    (B.dz d ▸ P.iw _ (B.dm d)) (P.iv _ (B.dm d)) dn with win|⟨a,az,t,tp,rel,ext,fy⟩
  · exact Or.inl win
  · apply Or.inr
    have gy a : dot (v Dg) (y a)=0 := (fy a).1
    rcases (by decide : ∀ a : Fin 2,a=0∨a=1) a with h0|h1
    · subst a
      let Ra' := Ra.withExactScheduleSix La.σ time
      have nc t : Ra'.σ t=La.σ t := rfl
      have hrel : X'.val=(fun a=> -(t*v Dg a)) := funext (fun a=>awgn_add_eq_zero_negative _ _ (rel a))
      exact history_guard_opposition_with_retained_history_full_span La Ra' nc δ ds X' Y
        Dg (B.dm d) (B.dz d) dA dM H.mem H.inj RH.mem RH.inj (by omega) ma
        B.F B.fm B.fi H.fdis RH.fdis (fun i=>Ne.symm (B.df d i)) y yl K0 sp P.WL P.iw P.iv
        t tp az hrel (by omega) H.pInd H.pW H.pY eg gy gp ED (fun b=>(dot_comm _ _).trans (dg b))
        RH.pInd RH.pW RH.pY yE (ext 1 (by decide)).1 (by
          intro L' η es XX a
          let W := appendReservedOwner A Dg
          have dsj z (zi : z≠i) (zj : z≠j) a b : B.A z a≠W b := Fin.addCases (motive:=fun b=>B.A z a≠W b)
            (fun b=>by simpa only [W,append_reserved_owner_left] using jA z zi zj a b)
            (fun _=>by simpa only [W,append_reserved_owner_right,Dg] using Ne.symm (B.da d z a)) b
          exact historical_compact_orthogonal_to_opposed_simplex_probes_seven B P L' η es XX k l
            (dsj k (Ne.symm ik) (Ne.symm jk)) (dsj l (Ne.symm il) (Ne.symm jl)) kz lz r rp cd sp a)
    · subst a
      have nc t : La.σ t=Ra'.σ t := rfl
      let AX : HistoricalCompactOn (La.withExactScheduleSix Ra'.σ nc) P.W0 ω v δ := X'
      have hrel : Y.val=(fun a=> -(t*v Dg a)) := funext (fun a=>awgn_add_eq_zero_negative _ _ (rel a))
      exact history_guard_opposition_with_retained_history_full_span Ra' La nc δ ds Y AX
        Dg (B.dm d) (B.dz d) dM dA RH.mem RH.inj H.mem H.inj (by omega) (fun a b=>Ne.symm (ma b a))
        B.F B.fm B.fi RH.fdis H.fdis (fun i=>Ne.symm (B.df d i)) y yl K0 sp P.WL P.iw P.iv
        t tp az hrel (by omega) RH.pInd RH.pW RH.pY dg gy gp
        (fun a b=>(dot_comm _ _).trans (ED b a)) (fun b=>(dot_comm _ _).trans (eg b))
        H.pInd H.pW H.pY (fun b=>by simpa only [AX,xe'] using xD b) (ext 0 (by decide)).1 (by
          intro L' η es XX a
          let W := appendReservedOwner M Dg
          have dsj z (zk : z≠k) (zl : z≠l) a b : B.A z a≠W b := Fin.addCases (motive:=fun b=>B.A z a≠W b)
            (fun b=>by simpa only [W,append_reserved_owner_left] using jM z zk zl a b)
            (fun _=>by simpa only [W,append_reserved_owner_right,Dg] using Ne.symm (B.da d z a)) b
          exact historical_compact_orthogonal_to_opposed_simplex_probes_seven B P L' η es XX i j
            (dsj i ik il) (dsj j jk jl) iz jz u up ab sp a)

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
