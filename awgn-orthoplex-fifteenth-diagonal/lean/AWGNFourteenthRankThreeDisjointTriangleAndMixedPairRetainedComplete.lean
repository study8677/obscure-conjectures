import AWGNFourteenthSelectedGuardsHistoricalCross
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
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_disjoint_triangle_and_mixed_pair_retained_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i k m₀ : Fin B.q) (ik : i≠k) (Gg : Fin 2→Fin B.b) (Ggi : Function.Injective Gg) (g : Fin B.b) (dg : ∀ a,Gg a≠g)
    (mi : m₀≠i) (mk : m₀≠k)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : (B.k i+B.k k)+B.k m₀=3)
    (iz : (P.cov i).pk.weight=0) (u : Fin 2→R) (up : ∀ a,0<u a)
    (ab : (P.cov i).pk.val=(fun a=> -(AwgnFieldProjection.coordinates (fun t=>v (B.D (Gg t))) u a)))
    (Gk : ∀ a,dot (v (B.D (Gg a))) (P.cov k).pk.val=0)
    (Gm : ∀ a,dot (v (B.D (Gg a))) (P.cov m₀).pk.val=0)
    (Gy : ∀ a b,dot (v (B.D (Gg a))) (y b)=0)
    (Gg0 : ∀ a,dot (v (B.D (Gg a))) (v (B.D g))=0)
    (kz : (P.cov k).pk.weight=0) (r : R) (rp : 0<r)
    (cd : ∀ a,(P.cov k).pk.val a+r*v (B.D g) a=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  classical
  obtain ⟨H⟩ := B.low_some_guards_initial_activation i k ik Gg Ggi P iz u up ab Gk K0 sp y yl Gy
  obtain ⟨Ip⟩ := B.low_some_guards_initial_activation i m₀ (Ne.symm mi) Gg Ggi P iz u up ab Gm K0 sp y yl Gy
  obtain ⟨Kp⟩ := B.low_one_guard_initial_activation k m₀ (Ne.symm mk) g P kz r rp cd K0 sp y yl
  let L := H.stage
  let Ps := P.rebase L.σ L.ss
  have sp' t : 0<s (L.σ t) := sp _
  have yl' a b : RealConverges (fun t=>Z (L.σ t) (B.F a) b) (y a b) :=
    limit_along_strict_steps _ _ (yl a b) L.σ L.ss
  obtain ⟨RH⟩ := B.low_one_guard_initial_activation k i (Ne.symm ik) g Ps kz r rp cd K0 sp' y yl'
  let U := RH.stage
  let La := L.alongSixResidual U.σ U.ss
  let Ra := U.unbaseSixResidual (fr:=P.frame) L.σ L.ss
  have time t : Ra.σ t=La.σ t := rfl
  let Ra' := Ra.withExactScheduleSix La.σ time
  obtain ⟨δ,ds,⟨X'⟩,⟨Y⟩⟩ := two_histories_compact_on_common_tail La Ra' P.WL
    H.mem H.inj RH.mem RH.inj sp ω v P.iw P.iv
  let A := B.activatesSomeSites i Gg
  let M := B.activatesOneSites k g
  let E := B.activatesSomeProbes i Gg
  let D := B.activatesOneProbes k g
  have jM z (zk : z≠k) a b : B.A z a≠M b :=
    Fin.addCases (motive:=fun b=>B.A z a≠M b)
      (fun b=>by simpa only [M,activatesOneSites,Fin.addCases_left] using B.dis z k zk a b)
      (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using Ne.symm (B.da g z a)) b
  have jA z (zi : z≠i) a b : B.A z a≠A b :=
    Fin.addCases (motive:=fun b=>B.A z a≠A b)
      (fun b=>by simpa only [A,activatesSomeSites,Fin.addCases_left] using B.dis z i zi a b)
      (fun g=>by simpa only [A,activatesSomeSites,Fin.addCases_right] using Ne.symm (B.da (Gg g) z a)) b
  have dM g' b : B.D (Gg g')≠M b := Fin.addCases (motive:=fun b=>B.D (Gg g')≠M b)
    (fun b=>by simpa only [M,activatesOneSites,Fin.addCases_left] using B.da (Gg g') k b)
    (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using fun h=>dg g' (B.di h)) b
  have gA := H.ddis g dg
  have dis a b : A a≠M b :=
    Fin.addCases (motive:=fun b=>A a≠M b)
      (fun b=>by simpa only [M,activatesOneSites,Fin.addCases_left] using Ne.symm (jA k (Ne.symm ik) b a))
      (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using Ne.symm (gA a)) b
  have ED a b : dot (E a) (D b)=0 :=
    Fin.addCases (motive:=fun b=>dot (E a) (D b)=0)
      (fun b=>by simpa only [D,activatesOneProbes,joinVectors,Fin.addCases_left] using H.pTail a b.succ)
      (fun _=>by simpa only [D,activatesOneProbes,joinVectors,Fin.addCases_right] using H.pD g dg a Gg0) b
  have xD := B.mixed_pair_historical_cross P k g kz r rp cd La δ ds X' (jA k (Ne.symm ik)) gA sp
  have yE := B.selected_guards_historical_cross i Gg P iz u up ab Ra' δ ds Y (jM i ik) dM sp
  have tailGeom z := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k z)=>⟨z,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  let J := joinVectors E D
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd RH.pInd ED
  have JW a b : dot (P.W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using H.pW a b)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_right] using (show dot (P.W0 a) (D b)=0 from RH.pW a b)) b
  have JY a b : dot (J a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (y b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using H.pY a b)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using RH.pY a b) a
  have JX a : dot (J a) X'.val=0 := Fin.addCases (motive:=fun a=>dot (J a) X'.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using X'.orthE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using xD a) a
  have JZ a : dot (J a) Y.val=0 := Fin.addCases (motive:=fun a=>dot (J a) Y.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using yE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Y.orthE a) a
  have ma a b : M a≠A b := Ne.symm (dis b a)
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
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left,T] using Ip.pTail a b.succ)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right,T] using Kp.pTail a b.succ) a
  have VI : CoordinateIndependent V :=
    AwgnFieldProjection.independent_orthogonal_join _ _ Ji (B.tail_independent m₀) JT
  have VW a b : dot (P.W0 a) (V b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (V b)=0)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_left] using JW a b)
    (fun b=>by simpa only [V,joinVectors,Fin.addCases_right] using TW a b) b
  have ax b : dot (T b) X'.val=0 :=
    X'.orthogonalPositiveCore (B.A m₀) (B.am m₀) (B.az m₀) (jA m₀ mi)
      (B.l m₀) (B.lp m₀) (B.lz m₀) b.succ
  have az b : dot (T b) Y.val=0 :=
    Y.orthogonalPositiveCore (B.A m₀) (B.am m₀) (B.az m₀) (jM m₀ mk)
      (B.l m₀) (B.lp m₀) (B.lz m₀) b.succ
  have Jc a : dot (J a) (P.cov m₀).pk.val=0 := Fin.addCases (motive:=fun a=>dot (J a) (P.cov m₀).pk.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using Ip.pJ a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Kp.pJ a) a
  have ext (x : Fin (n+7)→R) (jx : ∀ a,dot (J a) x=0) (tx : ∀ a,dot (T a) x=0) a : dot (V a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (V a) x=0)
      (fun a=>by simpa only [V,joinVectors,Fin.addCases_left] using jx a)
      (fun a=>by simpa only [V,joinVectors,Fin.addCases_right] using tx a) a
  let M' := joinVectors P.W0 V
  have Mi' : CoordinateIndependent M' := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 VI VW
  have len : n+6 = n+(((B.k i+2)+(B.k k+1))+B.k m₀) := by omega
  let N := fun a : Fin (n+6)=>M' (Fin.cast len a)
  have ni : CoordinateIndependent N := independent_rows_cast len M' Mi'
  have nor x (w : ∀ a,dot (P.W0 a) x=0) (v : ∀ a,dot (V a) x=0) a : dot (N a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (M' a) x=0)
      (fun a=>by simpa only [M',joinVectors,Fin.addCases_left] using w a)
      (fun a=>by simpa only [M',joinVectors,Fin.addCases_right] using v a) (Fin.cast len a)
  -- The sum of successor arities is definitionally a successor in the last summand.
  rcases aligned_two_histories_one_cover_line La Ra time δ ds X' Y (P.cov m₀).pk
    H.mem RH.mem (B.am m₀) (fun a b=>Ne.symm (ma b a))
    (fun a b=>Ne.symm (jA m₀ mi b a)) (fun a b=>Ne.symm (jM m₀ mk b a))
    sp B.F B.fm B.fi H.fdis RH.fdis (fun a=>B.fa a m₀) y yl N ni
    (nor _ X'.orthW (ext _ JX ax)) (nor _ Y.orthW (ext _ JZ az))
    (nor _ (P.cov m₀).pk.Wval (ext _ Jc (TC · m₀)))
    (fun a=>nor _ (fun b=>geo.2.2 _ (B.fm a) _ (yl a) b) (ext _ (JY · a) (TY · a))) with win|circ
  · exact Or.inl win
  · let C : Fin 3→Fin (n+7)→R := Fin.cases X'.val (Fin.cases Y.val (fun _ : Fin 1=>(P.cov m₀).pk.val))
    let wgt : Fin 3→R := Fin.cases X'.weight (Fin.cases Y.weight (fun _ : Fin 1=>(P.cov m₀).pk.weight))
    have extra : ∃ a b : Fin 3,a≠b ∧ CompactPlaneOpposedExterior C wgt y a b := circ
    rcases three_plane_opposed_exterior_orient extra with h|h|h
    · obtain ⟨xz,yz,u0,up0,rel,ex,fy⟩ := h
      have anti : X'.val=(fun a=> -(u0*Y.val a)) := funext (fun a=>awgn_add_eq_zero_negative _ _ (rel a))
      exact Or.inr (Or.inl (aligned_two_history_exact_opposition_retained_full_span La Ra time δ ds X' Y
        (by omega) (by omega) H.mem RH.mem H.inj RH.inj ma (B.A m₀) (B.am m₀) (jA m₀ mi) (jM m₀ mk)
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
        ma (fun a b=>Ne.symm (jM m₀ mk b a)) (fun a b=>Ne.symm (jA m₀ mi b a))
        B.F B.fm B.fi H.fdis RH.fdis (fun a=>B.fa a m₀) y yl K0 sp P.WL P.iw P.iv
        u0 up0 xz pz anti (by omega) H.pInd H.pW H.pY (B.tail_independent m₀) TW TY
        (fun a b=>Ip.pTail a b.succ) Ip.pJ (TC · m₀) (fun a=>(fy a).2) ED
        (fun a b=>(dot_comm _ _).trans (Kp.pTail b a.succ))
        (fun b=>(dot_comm _ _).trans (Kp.pJ b)) RH.pInd RH.pW RH.pY
        yE az (ex 1 (by decide) (by decide)).2 (by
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
            (sep _ gA (B.da g m₀)) sp a)))
    · obtain ⟨yz,pz,u0,up0,rel,ex,fy⟩ := h
      have anti : Y.val=(fun a=> -(u0*(P.cov m₀).pk.val a)) := funext (fun a=>awgn_add_eq_zero_negative _ _ (rel a))
      have nc t : La.σ t=Ra'.σ t := rfl
      let AX : HistoricalCompactOn (La.withExactScheduleSix Ra'.σ nc) P.W0 ω v δ := X'
      exact Or.inr (Or.inr (history_cover_opposition_with_retained_history_full_span Ra' La nc δ ds Y AX
        (B.A m₀) (P.cov m₀).pk
        (Classical.choice ((P.cov m₀).centered P.WL P.frame (B.am m₀) pz (B.lp m₀) (B.lm m₀) (B.lz m₀)
          (fun u t=>P.iv _ (B.am m₀ u) t)))
        RH.mem RH.inj H.mem H.inj (by omega) (B.am m₀) (B.ai m₀)
        dis (fun a b=>Ne.symm (jA m₀ mi b a)) (fun a b=>Ne.symm (jM m₀ mk b a))
        B.F B.fm B.fi RH.fdis H.fdis (fun a=>B.fa a m₀) y yl K0 sp P.WL P.iw P.iv
        u0 up0 yz pz anti (by omega) RH.pInd RH.pW RH.pY (B.tail_independent m₀) TW TY
        (fun a b=>Kp.pTail a b.succ) Kp.pJ (TC · m₀) (fun a=>(fy a).2)
        (fun a b=>(dot_comm _ _).trans (ED b a)) (fun a b=>(dot_comm _ _).trans (Ip.pTail b a.succ))
        (fun b=>(dot_comm _ _).trans (Ip.pJ b)) H.pInd H.pW H.pY
        (fun b=>by simpa only [AX] using xD b) ax (ex 0 (by decide) (by decide)).2 (by
          intro L' η es XX a
          let N := entryJoin3 M (B.A m₀) (fun b : Fin 0=>Fin.elim0 b)
          have sep U (uM : ∀ b,U≠M b) (uT : ∀ b,U≠B.A m₀ b) b : U≠N b :=
            Fin.addCases (motive:=fun b=>U≠N b)
              (fun b=>Fin.addCases (motive:=fun b=>U≠N (Fin.castAdd 0 b))
                (fun b=>by simpa only [N,entryJoin3_left] using uM b)
                (fun b=>by simpa only [N,entryJoin3_middle] using uT b) b)
              (fun b=>Fin.elim0 b) b
          exact B.selected_guards_historical_cross i Gg P iz u up ab L' η es XX
            (fun b=>sep _ (jM i ik b) (B.dis i m₀ (Ne.symm mi) b))
            (fun a=>sep _ (dM a) (B.da (Gg a) m₀)) sp a)))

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
