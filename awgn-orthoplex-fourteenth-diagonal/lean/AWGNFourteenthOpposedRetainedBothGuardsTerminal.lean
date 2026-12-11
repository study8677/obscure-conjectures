import AWGNFourteenthOpposedTwoGuardOneMacroRemaining
import AWGNFourteenthRankThreeOpposedHeadGuardStage
import AWGNAlignedTwoHistoryArbitraryArityNoSpareLineSeven
import AWGNFourteenthRankThreeOpposedRetainedGuardStage
import AWGNFourteenthOpposedBlendHistoricalStage

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 25000000 in
theorem RankThreeOpposedTwoGuardPacketSeven.opposed_retained_both_guards_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacketSeven H (fun _=>k))
    (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ a,dot (P.cov j).pk.val (v (B.D a))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (opp : ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a=0)
    (pz : (P.cov k).pk.weight=0) (u : Fin B.b→R) (up : ∀ a,0<u a)
    (bal : (P.cov k).pk.val=(fun a=> -(coordinates (fun d=>v (B.D d)) u a)))
    (gx : ∀ d,dot (v (B.D d)) R0.x=0)
    (gy : ∀ d a,dot (v (B.D d)) (y a)=0) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  obtain ⟨Lsub⟩ := R0.retained_absorbs_supported_guards_stage id (fun _ _ e=>e) K0 sp pz u up bal
  let ρ := fun t=>R0.σ t+H.J
  have rs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
  let E := B.opposedProbes i j (P.cov j).pk.val
  let D := fun d=>v (B.D d)
  let T := fun b : Fin (B.k k)=>v (B.A k b.succ)
  let N := joinVectors T D
  let A := B.opposedSites i j
  let M : Fin ((B.k k+1)+B.b)→CentroidBlock m := Fin.addCases (B.A k) B.D
  let Rbase : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame M N :=
    ⟨fun t=>ρ (Lsub.σ t),strict_steps_compose_sequences ρ Lsub.σ rs Lsub.ss,Lsub.θ,Lsub.tp,Lsub.tm,
      Lsub.rate,Lsub.probe,Lsub.g,Lsub.gp,Lsub.small,Lsub.sr,Lsub.hist,Lsub.Cal,Lsub.cL,Lsub.cRoom⟩
  let L := H.stageAfter sp 0
  have da d a : B.D d≠A a := Fin.addCases (motive:=fun a=>B.D d≠A a)
    (fun a=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.da d i a)
    (fun a=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.da d j a) a
  have ka a b : B.A k a≠A b := Fin.addCases (motive:=fun b=>B.A k a≠A b)
    (fun b=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.dis k i ki a b)
    (fun b=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.dis k j kj a b) b
  have mi : Function.Injective M := fin_join_injective_disjoint (B.A k) B.D (B.ai k) B.di
    (fun a b=>Ne.symm (B.da b k a))
  have mg a : M a∈base := Fin.addCases (motive:=fun a=>M a∈base)
    (fun a=>by simpa only [M,Fin.addCases_left] using B.am k a)
    (fun a=>by simpa only [M,Fin.addCases_right] using B.dm a) a
  have ma a b : M a≠A b := Fin.addCases (motive:=fun a=>M a≠A b)
    (fun a=>by simpa only [M,Fin.addCases_left] using ka a b)
    (fun a=>by simpa only [M,Fin.addCases_right] using da a b) a
  have fm a b : B.F a≠M b := Fin.addCases (motive:=fun b=>B.F a≠M b)
    (fun b=>by simpa only [M,Fin.addCases_left] using B.fa a k b)
    (fun b=>by simpa only [M,Fin.addCases_right] using Ne.symm (B.df b a)) b
  have g := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o
    (fun D=>D∈base) B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun b : Fin (B.k k)=>⟨k,b.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have tp b l : dot (T b) (P.cov l).pk.val=0 := by
    simpa only [T,Fin.addCases_left] using g.2.1 b (Fin.castAdd f l)
  have ty b a : dot (T b) (y a)=0 := by
    simpa only [T,Fin.addCases_right] using g.2.1 b (Fin.natAdd B.q a)
  have Et a b : dot (E a) (T b)=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (T b)=0) ((dot_comm _ _).trans (tp b j))
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (T b)=0)
        (fun a=>by simpa only [E,T,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao i k (Ne.symm ki) a.succ b.succ)
        (fun a=>by simpa only [E,T,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao j k (Ne.symm kj) a.succ b.succ) a) a
  have Eg a d : dot (E a) (D d)=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (D d)=0) (qd d)
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (D d)=0)
        (fun a=>by simpa only [E,D,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
        (fun a=>by simpa only [E,D,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ d) a) a
  have td t d : dot (T t) (D d)=0 := B.ed k t.succ d
  have Ni : CoordinateIndependent N := AwgnFieldProjection.independent_orthogonal_join _ _ (B.tail_independent k) B.dd td
  have En a b : dot (E a) (N b)=0 :=
    Fin.addCases (motive:=fun b=>dot (E a) (N b)=0)
      (fun b=>by simpa only [N,joinVectors,Fin.addCases_left] using Et a b)
      (fun b=>by simpa only [N,joinVectors,Fin.addCases_right] using Eg a b) b
  let J := joinVectors E N
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd Ni En
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have w D (dg : D∈base) a : dot (P.W0 a) (v D)=0 := geo.2.1 _ dg _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) a
  have NW a b : dot (P.W0 a) (N b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (N b)=0)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_left,T] using w _ (B.am k b.succ) a)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_right,D] using w _ (B.dm b) a) b
  have Ny a b : dot (N a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (N a) (y b)=0)
    (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using ty a b)
    (fun a=>by simpa only [N,joinVectors,Fin.addCases_right,D] using gy a b) a
  have JW a b : dot (P.W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using H.pW a b)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_right] using NW a b) b
  have Jy a b : dot (J a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (y b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using H.pY a b)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Ny a b) a
  have xN a : dot (N a) R0.x=0 := Fin.addCases (motive:=fun a=>dot (N a) R0.x=0)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_left,T] using R0.xB 0 b.succ)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_right,D] using gx b) a
  let ups := fun t=>R0.σ (Lsub.σ t)
  have us : StrictSteps ups := strict_steps_compose_sequences R0.σ Lsub.σ R0.ss Lsub.ss
  let Lt := L.along ups us
  have time t : Rbase.σ t=Lt.σ t := rfl
  let Rt := Rbase.withExactScheduleSix Lt.σ time
  let X : HistoricalCompactOn L P.W0 ω v R0.σ :=
    ⟨R0.Ω,R0.x,R0.head,R0.wL,R0.xL,R0.xG,R0.mass,R0.xW,R0.xE,
      (fun d dm ne dz=>by
        let z := fun t=>coordinates (fun b=>Z (ρ t) (A b)) (H.α (R0.σ t))
        let res := fun t=>orthogonalResidual (fun b=>P.W (ρ t) (R0.head.p b)) (R0.head.hp t) (z t)
        let w := fun t=>compactSiteWeight (fun _ : Fin 1=>res t) 0
        let g := fun t=>compactSiteWeight (fun _ : Fin 1=>Z (ρ t) d) 0
        have rel := R0.head.external_relative d dm ne
        have pol := normalized_relative_pair_score_nonpositive _ res (fun t=>Z (ρ t) d) w g K R0.Ω 0
          R0.x (v d) rel (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
          R0.wL (limit_along_strict_steps _ _ (dz ▸ P.iw d dm) ρ rs)
          (by rw [AwgnFieldToolkit.mul_zero]) R0.xL
          (fun a=>limit_along_strict_steps _ _ (P.iv d dm a) ρ rs)
        rw [dot_comm]
        exact pol)⟩
  let X0 : HistoricalCompactOn Lt P.W0 ω v id :=
    ⟨X.weight,X.val,X.block.along Lsub.σ Lsub.ss,
      limit_along_strict_steps _ _ X.limW Lsub.σ Lsub.ss,
      (fun a=>limit_along_strict_steps _ _ (X.limV a) Lsub.σ Lsub.ss),
      (fun a=>limit_along_strict_steps _ _ (X.global a) Lsub.σ Lsub.ss),
      X.mass,X.orthW,X.orthE,X.polar⟩
  obtain ⟨δ,ds,⟨Y⟩⟩ := Rt.compactOn_some P.WL mg mi sp ω v P.iw P.iv
  let X1 := X0.along δ ds
  have xeq : X1.val=R0.x := rfl
  have xa a : dot (J a) X1.val=0 := Fin.addCases (motive:=fun a=>dot (J a) X1.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left,xeq,E] using R0.xE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right,xeq] using xN a) a
  have md l (lk : l≠k) a b : B.A l a≠M b := Fin.addCases (motive:=fun b=>B.A l a≠M b)
    (fun b=>by simpa only [M,Fin.addCases_left] using B.dis l k lk a b)
    (fun b=>by simpa only [M,Fin.addCases_right] using Ne.symm (B.da b l a)) b
  have yE := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P Rt δ ds Y i j
    (md i (Ne.symm ki)) (md j (Ne.symm kj)) iz jz r rp opp sp
  have ya a : dot (J a) Y.val=0 := Fin.addCases (motive:=fun a=>dot (J a) Y.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using yE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Y.orthE a) a
  exact aligned_two_history_arbitrary_arity_no_spare_line_terminal_seven Lt Rbase time δ ds X1 Y
    (by omega) (by omega) H.mem mg H.inj mi ma B.F B.fm B.fi H.fdis fm y yl
    (by omega) Ji JW xa ya Jy P.WL sp P.iw P.iv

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
