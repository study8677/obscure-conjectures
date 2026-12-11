import AWGNFourteenthOpposedTwoGuardOneMacroRemaining
import AWGNFourteenthRankThreeOpposedHeadGuardStage
import AWGNHistoryOneRetainedArbitraryHeadFinalLineSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 25000000 in
theorem RankThreeOpposedTwoGuardPacketSeven.opposed_head_both_guards_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacketSeven H (fun _=>k)) (oldG : opposedInitialBlendGaugeHistorySeven H)
    (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ a,dot (P.cov j).pk.val (v (B.D a))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (xz : R0.Ω=0) (u : Fin B.b→R) (up : ∀ a,0<u a)
    (bal : R0.x=(fun a=> -(coordinates (fun d=>v (B.D d)) u a)))
    (gp : ∀ d,dot (v (B.D d)) (P.cov k).pk.val=0)
    (gy : ∀ d a,dot (v (B.D d)) (y a)=0) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  obtain ⟨Lsub⟩ := R0.head_absorbs_supported_guards_stage oldG id (fun _ _ e=>e) (by omega)
    qd K0 sp xz u up bal
  let ρ := fun t=>R0.σ t+H.J
  have rs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
  let E := B.opposedProbes i j (P.cov j).pk.val
  let D := fun d=>v (B.D d)
  let N := joinVectors E D
  let A := B.opposedSites i j
  let M : Fin (((B.k i+1)+(B.k j+1))+B.b)→CentroidBlock m := Fin.addCases A B.D
  let L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame M N :=
    ⟨fun t=>ρ (Lsub.σ t),strict_steps_compose_sequences ρ Lsub.σ rs Lsub.ss,Lsub.θ,Lsub.tp,Lsub.tm,
      Lsub.rate,Lsub.probe,Lsub.g,Lsub.gp,Lsub.small,Lsub.sr,Lsub.hist,Lsub.Cal,Lsub.cL,Lsub.cRoom⟩
  have da d a : B.D d≠A a := Fin.addCases (motive:=fun a=>B.D d≠A a)
    (fun a=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.da d i a)
    (fun a=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.da d j a) a
  have ka a b : B.A k a≠A b := Fin.addCases (motive:=fun b=>B.A k a≠A b)
    (fun b=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.dis k i ki a b)
    (fun b=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.dis k j kj a b) b
  have mi : Function.Injective M := fin_join_injective_disjoint A B.D H.inj B.di (fun a b=>Ne.symm (da b a))
  have mg a : M a∈base := Fin.addCases (motive:=fun a=>M a∈base)
    (fun a=>by simpa only [M,Fin.addCases_left] using H.mem a)
    (fun a=>by simpa only [M,Fin.addCases_right] using B.dm a) a
  have km a b : B.A k a≠M b := Fin.addCases (motive:=fun b=>B.A k a≠M b)
    (fun b=>by simpa only [M,Fin.addCases_left] using ka a b)
    (fun b=>by simpa only [M,Fin.addCases_right] using Ne.symm (B.da b k a)) b
  have fm a b : B.F a≠M b := Fin.addCases (motive:=fun b=>B.F a≠M b)
    (fun b=>by simpa only [M,Fin.addCases_left] using H.fdis a b)
    (fun b=>by simpa only [M,Fin.addCases_right] using Ne.symm (B.df b a)) b
  let T := fun b : Fin (B.k k)=>v (B.A k b.succ)
  let p := (P.cov k).pk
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
  have Ni : CoordinateIndependent N := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd B.dd Eg
  have nt a b : dot (N a) (T b)=0 :=
    Fin.addCases (motive:=fun a=>dot (N a) (T b)=0)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using Et a b)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_right,T,D] using (dot_comm _ _).trans (B.ed k b.succ a)) a
  let J := joinVectors N T
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ Ni (B.tail_independent k) nt
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have w D (dg : D∈base) a : dot (P.W0 a) (v D)=0 := geo.2.1 _ dg _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) a
  have NW a b : dot (P.W0 a) (N b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (N b)=0)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_left] using H.pW a b)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_right,D] using w _ (B.dm b) a) b
  have Np a : dot (N a) p.val=0 := Fin.addCases (motive:=fun a=>dot (N a) p.val=0)
    (fun a=>by simpa only [N,joinVectors,Fin.addCases_left,p] using H.pOther a k ki kj)
    (fun a=>by simpa only [N,joinVectors,Fin.addCases_right,D,p] using gp a) a
  have Ny a b : dot (N a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (N a) (y b)=0)
    (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using H.pY a b)
    (fun a=>by simpa only [N,joinVectors,Fin.addCases_right,D] using gy a b) a
  have JW a b : dot (P.W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using NW a b)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_right,T] using w _ (B.am k b.succ) a) b
  have Jp a : dot (J a) p.val=0 := Fin.addCases (motive:=fun a=>dot (J a) p.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using Np a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right,p] using tp a k) a
  have Jy a b : dot (J a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (y b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using Ny a b)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using ty a b) a
  exact history_one_retained_final_line_arbitrary_head_seven P.W P.W0 P.WL Z P.o s K P.H P.Q P.S P.G K0 sp P.frame
    M (by omega) mg mi N L (B.A k) (B.am k) (B.ai k) km ω v (B.az k) (B.l k) (B.lp k) (B.lz k) p
    (fun z=>(P.cov k).centered P.WL P.frame (B.am k) z (B.lp k) (B.lm k) (B.lz k) (fun a b=>P.iv _ (B.am k a) b))
    B.F B.fm B.fi fm (fun a b=>B.fa a k b) y yl (by omega) Ji JW Jp Jy P.iw P.iv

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
