import AWGNFourteenthRankThreeOpposedHeadGuardStage
import AWGNHistoryOneRetainedFinalPlaneSeven
import AWGNTenthAlignedDisjointGuardActivationSixResidual
import AWGNTwelfthMixedCircuitCanonicalSupports

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 26000000 in
theorem RankThreeOpposedTwoGuardPacketSeven.opposed_head_absorbs_lone_guard_closes {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacketSeven H (fun _=>k)) (oldG : opposedInitialBlendGaugeHistorySeven H)
    (ki : k≠i) (kj : k≠j) (rank : (B.k i+B.k j)+B.k k=3)
    (d : Fin B.b) (qd : dot (P.cov j).pk.val (v (B.D d))=0)
    (gz : R0.Ω=0) (opp : PositivePairCancellation R0.x (v (B.D d)))
    (dk : dot (v (B.D d)) (P.cov k).pk.val=0)
    (dy : ∀ u,dot (v (B.D d)) (y u)=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F f) ∨ OneMacroTerminalSevenResidual base Z B.F f := by
  classical
  let good := fun D=>D∈base
  let E := B.opposedProbes i j (P.cov j).pk.val
  let D := fun _ : Fin 1=>v (B.D d)
  let A := B.opposedSites i j
  let M := Fin.addCases (motive:=fun _=>CentroidBlock m) A (fun _ : Fin 1=>B.D d)
  let C := B.A k
  let T := fun u : Fin (B.k k)=>v (C u.succ)
  let J := joinVectors E D
  let N := joinVectors J T
  let p := (P.cov k).pk
  have size : (((B.k i+B.k j)+1)+1)+B.k k=5 := by omega
  obtain ⟨r,rp,rel⟩ := positive_pair_ratio opp
  have op : R0.x=(fun a=> -(coordinates D (fun _=>r) a)) := by
    funext a
    simp only [D,coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    have e:=rel a
    grind only
  obtain ⟨rawAct⟩ := R0.head_absorbs_supported_guards_stage oldG (fun _ : Fin 1=>d)
    (fun _ _ _=>Subsingleton.elim _ _) (by omega) (fun _=>qd) K0 sp gz (fun _=>r) (fun _=>rp) op
  let ρ := fun t=>R0.σ t+H.J
  have rs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
  let act := rawAct.unbaseSixResidual (fr:=P.frame) ρ rs
  let geo := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k k)=>⟨k,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun a=>(P.cov a).pk) y yl P.iw P.iv
  have tp u b : dot (T u) (P.cov b).pk.val=0 := by
    simpa only [T,C,Fin.addCases_left] using geo.2.1 u (Fin.castAdd f b)
  have ty u b : dot (T u) (y b)=0 := by
    simpa only [T,C,Fin.addCases_right] using geo.2.1 u (Fin.natAdd B.q b)
  have et e u : dot (E e) (T u)=0 := by
    refine Fin.cases (motive:=fun e=>dot (E e) (T u)=0) ((dot_comm _ _).trans (tp u j)) ?_ e
    intro e
    exact Fin.addCases (motive:=fun e=>dot (E e.succ) (T u)=0)
      (fun e=>by simpa only [E,T,C,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left]
        using B.ao i k (Ne.symm ki) e.succ u.succ)
      (fun e=>by simpa only [E,T,C,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right]
        using B.ao j k (Ne.symm kj) e.succ u.succ) e
  have ed e a : dot (E e) (D a)=0 := by
    refine Fin.cases (motive:=fun e=>dot (E e) (D a)=0) qd ?_ e
    intro e
    exact Fin.addCases (motive:=fun e=>dot (E e.succ) (D a)=0)
      (fun e=>by simpa only [E,D,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i e.succ d)
      (fun e=>by simpa only [E,D,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j e.succ d) e
  have DI : CoordinateIndependent D := independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd
    (fun _ : Fin 1=>d) (fun u w _=>Subsingleton.elim u w)
  have JI : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join E D H.pInd DI ed
  have NI : CoordinateIndependent N := AwgnFieldProjection.independent_orthogonal_join J T JI (B.tail_independent k)
    (fun a b=>Fin.addCases (motive:=fun a=>dot (J a) (T b)=0)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using et a b)
      (fun _=>by simpa only [J,D,T,C,joinVectors,Fin.addCases_right] using (dot_comm _ _).trans (B.ed k b.succ d)) a)
  have nZ x (xe : ∀ a,dot (E a) x=0) (xd : dot (v (B.D d)) x=0) (xt : ∀ a,dot (T a) x=0) a : dot (N a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (N a) x=0)
      (fun a=>Fin.addCases (motive:=fun a=>dot (N (Fin.castAdd (B.k k) a)) x=0)
        (fun a=>by simpa only [N,J,joinVectors,Fin.addCases_left] using xe a)
        (fun _=>by simpa only [N,J,D,joinVectors,Fin.addCases_left,Fin.addCases_right] using xd) a)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_right] using xt a) a
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have NW a b : dot (P.W0 a) (N b)=0 := by
    rw [dot_comm]
    have w x (h : good x) :
        dot (v x) (P.W0 a)=0 := (dot_comm _ _).trans
      (geom.2.1 _ h _ _ (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ h) a)
    exact nZ _ (fun b=>(dot_comm _ _).trans (H.pW a b)) (w _ (B.dm d)) (fun b=>w _ (B.am k b.succ)) _
  have NP a : dot (N a) p.val=0 := nZ _ (fun b=>H.pOther b k ki kj) dk (fun u=>tp u k) a
  have NY a b : dot (N a) (y b)=0 := nZ _ (fun a=>H.pY a b) (dy b) (fun u=>ty u b) a
  have dg b : B.D d≠A b := Fin.addCases (motive:=fun b=>B.D d≠A b)
    (fun b=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.da d i b)
    (fun b=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.da d j b) b
  have msep X (xa : ∀ a,X≠A a) (xd : X≠B.D d) a : X≠M a :=
    Fin.addCases (motive:=fun a=>X≠M a) (fun a=>by simpa only [M,Fin.addCases_left] using xa a)
      (fun _=>by simpa only [M,Fin.addCases_right] using xd) a
  have mg a : good (M a) := Fin.addCases (motive:=fun a=>good (M a))
    (fun a=>by simpa only [M,Fin.addCases_left] using H.mem a)
    (fun _=>by simpa only [M,Fin.addCases_right] using B.dm d) a
  have mi : Function.Injective M := fin_join_injective_disjoint _ _ H.inj
    (fun _ _ _=>Subsingleton.elim _ _) (fun a _=>Ne.symm (dg a))
  have ca a b : C a≠A b := Fin.addCases (motive:=fun b=>C a≠A b)
    (fun b=>by simpa only [A,C,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.dis k i ki a b)
    (fun b=>by simpa only [A,C,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.dis k j kj a b) b
  have need (z : p.weight=0) : Nonempty (CenteredSimplexPhysicalRates P.W P.W0 Z P.o good C s K P.H P.Q P.S P.G P.frame v p) :=
    (P.cov k).centered P.WL P.frame (B.am k) z (B.lp k) (B.lm k) (B.lz k) (fun a=>P.iv _ (B.am k a))
  exact history_one_retained_final_plane_seven P.W P.W0 P.WL Z P.o s K P.H P.Q P.S P.G K0 sp P.frame M mg mi J act
    C (B.am k) (B.ai k) (fun a=>msep _ (ca a) (Ne.symm (B.da d k a))) ω v (B.az k) (B.l k) (B.lp k) (B.lz k) p need
    B.F B.fm B.fi (fun a=>msep _ (H.fdis a) (Ne.symm (B.df d a))) (fun a=>B.fa a k) y yl size NI NW NP NY P.iw P.iv

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
