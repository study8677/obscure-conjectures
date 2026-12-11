import AWGNFourteenthOpposedGaugeHistory
import AWGNOpposedHistoricalSponsorsNoReturn
import AWGNFourteenthRankThreeOpposedRetainedOneGuardPacket
import AWGNAlignedTwoHistoryNoSparePlaneSeven
import AWGNTenthAlignedDisjointGuardActivationSixResidual
import AWGNTwelfthMixedCircuitCanonicalSupports

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 26000000 in
theorem RankThreeOpposedTwoGuardPacketSeven.opposed_retained_absorbs_lone_guard_closes {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacketSeven H (fun _=>k)) (oldG : opposedInitialBlendGaugeHistorySeven H)
    (ki : k≠i) (kj : k≠j) (rank : (B.k i+B.k j)+B.k k=3) (d : Fin B.b)
    (qd : dot (P.cov j).pk.val (v (B.D d))=0)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (old : (P.cov i).pk.val=(fun u=> -(r*(P.cov j).pk.val u)))
    (kz : (P.cov k).pk.weight=0) (opp : PositivePairCancellation (P.cov k).pk.val (v (B.D d)))
    (dx : dot (v (B.D d)) R0.x=0) (dy : ∀ u,dot (v (B.D d)) (y u)=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F f) ∨ OneMacroTerminalSevenResidual base Z B.F f := by
  classical
  let good := fun D=>D∈base
  let A := B.opposedSites i j
  let C := B.A k
  let E := B.opposedProbes i j (P.cov j).pk.val
  let D := fun _ : Fin 1=>v (B.D d)
  let T := fun a : Fin (B.k k)=>v (C a.succ)
  let J := joinVectors T D
  let N := joinVectors E J
  let M := Fin.addCases (motive:=fun _=>CentroidBlock m) C (fun _ : Fin 1=>B.D d)
  let ray := (P.cov j).pk.val
  have size : ((B.k i+B.k j)+1)+(B.k k+1)=5 := by omega
  obtain ⟨c,cp,rel⟩ := positive_pair_ratio opp
  have cx : (P.cov k).pk.val=(fun a=> -(c*v (B.D d) a)) := by funext a;have e:=rel a;grind only
  obtain ⟨H1⟩ := R0.retained_after_one_guard_packet d K0 sp kz c cp cx
  let ρ := fun t=>R0.σ t+H.J
  have rs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
  let Lρ := fun (u : Nat→R) (a : R) (h : RealConverges u a)=>limit_along_strict_steps u a h ρ rs
  let orig : ActivatedSimplexGuards P.W Z P.o good s K P.H P.Q P.S P.G P.frame A E :=
    ⟨fun t=>t+H.J,fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) H.J,H.α,H.pos,H.mass,H.rate,H.probe,
      H.g,H.gp,H.van,H.room,oldG,H.Cal,H.cL,H.cRoom⟩
  let L := orig.alongSixResidual (fun t=>R0.σ (H1.act.σ t))
    (strict_steps_compose_sequences R0.σ H1.act.σ R0.ss H1.act.ss)
  let R' := H1.act.unbaseSixResidual (fr:=P.frame) ρ rs
  have time t : R'.σ t=L.σ t := rfl
  let χ := fun t=>H1.act.σ (H1.σ t)
  have cs : StrictSteps χ := strict_steps_compose_sequences H1.act.σ H1.σ H1.act.ss H1.ss
  let χρ := fun t=>ρ (χ t)
  have ts : StrictSteps χρ := strict_steps_compose_sequences ρ χ rs cs
  let Lχ := fun (u : Nat→R) (a : R) (h : RealConverges u a)=>limit_along_strict_steps u a h χ cs
  let PB : HistoricalCompactOn (R'.withExactScheduleSix L.σ time) P.W0 ω v H1.σ :=
    ⟨H1.compact.weight,H1.compact.val,H1.compact.block,H1.compact.limW,H1.compact.limV,
      H1.compact.global,H1.compact.mass,H1.compact.orthW,H1.compact.orthE,H1.compact.polar⟩
  let U := fun t=>coordinates (fun a=>Z (ρ t) (A a)) (H.α (R0.σ t))
  let Q := fun t=>orthogonalResidual (fun a=>P.W (ρ t) (R0.head.p a)) (R0.head.hp t) (U t)
  let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
  have pol X (hm : good X) (da : ∀ a,X≠A a) (z : ω X=0) : dot (v X) R0.x≤0 := by
    let w := fun t=>compactSiteWeight (fun _ : Fin 1=>Z (ρ t) X) 0
    have h := normalized_relative_pair_score_nonpositive _ Q (fun t=>Z (ρ t) X) κ w K R0.Ω 0
      R0.x (v X) (R0.head.external_relative X hm da)
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      R0.wL (z ▸ Lρ _ _ (P.iw _ hm)) (by rw [AwgnFieldToolkit.mul_zero]) R0.xL (fun j=>Lρ _ _ (P.iv _ hm j))
    exact (dot_comm R0.x (v X)) ▸ h
  let PA : HistoricalCompactOn L P.W0 ω v H1.σ :=
    ⟨R0.Ω,R0.x,R0.head.along χ cs,Lχ _ _ R0.wL,(fun a=>Lχ _ _ (R0.xL a)),
      (fun a=>Lχ _ _ (R0.xG a)),R0.mass,R0.xW,R0.xE,pol⟩
  have sep X (da : ∀ u,X≠C u) (dd : X≠B.D d) u : X≠M u :=
    Fin.addCases (motive:=fun u=>X≠M u)
      (fun a=>by simpa only [M,Fin.addCases_left] using da a)
      (fun _=>by simpa only [M,Fin.addCases_right] using dd) u
  have si a : ∀ u,B.A i a≠M u := sep _ (B.dis i k (Ne.symm ki) a) (Ne.symm (B.da d i a))
  have sj a : ∀ u,B.A j a≠M u := sep _ (B.dis j k (Ne.symm kj) a) (Ne.symm (B.da d j a))
  have ca a b : A a≠M b := Fin.addCases (motive:=fun a=>A a≠M b)
    (fun a=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using si a b)
    (fun a=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using sj a b) a
  have mf a := sep _ (B.fa a k) (Ne.symm (B.df d a))
  have mg a : good (M a) := Fin.addCases (motive:=fun a=>good (M a))
    (fun a=>by simpa only [M,Fin.addCases_left] using B.am k a)
    (fun _=>by simpa only [M,Fin.addCases_right] using B.dm d) a
  have mi : Function.Injective M := fin_join_injective_disjoint _ _ (B.ai k)
    (fun _ _ _=>Subsingleton.elim _ _) (fun a _=>Ne.symm (B.da d k a))
  have rad : ray=(fun a=> -(1* -ray a)) := by funext a;grind only
  let plus := (HistoricalGuardSponsor.ofCover (P.cov i).pk (B.am i) sp ray r rp iz old).along χρ ts
  let minus := (HistoricalGuardSponsor.ofCover (P.cov j).pk (B.am j) sp (fun a=> -ray a) 1
    (by grind only) jz rad).along χρ ts
  have yr : dot ray H1.compact.val=0 :=
    H1.compact.noReturnFromOpposedSponsors (fun t=>sp (ρ t)) ray plus minus si sj
  have cI := H1.compact.orthogonalPositiveCore (B.A i) (B.am i) (B.az i) si (B.l i) (B.lp i) (B.lz i)
  have cJ := H1.compact.orthogonalPositiveCore (B.A j) (B.am j) (B.az j) sj (B.l j) (B.lp j) (B.lz j)
  have ex a : dot (E a) PB.val=0 :=
    Fin.cases (motive:=fun a=>dot (E a) PB.val=0) yr
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) PB.val=0)
        (fun a=>by simpa only [E,PB,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using cI a.succ)
        (fun a=>by simpa only [E,PB,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using cJ a.succ) a) a
  let gg := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k k)=>⟨k,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun a=>(P.cov a).pk) y yl P.iw P.iv
  have tq a : dot (T a) ray=0 := by simpa only [T,C,ray,Fin.addCases_left] using gg.2.1 a (Fin.castAdd f j)
  have ty a u : dot (T a) (y u)=0 := by simpa only [T,C,Fin.addCases_right] using gg.2.1 a (Fin.natAdd B.q u)
  have et e a : dot (E e) (T a)=0 := Fin.cases (motive:=fun e=>dot (E e) (T a)=0) ((dot_comm _ _).trans (tq a))
    (fun e=>Fin.addCases (motive:=fun e=>dot (E e.succ) (T a)=0)
      (fun e=>by simpa only [E,T,C,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao i k (Ne.symm ki) e.succ a.succ)
      (fun e=>by simpa only [E,T,C,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao j k (Ne.symm kj) e.succ a.succ) e) e
  have ed e a : dot (E e) (D a)=0 := Fin.cases (motive:=fun e=>dot (E e) (D a)=0) qd
    (fun e=>Fin.addCases (motive:=fun e=>dot (E e.succ) (D a)=0)
      (fun e=>by simpa only [E,D,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i e.succ d)
      (fun e=>by simpa only [E,D,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j e.succ d) e) e
  have di : CoordinateIndependent D := independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd
    (fun _ : Fin 1=>d) (fun u w _=>Subsingleton.elim u w)
  have JI : CoordinateIndependent J :=
    AwgnFieldProjection.independent_orthogonal_join T D (B.tail_independent k) di (fun u _=>B.ed k u.succ d)
  have NI : CoordinateIndependent N := AwgnFieldProjection.independent_orthogonal_join E J H.pInd JI
    (fun e a=>Fin.addCases (motive:=fun a=>dot (E e) (J a)=0)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using et e a)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using ed e a) a)
  have jZ x (xt : ∀ a,dot (T a) x=0) (xd : dot (v (B.D d)) x=0) a : dot (J a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (J a) x=0)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using xt a)
      (fun _=>by simpa only [J,D,joinVectors,Fin.addCases_right] using xd) a
  have nZ x (xe : ∀ a,dot (E a) x=0) (xj : ∀ a,dot (J a) x=0) a : dot (N a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (N a) x=0)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using xe a)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_right] using xj a) a
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have NW a b : dot (P.W0 a) (N b)=0 := by
    rw [dot_comm]
    have w X (h : good X) : dot (v X) (P.W0 a)=0 := (dot_comm _ _).trans
      (geom.2.1 _ h _ _ (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ h) a)
    exact nZ _ (fun b=>(dot_comm _ _).trans (H.pW a b))
      (jZ _ (fun b=>w _ (B.am k b.succ)) (w _ (B.dm d))) _
  have NA a : dot (N a) PA.val=0 := nZ _ R0.xE (jZ _ (fun b=>R0.xB 0 b.succ) dx) a
  have NB a : dot (N a) PB.val=0 := nZ _ ex H1.compact.orthE a
  have NY a b : dot (N a) (y b)=0 := nZ _ (fun a=>H.pY a b) (jZ _ (fun a=>ty a b) (dy b)) a
  exact aligned_two_history_no_spare_terminal_seven L R' time H1.σ H1.ss PA PB H.mem mg H.inj mi
    (fun a b=>Ne.symm (ca b a)) B.F B.fm B.fi H.fdis mf y yl size NI NW NA NB NY P.WL sp P.iw P.iv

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
