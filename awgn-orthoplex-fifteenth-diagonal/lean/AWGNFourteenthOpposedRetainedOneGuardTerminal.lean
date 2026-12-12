import AWGNFourteenthOpposedTwoGuardOneMacroRemaining
import AWGNFourteenthRankThreeOpposedHeadGuardStage
import AWGNAlignedTwoHistoricalSpareCompleteSevenHeightEight
import AWGNPhysicalTracePolarOfSponsor
import AWGNFourteenthRankThreeOpposedRetainedGuardStage
import AWGNFourteenthOpposedBlendHistoricalStage

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 25000000 in
theorem RankThreeOpposedTwoGuardPacketSeven.opposed_retained_one_guard_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacketSeven H (fun _=>k))
    (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (d l : Fin B.b) (dl : d≠l)
    (qd : ∀ a,dot (P.cov j).pk.val (v (B.D a))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (opp : ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a=0)
    (pz : (P.cov k).pk.weight=0) (u : R) (up : 0<u)
    (bal : (P.cov k).pk.val=(fun a=> -(u*v (B.D d) a)))
    (gx : dot (v (B.D d)) R0.x=0) (gg : dot (v (B.D d)) (v (B.D l))=0)
    (gy : ∀ a,dot (v (B.D d)) (y a)=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  have balance : (P.cov k).pk.val=(fun a=> -(coordinates (fun _ : Fin 1=>v (B.D d)) (fun _=>u) a)) := by
    simpa only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] using bal
  obtain ⟨Lsub⟩ := R0.retained_absorbs_supported_guards_stage (fun _ : Fin 1=>d)
    (fun _ _ _=>Subsingleton.elim _ _) K0 sp pz (fun _=>u) (fun _=>up) balance
  let ρ := fun t=>R0.σ t+H.J
  have rs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
  let E := B.opposedProbes i j (P.cov j).pk.val
  let D := fun _ : Fin 1=>v (B.D d)
  let T := fun b : Fin (B.k k)=>v (B.A k b.succ)
  let N := joinVectors T D
  let A := B.opposedSites i j
  let M := appendReservedOwner (B.A k) (B.D d)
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
  have mi : Function.Injective M := append_reserved_owner_injective (B.A k) (B.D d) (B.ai k) (fun a=>Ne.symm (B.da d k a))
  have mg a : M a∈base := Fin.addCases (motive:=fun a=>M a∈base)
    (fun a=>by simpa only [M,append_reserved_owner_left] using B.am k a)
    (fun _=>by simpa only [M,append_reserved_owner_right] using B.dm d) a
  have ma a b : M a≠A b := Fin.addCases (motive:=fun a=>M a≠A b)
    (fun a=>by simpa only [M,append_reserved_owner_left] using ka a b)
    (fun _=>by simpa only [M,append_reserved_owner_right] using da d b) a
  have fm a b : B.F a≠M b := Fin.addCases (motive:=fun b=>B.F a≠M b)
    (fun b=>by simpa only [M,append_reserved_owner_left] using B.fa a k b)
    (fun _=>by simpa only [M,append_reserved_owner_right] using Ne.symm (B.df d a)) b
  have dm b : B.D l≠M b := Fin.addCases (motive:=fun b=>B.D l≠M b)
    (fun b=>by simpa only [M,append_reserved_owner_left] using B.da l k b)
    (fun _=>by simpa only [M,append_reserved_owner_right] using fun e=>dl (B.di e.symm)) b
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
  have Eg a (d : Fin B.b) : dot (E a) (v (B.D d))=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (v (B.D d))=0) (qd d)
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.D d))=0)
        (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
        (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ d) a) a
  have td t (a : Fin 1) : dot (T t) (D a)=0 := B.ed k t.succ d
  have Gind (d : Fin B.b) : CoordinateIndependent (fun _ : Fin 1=>v (B.D d)) :=
    independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd (fun _=>d) (fun _ _ _=>Subsingleton.elim _ _)
  have Ni : CoordinateIndependent N := AwgnFieldProjection.independent_orthogonal_join _ _ (B.tail_independent k) (Gind d) td
  have En a b : dot (E a) (N b)=0 :=
    Fin.addCases (motive:=fun b=>dot (E a) (N b)=0)
      (fun b=>by simpa only [N,joinVectors,Fin.addCases_left] using Et a b)
      (fun _=>by simpa only [N,joinVectors,Fin.addCases_right,D] using Eg a d) b
  let J := joinVectors E N
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd Ni En
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have w D (dg : D∈base) a : dot (P.W0 a) (v D)=0 := geo.2.1 _ dg _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) a
  have NW a b : dot (P.W0 a) (N b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (N b)=0)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_left,T] using w _ (B.am k b.succ) a)
    (fun _=>by simpa only [N,joinVectors,Fin.addCases_right,D] using w _ (B.dm d) a) b
  have Ny a b : dot (N a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (N a) (y b)=0)
    (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using ty a b)
    (fun _=>by simpa only [N,joinVectors,Fin.addCases_right,D] using gy b) a
  have JW a b : dot (P.W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using H.pW a b)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_right] using NW a b) b
  have Jy a b : dot (J a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (y b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using H.pY a b)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Ny a b) a
  have xN a : dot (N a) R0.x=0 := Fin.addCases (motive:=fun a=>dot (N a) R0.x=0)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_left,T] using R0.xB 0 b.succ)
    (fun _=>by simpa only [N,joinVectors,Fin.addCases_right,D] using gx) a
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
  have md l' (lk : l'≠k) a b : B.A l' a≠M b := Fin.addCases (motive:=fun b=>B.A l' a≠M b)
    (fun b=>by simpa only [M,append_reserved_owner_left] using B.dis l' k lk a b)
    (fun _=>by simpa only [M,append_reserved_owner_right] using Ne.symm (B.da d l' a)) b
  have yE := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P Rt δ ds Y i j
    (md i (Ne.symm ki)) (md j (Ne.symm kj)) iz jz r rp opp sp
  have ya a : dot (J a) Y.val=0 := Fin.addCases (motive:=fun a=>dot (J a) Y.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using yE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Y.orthE a) a
  have nd a : dot (N a) (v (B.D l))=0 := Fin.addCases (motive:=fun a=>dot (N a) (v (B.D l))=0)
    (fun a=>by simpa only [N,joinVectors,Fin.addCases_left,T] using B.ed k a.succ l)
    (fun _=>by simpa only [N,joinVectors,Fin.addCases_right,D] using gg) a
  have jd a : dot (J a) (v (B.D l))=0 := Fin.addCases (motive:=fun a=>dot (J a) (v (B.D l))=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using Eg a l)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using nd a) a
  have dn : ∃ a,v (B.D l) a≠0 := by
    apply Classical.byContradiction
    intro no
    have z : v (B.D l)=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun e=>no ⟨a,e⟩))
    have ind := Gind l
    rw [z] at ind
    have C := ind (fun _=>1) (fun j=>by simp only [AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]) 0
    grind only
  let Sa := HistoricalGuardSponsor.ofCover (P.cov k).pk (B.am k) sp (v (B.D d)) u up pz bal
  let q := (P.cov j).pk.val
  have eqI : (P.cov i).pk.val=(fun a=> -(r*q a)) := funext (fun a=>awgn_add_eq_zero_negative _ _ (opp a))
  have eqJ : (P.cov j).pk.val=(fun a=> -((1:R)*(-q a))) := by funext a;dsimp [q];grind only
  let Si := HistoricalGuardSponsor.ofCover (P.cov i).pk (B.am i) sp q r rp iz eqI
  let Sj := HistoricalGuardSponsor.ofCover (P.cov j).pk (B.am j) sp (fun a=> -q a) 1 (by grind only) jz eqJ
  refine aligned_two_historical_spare_complete_seven_height_eight Lt Rbase time δ ds X1 Y
    H.mem mg H.inj mi ma (B.D l) (B.dm l) (B.dz l) (da l) dm dn B.F B.fm B.fi H.fdis fm (B.df l) y yl
    K0 H.pInd Ni En (by omega) Ji JW xa ya jd Jy P.WL sp P.iw P.iv ?_ ?_
  · intro θ θs α ap am w x trace
    let τ := fun t=>Lt.σ (δ (θ t))
    have ts : StrictSteps τ := strict_steps_compose_sequences _ _ Lt.ss
      (strict_steps_compose_sequences δ θ ds θs)
    have ksep a b : B.A k a≠appendReservedOwner A (B.D l) b :=
      Fin.addCases (motive:=fun b=>B.A k a≠appendReservedOwner A (B.D l) b)
        (fun b=>by simpa only [append_reserved_owner_left] using ka a b)
        (fun _=>by simpa only [append_reserved_owner_right] using Ne.symm (B.da l k a)) b
    have dsep b : B.D d≠appendReservedOwner A (B.D l) b :=
      Fin.addCases (motive:=fun b=>B.D d≠appendReservedOwner A (B.D l) b)
        (fun b=>by simpa only [append_reserved_owner_left] using da d b)
        (fun _=>by simpa only [append_reserved_owner_right] using fun e=>dl (B.di e)) b
    have qd : dot (v (B.D d)) x=0 :=
      trace.noReturnFromSponsor sp _ (Sa.along τ ts) ksep (trace.polar _ (B.dm d) dsep (B.dz d))
    have qt := trace.orthogonalPositiveCore (B.A k) (B.am k) (B.az k) ksep (B.l k) (B.lp k) (B.lz k)
    intro a
    exact Fin.addCases (motive:=fun a=>dot (N a) x=0)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_left,T] using qt a.succ)
      (fun _=>by simpa only [N,joinVectors,Fin.addCases_right,D] using qd) a
  · intro θ θs α ap am w x trace
    let τ := fun t=>Lt.σ (δ (θ t))
    have ts : StrictSteps τ := strict_steps_compose_sequences _ _ Lt.ss
      (strict_steps_compose_sequences δ θ ds θs)
    have sep l' (lk : l'≠k) a b : B.A l' a≠appendReservedOwner M (B.D l) b :=
      Fin.addCases (motive:=fun b=>B.A l' a≠appendReservedOwner M (B.D l) b)
        (fun b=>by simpa only [append_reserved_owner_left] using md l' lk a b)
        (fun _=>by simpa only [append_reserved_owner_right] using Ne.symm (B.da l l' a)) b
    have qp : dot q x≤0 := trace.polarOfDisjointCompactSponsor ap am sp q (Sj.along τ ts) (sep j (Ne.symm kj))
    have qz : dot q x=0 := trace.noReturnFromSponsor sp q (Si.along τ ts) (sep i (Ne.symm ki)) qp
    have qi := trace.orthogonalPositiveCore (B.A i) (B.am i) (B.az i) (sep i (Ne.symm ki)) (B.l i) (B.lp i) (B.lz i)
    have qj := trace.orthogonalPositiveCore (B.A j) (B.am j) (B.az j) (sep j (Ne.symm kj)) (B.l j) (B.lp j) (B.lz j)
    intro a
    refine Fin.cases (motive:=fun a=>dot (E a) x=0) qz ?_ a
    intro a
    exact Fin.addCases (motive:=fun a=>dot (E a.succ) x=0)
      (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using qi a.succ)
      (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using qj a.succ) a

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
