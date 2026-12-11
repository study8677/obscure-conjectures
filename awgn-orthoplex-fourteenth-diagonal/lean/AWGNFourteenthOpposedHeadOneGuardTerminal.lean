import AWGNFourteenthOpposedTwoGuardOneMacroRemaining
import AWGNFourteenthRankThreeOpposedHeadGuardStage
import AWGNHistoryRetainedGuardPlaneClosedOfCross
import AWGNHeightEightWitnessUnbase
import AWGNFourteenthOpposedBlendHistoricalStage
import AWGNPreparedGuardSponsorRay

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 25000000 in
theorem RankThreeOpposedTwoGuardPacketSeven.opposed_head_one_guard_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacketSeven H (fun _=>k)) (oldG : opposedInitialBlendGaugeHistorySeven H)
    (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (d l : Fin B.b) (dl : d≠l)
    (qd : ∀ a,dot (P.cov j).pk.val (v (B.D a))=0)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (opp : ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (xz : R0.Ω=0) (u : R) (up : 0<u)
    (bal : R0.x=(fun a=> -(u*v (B.D d) a)))
    (gp : dot (v (B.D d)) (P.cov k).pk.val=0)
    (gg : dot (v (B.D d)) (v (B.D l))=0)
    (gy : ∀ a,dot (v (B.D d)) (y a)=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  have balance : R0.x=(fun a=> -(coordinates (fun _ : Fin 1=>v (B.D d)) (fun _=>u) a)) := by
    simpa only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] using bal
  obtain ⟨L⟩ := R0.head_absorbs_supported_guards_stage oldG (fun _ : Fin 1=>d)
    (fun _ _ _=>Subsingleton.elim _ _) (by omega) (fun _=>qd d) K0 sp xz (fun _=>u) (fun _=>up) balance
  let ρ := fun t=>R0.σ t+H.J
  have rs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
  let A := B.opposedSites i j
  let E := B.opposedProbes i j (P.cov j).pk.val
  let N := joinVectors E (fun _ : Fin 1=>v (B.D d))
  let M := appendReservedOwner A (B.D d)
  let D := B.D l
  let Sr := fun (U : Nat→R) (x : R) (h : RealConverges U x)=>limit_along_strict_steps U x h ρ rs
  let W' := fun t=>P.W (ρ t)
  let Z' := fun t=>Z (ρ t)
  let s' := fun t=>s (ρ t)
  let good := fun D=>D∈base
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G ρ rs P.frame
  have da d a : B.D d≠A a := Fin.addCases (motive:=fun a=>B.D d≠A a)
    (fun a=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.da d i a)
    (fun a=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.da d j a) a
  have ka a b : B.A k a≠A b := Fin.addCases (motive:=fun b=>B.A k a≠A b)
    (fun b=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.dis k i ki a b)
    (fun b=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.dis k j kj a b) b
  have mi : Function.Injective M := append_reserved_owner_injective A (B.D d) H.inj (fun a=>Ne.symm (da d a))
  have mg a : M a∈base := Fin.addCases (motive:=fun a=>M a∈base)
    (fun a=>by simpa only [M,append_reserved_owner_left] using H.mem a)
    (fun _=>by simpa only [M,append_reserved_owner_right] using B.dm d) a
  have km a b : B.A k a≠M b := Fin.addCases (motive:=fun b=>B.A k a≠M b)
    (fun b=>by simpa only [M,append_reserved_owner_left] using ka a b)
    (fun _=>by simpa only [M,append_reserved_owner_right] using Ne.symm (B.da d k a)) b
  have fm a b : B.F a≠M b := Fin.addCases (motive:=fun b=>B.F a≠M b)
    (fun b=>by simpa only [M,append_reserved_owner_left] using H.fdis a b)
    (fun _=>by simpa only [M,append_reserved_owner_right] using Ne.symm (B.df d a)) b
  have dm a : D≠M a := Fin.addCases (motive:=fun a=>D≠M a)
    (fun a=>by simpa only [D,M,append_reserved_owner_left] using da l a)
    (fun _=>by simpa only [D,M,append_reserved_owner_right] using fun h=>dl (B.di h.symm)) a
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
  have Eg a (d : Fin B.b) : dot (E a) (v (B.D d))=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (v (B.D d))=0) (qd d)
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.D d))=0)
        (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
        (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ d) a) a
  have Gind (d : Fin B.b) : CoordinateIndependent (fun _ : Fin 1=>v (B.D d)) :=
    independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd (fun _=>d) (fun _ _ _=>Subsingleton.elim _ _)
  have Ni : CoordinateIndependent N := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd (Gind d) (fun a _=>Eg a d)
  have nt a b : dot (N a) (T b)=0 :=
    Fin.addCases (motive:=fun a=>dot (N a) (T b)=0)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using Et a b)
      (fun _=>by simpa only [N,joinVectors,Fin.addCases_right,T] using (dot_comm _ _).trans (B.ed k b.succ d)) a
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have w D (dg : D∈base) a : dot (P.W0 a) (v D)=0 := geo.2.1 _ dg _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) a
  have NW a b : dot (P.W0 a) (N b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (N b)=0)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_left] using H.pW a b)
    (fun _=>by simpa only [N,joinVectors,Fin.addCases_right] using w _ (B.dm d) a) b
  have Np a : dot (N a) p.val=0 := Fin.addCases (motive:=fun a=>dot (N a) p.val=0)
    (fun a=>by simpa only [N,joinVectors,Fin.addCases_left,p] using H.pOther a k ki kj)
    (fun _=>by simpa only [N,joinVectors,Fin.addCases_right,p] using gp) a
  have Ny a b : dot (N a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (N a) (y b)=0)
    (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using H.pY a b)
    (fun _=>by simpa only [N,joinVectors,Fin.addCases_right] using gy b) a
  have Nd a : dot (N a) (v D)=0 := Fin.addCases (motive:=fun a=>dot (N a) (v D)=0)
    (fun a=>by simpa only [N,joinVectors,Fin.addCases_left,D] using Eg a l)
    (fun _=>by simpa only [N,joinVectors,Fin.addCases_right,D] using gg) a
  have dn : ∃ a,v D a≠0 := by
    apply Classical.byContradiction
    intro no
    have z : v D=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun e=>no ⟨a,e⟩))
    have ind := Gind l
    change CoordinateIndependent (fun _ : Fin 1=>v D) at ind
    rw [z] at ind
    have C := ind (fun _=>1) (fun j=>by simp only [AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]) 0
    grind only
  let p' := p.rebase ρ rs
  have need (wz : p'.weight=0) :
      Nonempty (CenteredSimplexPhysicalRates W' P.W0 Z' P.o good (B.A k) s' K P.H P.Q P.S P.G fr v p') := by
    obtain ⟨rate⟩ := (P.cov k).centered P.WL P.frame (B.am k) wz (B.lp k) (B.lm k) (B.lz k) (fun a b=>P.iv _ (B.am k a) b)
    exact ⟨rate.along ρ rs⟩
  let sp' := fun t=>sp (ρ t)
  let sponsor := HistoricalGuardSponsor.ofPreparedRay R0.head H.mem
    (fun t a=>le_of_lt (H.pos (R0.σ t) a)) (fun t=>H.mass (R0.σ t))
    _ (fun _=>le_of_lt (compact_weight_positive _ _)) (xz ▸ R0.wL) (v (B.D d)) u up R0.x bal R0.xL
  have cross (Rsub : ActivatedSimplexGuards W' Z' P.o good s' K P.H P.Q P.S P.G fr
      (appendReservedOwner (B.A k) D) (joinVectors T (fun _ : Fin 1=>v D)))
      (δ : Nat→Nat) (Y : HistoricalCompactOn Rsub P.W0 ω v δ) (ds : StrictSteps δ) :
      ∀ a,dot (N a) Y.val=0 := by
    let B' := appendReservedOwner (B.A k) D
    let Q := joinVectors T (fun _ : Fin 1=>v D)
    let Rlift : ActivatedSimplexGuards P.W Z P.o good s K P.H P.Q P.S P.G P.frame B' Q :=
      ⟨fun t=>ρ (Rsub.σ t),strict_steps_compose_sequences ρ Rsub.σ rs Rsub.ss,Rsub.θ,Rsub.tp,Rsub.tm,
        Rsub.rate,Rsub.probe,Rsub.g,Rsub.gp,Rsub.small,Rsub.sr,Rsub.hist,Rsub.Cal,Rsub.cL,Rsub.cRoom⟩
    let Y' : HistoricalCompactOn Rlift P.W0 ω v δ :=
      ⟨Y.weight,Y.val,Y.block,Y.limW,Y.limV,Y.global,Y.mass,Y.orthW,Y.orthE,Y.polar⟩
    have sep l' (lk : l'≠k) a b : B.A l' a≠B' b :=
      Fin.addCases (motive:=fun b=>B.A l' a≠B' b)
        (fun b=>by simpa only [B',append_reserved_owner_left] using B.dis l' k lk a b)
        (fun _=>by simpa only [B',append_reserved_owner_right,D] using Ne.symm (B.da l l' a)) b
    have yE := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P Rlift δ ds Y' i j
      (sep i (Ne.symm ki)) (sep j (Ne.symm kj)) iz jz r rp opp sp
    let τ := fun t=>Rsub.σ (δ t)
    have ts : StrictSteps τ := strict_steps_compose_sequences Rsub.σ δ Rsub.ss ds
    have da' b : B.D d≠B' b := Fin.addCases (motive:=fun b=>B.D d≠B' b)
      (fun b=>by simpa only [B',append_reserved_owner_left] using B.da d k b)
      (fun _=>by simpa only [B',append_reserved_owner_right,D] using fun e=>dl (B.di e)) b
    have ao a b : A a≠B' b := Fin.addCases (motive:=fun b=>A a≠B' b)
      (fun b=>by simpa only [B',append_reserved_owner_left] using Ne.symm (ka b a))
      (fun _=>by simpa only [B',append_reserved_owner_right,D] using Ne.symm (da l a)) b
    have yd : dot (v (B.D d)) Y.val=0 :=
      Y.noReturnFromSponsor sp' _ (sponsor.along τ ts) ao (Y.polar _ (B.dm d) da' (B.dz d))
    intro a
    exact Fin.addCases (motive:=fun a=>dot (N a) Y.val=0)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using yE a)
      (fun _=>by simpa only [N,joinVectors,Fin.addCases_right] using yd) a
  rcases history_retained_guard_plane_closed_of_cross L p' need mg mi (B.am k) (B.ai k)
    km (B.az k) (B.l k) (B.lp k) (B.lz k) D (B.dm l) (B.dz l) dm (B.da l k) dn
    B.F B.fm B.fi fm (fun a b=>B.fa a k b) (B.df l) y (fun a b=>Sr _ _ (yl a b))
    (by omega) K0 sp' (fun a b=>Sr _ _ (P.WL a b)) (fun d g=>Sr _ _ (P.iw d g)) (fun d g a=>Sr _ _ (P.iv d g a))
    Ni (B.tail_independent k) NW (fun a b=>w _ (B.am k b.succ) a) nt Np (fun b=>tp b k) Nd (fun b=>B.ed k b.succ l) Ny ty cross with
    ⟨⟨ans⟩⟩|⟨⟨ans⟩⟩|ans
  · exact Or.inl ⟨ans.unbase rs⟩
  · exact Or.inr (Or.inl ⟨ans.unbase ρ rs⟩)
  · exact Or.inr (Or.inr (ans.unbase rs))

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
