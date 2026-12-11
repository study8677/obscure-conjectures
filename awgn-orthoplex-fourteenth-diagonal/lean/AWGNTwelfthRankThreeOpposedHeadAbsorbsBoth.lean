import AWGNTwelfthRankThreeOpposedRetainedAbsorbsBoth
import AWGNTwelfthRankThreeOpposedHeadGuardStage
import AWGNTenthLowOneGuardInitialActivationSixResidual
import AWGNTwelfthRankThreeOpposedTwoGuardPacket
import AWGNStableGroupWitnessFromHead
import AWGNSecondRetuneFromActualRates
import AWGNMultistageRegularFixedProbesHistory
import AWGNTenthLowOpposedGaugeHistorySixResidual
import AWGNTenthTwoPairsThreeRegularProperFirstHistorical
import AWGNSimplexFamilyMergedTargetEdgesFiveSixResidual
import AWGNAnyOrthogonalThreeFamilyFullSpanSix
import AWGNCenteredSimplexRatesRebase

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 1300000 in
theorem RankThreeOpposedTwoGuardPacket.head_absorbs_both_guards {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacket H (fun _=>k)) (oldG : opposedInitialBlendGaugeHistory H) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (wz : R0.Ω=0) (c : Fin B.b→R) (cp : ∀ a,0<c a)
    (opp : R0.x=(fun a=> -(coordinates (fun d=>v (B.D d)) c a))) :
    let ρ := fun t=>R0.σ t+H.J
    (∀ a,RealConverges (fun t=>orthogonalResidual (fun u=>P.W (ρ t) ((P.cov k).pk.p u)) ((P.cov k).pk.h (ρ t))
      (coordinates (fun u=>Z (ρ t) (B.A k u)) ((P.cov k).pk.α (ρ t))) a) 0) →
    (∀ u a,RealConverges (fun t=>Z (ρ t) (B.F u) a) 0) →
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  intro ρ zero finite
  classical
  let good := fun D=>D∈base
  let A := B.opposedSites i j
  let C := B.A k
  let D := fun d=>v (B.D d)
  let E := B.opposedProbes i j (P.cov j).pk.val
  have rs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
  let tail : Fin (B.k k)→Fin (n+6)→R := fun u=>v (C u.succ)
  have tE u e : dot (tail u) (E e)=0 := by
    refine Fin.cases (motive:=fun e=>dot (tail u) (E e)=0) ?_ ?_ e
    · change dot (v (B.A k u.succ)) (P.cov j).pk.val=0
      have geo := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
          B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
          (fun _ : Fin 1=>⟨k,u.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
      simpa only [Fin.addCases_left] using geo.2.1 0 (Fin.castAdd f j)
    · intro e
      refine Fin.addCases (motive:=fun e=>dot (tail u) (E e.succ)=0) ?_ ?_ e
      · intro a
        simpa only [tail,C,E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao k i ki u.succ a.succ
      · intro a
        simpa only [tail,C,E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao k j kj u.succ a.succ
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have tW e u : dot (P.W0 e) (tail u)=0 := geom.2.1 _ (B.am k u.succ) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am k u.succ)) e
  have Ew a b : dot (P.W0 a) (E b)=0 := H.pW a b
  have DW a d : dot (P.W0 a) (D d)=0 := geom.2.1 _ (B.dm d) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm d)) a
  have ED a d : dot (E a) (D d)=0 := Fin.cases (motive:=fun a=>dot (E a) (D d)=0) (qd d)
    (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (D d)=0)
      (fun a=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
      (fun a=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ d) a) a
  let E' := joinVectors E D
  have EI : CoordinateIndependent E' := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd B.dd ED
  have E'W a b : dot (P.W0 a) (E' b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (E' b)=0)
    (fun b=>by simpa only [E',joinVectors,Fin.addCases_left] using Ew a b)
    (fun b=>by simpa only [E',joinVectors,Fin.addCases_right] using DW a b) b
  have E't a b : dot (E' a) (tail b)=0 := Fin.addCases (motive:=fun a=>dot (E' a) (tail b)=0)
    (fun a=>by simpa only [E',joinVectors,Fin.addCases_left,dot_comm (E a)] using tE b a)
    (fun a=>by simpa only [E',joinVectors,Fin.addCases_right,tail,C,D,dot_comm (D a)] using B.ed k b.succ a) a
  have rank6 : ((B.k i+B.k j+1)+B.b)+B.k k=6 := by omega
  have span x (xw : ∀ a,dot (P.W0 a) x=0) (xe : ∀ a,dot (E' a) x=0)
      (xc : ∀ (_ : Fin 1) a,dot (v (C a)) x=0) : x=(fun _=>0) :=
    any_orthogonal_three_family_full_span_six rank6 P.W0 E' tail geom.1 EI (B.tail_independent k)
      E'W tW E't x xw xe (fun a=>xc 0 a.succ)
  let D0 := B.D
  let M : Fin (((B.k i+1)+(B.k j+1))+B.b)→CentroidBlock m := Fin.addCases A D0
  have ds d a : B.D d≠A a := by
    refine Fin.addCases (motive:=fun a=>B.D d≠A a) ?_ ?_ a
    · intro a;simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using B.da d i a
    · intro a;simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using B.da d j a
  have MI : Function.Injective M :=
    fin_join_injective_disjoint A D0 H.inj B.di (fun a b=>Ne.symm (ds b a))
  have mg a : good (M a) := Fin.addCases (motive:=fun a=>good (M a))
    (fun a=>by simpa only [M,Fin.addCases_left] using H.mem a)
    (fun d=>by simpa only [M,Fin.addCases_right] using B.dm d) a
  have ca u a : C u≠A a := by
    refine Fin.addCases (motive:=fun a=>C u≠A a) ?_ ?_ a
    · intro a;simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using B.dis k i ki u a
    · intro a;simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using B.dis k j kj u a
  have ma a (pa : ∀ j,a≠A j) (pd : ∀ d,a≠B.D d) (u : Fin (((B.k i+1)+(B.k j+1))+B.b)) : a≠M u :=
    Fin.addCases (motive:=fun u=>a≠M u)
      (fun u=>by simpa only [M,Fin.addCases_left] using pa u)
      (fun d=>by simpa only [M,Fin.addCases_right] using pd d) u
  have gsize : 0<B.b := by omega
  obtain ⟨act⟩ := R0.head_absorbs_supported_guards_stage (b:=B.b) oldG (fun i=>i) (fun _ _ e=>e)
    gsize qd K0 sp wz c cp opp
  let Wρ := fun t=>P.W (ρ t)
  let Zρ := fun t=>Z (ρ t)
  let sρ := fun t=>s (ρ t)
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G ρ rs P.frame
  let Lρ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ρ rs
  have hc : (B.k i+1+B.k j+B.b)+1=((B.k i+1)+(B.k j+1))+B.b := by omega
  let M' := fun a=>M (Fin.cast hc a)
  have M'I : Function.Injective M' := fun x y e=>Fin.ext
    (congrArg (fun z : Fin (((B.k i+1)+(B.k j+1))+B.b)=>z.val) (MI e))
  let act' := act.reindexCard hc
  let pk := (P.cov k).pk.rebase ρ rs
  let S := fun t=>sp (ρ t)
  let coreAr : Fin 1→Nat := fun _=>B.k k+1
  let core : (a : Fin 1)→Fin (coreAr a)→CentroidBlock m := fun _=>C
  let γ : (a : Fin 1)→Fin (coreAr a)→R := fun _=>B.l k
  have sep a j : C a≠M' j := ma _ (ca a) (fun d=>Ne.symm (B.da d k a)) (Fin.cast hc j)
  have fsep u j : B.F u≠M' j := ma _ (H.fdis u) (fun d=>Ne.symm (B.df d u)) (Fin.cast hc j)
  let empty : Fin 0→CentroidBlock m := fun i=>Fin.elim0 i
  have spaces (x : Fin (n+6)→R) (xw : ∀ i,dot (P.W0 i) x=0) (xe : ∀ i,dot (E' i) x=0)
      (xc : ∀ i j,dot (v (core i j)) x=0) (_ : ∀ i : Fin 0,dot (v (empty i)) x=0) :
      x=(fun _=>0) := span x xw xe xc
  obtain ⟨out⟩ := stable_groups_after_last_guard_six (g:=0) (fun _ : Fin 1=>B.k k) coreAr
    Wρ P.W0 (fun a b=>Lρ _ _ (P.WL a b)) Zρ P.o good sρ K P.H P.Q P.S P.G S fr
    M' (fun i=>mg (Fin.cast hc i)) M'I E' act' (fun _=>C) (fun _=>B.am k)
    (fun _=>sep) (fun _ _ ne=>(ne (Subsingleton.elim _ _)).elim)
    (fun t _=>pk.α t) (fun t _ a=>le_of_lt (pk.ap t a)) (fun t _=>pk.am t)
    (fun _=>pk.asPrepared S) (fun _=>zero) B.F B.fm B.fi fsep (fun u _=>B.fa u k) finite
    core (fun _=>B.am k) v ω (fun _=>B.az k) (fun _=>sep) γ (fun _=>B.lp k) (fun _=>B.lz k)
    empty (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i)
    (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i) spaces
    (fun D h=>Lρ _ _ (P.iw D h)) (fun D h j=>Lρ _ _ (P.iv D h j))
  exact ⟨⟨fun t=>ρ (out.σ t),strict_steps_compose_sequences ρ out.σ rs out.ss,
    out.arity,out.A,out.ag,out.aa,out.af,out.α,out.ap,out.am,out.edges⟩⟩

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
