import AWGNTwelfthRankThreeOpposedHeadOneGuardRoutes
import AWGNHistoricalHeadAbsorbLastAndFinish

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors coordinates CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 2300000 in
theorem RankThreeHeadAfterOneGuardPacket.repeated_head_absorbs_last {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {k : Fin B.q}
    {R0 : RankThreeOpposedTwoGuardPacket H (fun _=>k)} {d : Fin B.b}
    (H1 : RankThreeHeadAfterOneGuardPacket R0 d) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3)
    (qd : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (e : Fin B.b) (de : d≠e) (ort : dot (v (B.D d)) (v (B.D e))=0)
    (dp : 0<dot (v (B.D d)) (v (B.D d))) (ep : 0<dot (v (B.D e)) (v (B.D e)))
    (wz : H1.compact.weight=0) (c : R) (cp : 0<c)
    (cx : H1.compact.val=(fun u=> -(c*v (B.D e) u))) :
    let τ := fun t=>R0.σ (H1.act.σ (H1.σ t))+H.J
    let p := (P.cov k).pk
    (∀ u,RealConverges (fun t=>orthogonalResidual (fun a=>P.W (τ t) (p.p a)) (p.h (τ t))
      (coordinates (fun a=>Z (τ t) (B.A k a)) (p.α (τ t))) u) 0) →
    (∀ u j,RealConverges (fun t=>Z (τ t) (B.F u) j) 0) →
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  intro τ p zk zf
  let ρ := fun t=>R0.σ t+H.J
  have rs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
  let Lρ := fun (U : Nat→R) (x : R) (H : RealConverges U x)=>limit_along_strict_steps U x H ρ rs
  let pc := p.rebase ρ rs
  let S := fun t=>sp (ρ t)
  let A := B.opposedSites i j
  let D0 := fun _ : Fin 1=>B.D d
  let M : Fin (((B.k i+1)+(B.k j+1))+1)→CentroidBlock m := Fin.addCases A D0
  let E := B.opposedProbes i j (P.cov j).pk.val
  let EE := joinVectors E (fun _ : Fin 1=>v (B.D d))
  let F := fun a : Fin (B.k k)=>v (B.A k a.succ)
  let JJ := joinVectors EE (fun _ : Fin 1=>v (B.D e))
  let good := fun D=>D∈base
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have norm X (g : good X) u : dot (P.W0 u) (v X)=0 := geo.2.1 _ g _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ g) u
  have eqd a b : dot (E a) (v (B.D b))=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (v (B.D b))=0) (qd b)
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.D b))=0)
        (fun a=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ b)
        (fun a=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ b) a) a
  have EEi : CoordinateIndependent EE := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd
    (one_row_independent_of_positive _ dp) (fun u _=>eqd u d)
  have EEw u a : dot (P.W0 u) (EE a)=0 := Fin.addCases (motive:=fun a=>dot (P.W0 u) (EE a)=0)
    (fun a=>by simpa only [EE,joinVectors,Fin.addCases_left] using H.pW u a)
    (fun _=>by simpa only [EE,joinVectors,Fin.addCases_right] using norm _ (B.dm d) u) a
  have EEd a : dot (EE a) (v (B.D e))=0 := Fin.addCases (motive:=fun a=>dot (EE a) (v (B.D e))=0)
    (fun a=>by simpa only [EE,joinVectors,Fin.addCases_left] using eqd a e)
    (fun _=>by simpa only [EE,joinVectors,Fin.addCases_right] using ort) a
  have JJi : CoordinateIndependent JJ := AwgnFieldProjection.independent_orthogonal_join _ _ EEi
    (one_row_independent_of_positive _ ep) (fun u _=>EEd u)
  have JJw u a : dot (P.W0 u) (JJ a)=0 := Fin.addCases (motive:=fun a=>dot (P.W0 u) (JJ a)=0)
    (fun a=>by simpa only [JJ,joinVectors,Fin.addCases_left] using EEw u a)
    (fun _=>by simpa only [JJ,joinVectors,Fin.addCases_right] using norm _ (B.dm e) u) a
  have FE a u : dot (F a) (E u)=0 := by
    refine Fin.cases (motive:=fun u=>dot (F a) (E u)=0) ?_ ?_ u
    · have g := simplex_family_compact_pair_geometry (fun z=>B.k z+1) P.W P.W0 P.WL Z P.o good
        B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
        (fun _ : Fin 1=>⟨k,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
      simpa only [Fin.addCases_left,F,E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_zero] using g.2.1 0 (Fin.castAdd f j)
    · intro u
      refine Fin.addCases (motive:=fun u=>dot (F a) (E u.succ)=0) ?_ ?_ u
      · intro u
        simpa only [F,E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao k i ki a.succ u.succ
      · intro u
        simpa only [F,E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao k j kj a.succ u.succ
  have FEE a u : dot (EE u) (F a)=0 :=
    Fin.addCases (motive:=fun u=>dot (EE u) (F a)=0)
      (fun u=>by simpa only [EE,joinVectors,Fin.addCases_left,dot_comm (E u)] using FE a u)
      (fun _=>by simpa only [EE,joinVectors,Fin.addCases_right,F,dot_comm (v (B.D d))] using B.ed k a.succ d) u
  have JF u a : dot (JJ u) (F a)=0 :=
    Fin.addCases (motive:=fun u=>dot (JJ u) (F a)=0)
      (fun u=>by simpa only [JJ,joinVectors,Fin.addCases_left] using FEE a u)
      (fun _=>by simpa only [JJ,joinVectors,Fin.addCases_right,F,dot_comm (v (B.D e))] using B.ed k a.succ e) u
  let coreAr : Fin 1→Nat := fun _=>B.k k+1
  let core : (u : Fin 1)→Fin (coreAr u)→CentroidBlock m := fun _=>B.A k
  let cL : (u : Fin 1)→Fin (coreAr u)→R := fun _=>B.l k
  have kill (x : Fin (n+6)→R) (xW : ∀ u,dot (P.W0 u) x=0) (xEE : ∀ u,dot (EE u) x=0)
      (xd : dot (v (B.D e)) x=0) (xc : ∀ u a,dot (v (core u a)) x=0) : x=(fun _=>0) := by
    have r6 : ((((B.k i+B.k j)+1)+1)+1)+B.k k=6 := by omega
    exact any_orthogonal_three_family_full_span_six r6 P.W0 JJ F geo.1 JJi (B.tail_independent k)
      JJw (fun u a=>norm _ (B.am k a.succ) u) JF x xW
      (fun u=>Fin.addCases (motive:=fun u=>dot (JJ u) x=0)
        (fun a=>by simpa only [JJ,joinVectors,Fin.addCases_left] using xEE a)
        (fun _=>by simpa only [JJ,joinVectors,Fin.addCases_right] using xd) u) (fun a=>xc 0 a.succ)
  have sep X (xs : ∀ a,X≠A a) (xd : X≠B.D d) a : X≠M a :=
    Fin.addCases (motive:=fun a=>X≠M a)
      (fun a=>by simpa only [M,Fin.addCases_left] using xs a)
      (fun _=>by simpa only [M,Fin.addCases_right] using xd) a
  have dis l (li : l≠i) (lj : l≠j) a u : B.A l a≠A u :=
    Fin.addCases (motive:=fun u=>B.A l a≠A u)
      (fun u=>by simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using B.dis l i li a u)
      (fun u=>by simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using B.dis l j lj a u) u
  have dw d a : B.D d≠A a := Fin.addCases (motive:=fun a=>B.D d≠A a)
    (fun a=>by simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using B.da d i a)
    (fun a=>by simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using B.da d j a) a
  have mg a : good (M a) := Fin.addCases (motive:=fun a=>good (M a))
    (fun a=>by simpa only [M,Fin.addCases_left] using H.mem a)
    (fun _=>by simpa only [M,Fin.addCases_right,D0] using B.dm d) a
  have MI : Function.Injective M := fin_join_injective_disjoint A D0 H.inj
    (fun _ _ _=>Subsingleton.elim _ _) (fun a _=>Ne.symm (dw d a))
  have cM a := sep _ (dis k ki kj a) (Ne.symm (B.da d k a))
  obtain ⟨out⟩ := H1.compact.absorb_last_guard_then_stable_groups_six H1.ss (fun u a=>Lρ _ _ (P.WL u a))
    K0 S mg MI EEi EEw (B.D e) (B.dm e) (sep _ (dw e) (fun eq=>de (B.di eq.symm))) (B.dz e) ep EEd c cp wz cx
    (fun _ : Fin 1=>B.k k) (fun _=>B.A k) (fun _=>B.am k) (fun _=>cM) (fun _ a=>Ne.symm (B.da e k a)) (fun _ _ ne=>(ne (Subsingleton.elim _ _)).elim)
    (fun t _=>pc.α t) (fun t _ a=>le_of_lt (pc.ap t a)) (fun t _=>pc.am t) (fun _=>pc.asPrepared S)
    B.F B.fm B.fi (fun u=>sep _ (H.fdis u) (Ne.symm (B.df d u))) (fun u=>Ne.symm (B.df e u)) (fun u _=>B.fa u k)
    coreAr core (fun _=>B.am k) (fun _=>B.az k) (fun _=>cM) (fun _ a=>Ne.symm (B.da e k a)) cL
    (fun _=>B.lp k) (fun _=>B.lz k) kill (fun D h=>Lρ _ _ (P.iw D h)) (fun D h j=>Lρ _ _ (P.iv D h j))
    (fun _=>zk) zf
  exact ⟨⟨fun t=>ρ (out.σ t),strict_steps_compose_sequences ρ out.σ rs out.ss,
    out.arity,out.A,out.ag,out.aa,out.af,out.α,out.ap,out.am,out.edges⟩⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
