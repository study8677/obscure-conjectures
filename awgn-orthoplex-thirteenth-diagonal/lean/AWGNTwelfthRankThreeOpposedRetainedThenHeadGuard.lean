import AWGNTwelfthRankThreeOpposedHeadGuardStage
import AWGNTwelfthRankThreeOpposedRetainedOneGuardRoutes
import AWGNTwelfthRankThreeOpposedPacketRebase
import AWGNStableGroupsAfterLastGuard
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors coordinates CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 2300000 in
theorem RankThreeRetainedAfterOneGuardPacket.head_absorbs_last {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {k : Fin B.q}
    {R0 : RankThreeOpposedTwoGuardPacket H (fun _=>k)} {d : Fin B.b}
    (H1 : RankThreeRetainedAfterOneGuardPacket R0 d) (oldG : opposedInitialBlendGaugeHistory H)
    (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3)
    (qd : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (e : Fin B.b) (de : d≠e) (ort : dot (v (B.D d)) (v (B.D e))=0)
    (dp : 0<dot (v (B.D d)) (v (B.D d))) (ep : 0<dot (v (B.D e)) (v (B.D e)))
    (kz : (P.cov k).pk.weight=0) (c₀ : R) (cp₀ : 0<c₀)
    (kx : (P.cov k).pk.val=(fun u=> -(c₀*v (B.D d) u)))
    (wz : R0.Ω=0) (c : R) (cp : 0<c)
    (cx : R0.x=(fun u=> -(c*v (B.D e) u))) :
    let τ := fun t=>R0.σ (H1.act.σ (H1.σ t))+H.J
    let U := fun t=>coordinates (fun a=>Z (τ t) (Fin.addCases (B.A k) (fun _ : Fin 1=>B.D d) a)) (H1.act.θ (H1.σ t))
    let Q := fun t=>orthogonalResidual (fun a=>P.W (τ t) (H1.compact.block.p a)) (H1.compact.block.hp t) (U t)
    (∀ u,RealConverges (fun t=>Q t u) 0) →
    (∀ u j,RealConverges (fun t=>Z (τ t) (B.F u) j) 0) →
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  intro τ U Q zk zf
  let ρ := fun t=>R0.σ t+H.J
  have rsρ : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
  let η := fun t=>H1.act.σ (H1.σ t)
  have hs : StrictSteps η := strict_steps_compose_sequences H1.act.σ H1.σ H1.act.ss H1.ss
  have rs : StrictSteps τ := strict_steps_compose_sequences ρ η rsρ hs
  let Lτ := fun (U : Nat→R) (x : R) (H : RealConverges U x)=>limit_along_strict_steps U x H τ rs
  let S := fun t=>sp (τ t)
  let A := B.opposedSites i j
  let D0 := fun _ : Fin 1=>B.D e
  let M : Fin (((B.k i+1)+(B.k j+1))+1)→CentroidBlock m := Fin.addCases A D0
  let E := B.opposedProbes i j (P.cov j).pk.val
  let EE := joinVectors E (fun _ : Fin 1=>v (B.D e))
  let F := fun a : Fin (B.k k)=>v (B.A k a.succ)
  let JJ := joinVectors EE (fun _ : Fin 1=>v (B.D d))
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
    (one_row_independent_of_positive _ ep) (fun u _=>eqd u e)
  have EEw u a : dot (P.W0 u) (EE a)=0 := Fin.addCases (motive:=fun a=>dot (P.W0 u) (EE a)=0)
    (fun a=>by simpa only [EE,joinVectors,Fin.addCases_left] using H.pW u a)
    (fun _=>by simpa only [EE,joinVectors,Fin.addCases_right] using norm _ (B.dm e) u) a
  have EEd a : dot (EE a) (v (B.D d))=0 := Fin.addCases (motive:=fun a=>dot (EE a) (v (B.D d))=0)
    (fun a=>by simpa only [EE,joinVectors,Fin.addCases_left] using eqd a d)
    (fun _=>by simpa only [EE,joinVectors,Fin.addCases_right] using (dot_comm _ _).trans ort) a
  have JJi : CoordinateIndependent JJ := AwgnFieldProjection.independent_orthogonal_join _ _ EEi
    (one_row_independent_of_positive _ dp) (fun u _=>EEd u)
  have JJw u a : dot (P.W0 u) (JJ a)=0 := Fin.addCases (motive:=fun a=>dot (P.W0 u) (JJ a)=0)
    (fun a=>by simpa only [JJ,joinVectors,Fin.addCases_left] using EEw u a)
    (fun _=>by simpa only [JJ,joinVectors,Fin.addCases_right] using norm _ (B.dm d) u) a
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
      (fun _=>by simpa only [EE,joinVectors,Fin.addCases_right,F,dot_comm (v (B.D e))] using B.ed k a.succ e) u
  have JF u a : dot (JJ u) (F a)=0 :=
    Fin.addCases (motive:=fun u=>dot (JJ u) (F a)=0)
      (fun u=>by simpa only [JJ,joinVectors,Fin.addCases_left] using FEE a u)
      (fun _=>by simpa only [JJ,joinVectors,Fin.addCases_right,F,dot_comm (v (B.D d))] using B.ed k a.succ d) u
  let coreAr : Fin 1→Nat := fun _=>B.k k+1
  let core : (u : Fin 1)→Fin (coreAr u)→CentroidBlock m := fun _=>B.A k
  let cL : (u : Fin 1)→Fin (coreAr u)→R := fun _=>B.l k
  let oldA : (u : Fin 1)→Fin (B.k k+1+1)→CentroidBlock m :=
    fun _=>Fin.addCases (B.A k) (fun _ : Fin 1=>B.D d)
  let oldα : Nat→(u : Fin 1)→Fin (B.k k+1+1)→R := fun t _=>H1.act.θ (H1.σ t)
  have kill (x : Fin (n+6)→R) (xW : ∀ u,dot (P.W0 u) x=0) (xEE : ∀ u,dot (EE u) x=0)
      (xc : ∀ u a,dot (v (core u a)) x=0) (xd : ∀ _ : Fin 1,dot (v (B.D d)) x=0) : x=(fun _=>0) := by
    have r6 : ((((B.k i+B.k j)+1)+1)+1)+B.k k=6 := by omega
    exact any_orthogonal_three_family_full_span_six r6 P.W0 JJ F geo.1 JJi (B.tail_independent k)
      JJw (fun u a=>norm _ (B.am k a.succ) u) JF x xW
      (fun u=>Fin.addCases (motive:=fun u=>dot (JJ u) x=0)
        (fun a=>by simpa only [JJ,joinVectors,Fin.addCases_left] using xEE a)
        (fun _=>by simpa only [JJ,joinVectors,Fin.addCases_right] using xd 0) u) (fun a=>xc 0 a.succ)
  have sep X (xs : ∀ a,X≠A a) (xd : X≠B.D e) a : X≠M a :=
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
    (fun _=>by simpa only [M,Fin.addCases_right,D0] using B.dm e) a
  have MI : Function.Injective M := fin_join_injective_disjoint A D0 H.inj
    (fun _ _ _=>Subsingleton.elim _ _) (fun a _=>Ne.symm (dw e a))
  have cM a := sep _ (dis k ki kj a) (Ne.symm (B.da e k a))
  have dM := sep _ (dw d) (fun eq=>de (B.di eq))
  have oldGood a : good (oldA 0 a) := Fin.addCases (motive:=fun a=>good (oldA 0 a))
    (fun a=>by simpa only [oldA,Fin.addCases_left] using B.am k a)
    (fun _=>by simpa only [oldA,Fin.addCases_right] using B.dm d) a
  have oldDis a j : oldA 0 a≠M j := Fin.addCases (motive:=fun a=>oldA 0 a≠M j)
    (fun a=>by simpa only [oldA,Fin.addCases_left] using cM a j)
    (fun _=>by simpa only [oldA,Fin.addCases_right] using dM j) a
  have oldF a u : B.F a≠oldA 0 u := Fin.addCases (motive:=fun u=>B.F a≠oldA 0 u)
    (fun a'=>by simpa only [oldA,Fin.addCases_left] using B.fa a k a')
    (fun _=>by simpa only [oldA,Fin.addCases_right] using Ne.symm (B.df d a)) u
  let R1 := R0.along η hs
  have anti : R1.x=(fun a=> -(coordinates (fun _ : Fin 1=>v (B.D e)) (fun _=>c) a)) := by
    change R0.x=_
    rw [cx]
    funext u
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  obtain ⟨act⟩ := R1.head_absorbs_supported_guards_stage (b:=1) oldG (fun _=>e)
    (fun _ _ _=>Subsingleton.elim _ _) (by omega) (fun _=>qd e) K0 sp wz (fun _=>c) (fun _=>cp) anti
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ rs P.frame
  let sponsor := (HistoricalGuardSponsor.ofCover (P.cov k).pk (B.am k) sp (v (B.D d)) c₀ cp₀ kz kx).along τ rs
  obtain ⟨out⟩ := stable_groups_after_last_guard_six (fun _ : Fin 1=>B.k k+1) coreAr
    (fun t=>P.W (τ t)) P.W0 (fun a b=>Lτ _ _ (P.WL a b)) (fun t=>Z (τ t)) P.o good (fun t=>s (τ t))
    K P.H P.Q P.S P.G S fr M mg MI EE act oldA (fun _=>oldGood) (fun _=>oldDis) (fun _ _ ne=>(ne (Subsingleton.elim _ _)).elim)
    oldα (fun t u a=>le_of_lt (H1.act.tp (H1.σ t) a)) (fun t _=>H1.act.tm (H1.σ t))
    (fun _=>H1.compact.block) (fun _=>zk) B.F B.fm B.fi (fun u=>sep _ (H.fdis u) (Ne.symm (B.df e u))) (fun u _=>oldF u) zf
    core (fun _=>B.am k) v ω (fun _=>B.az k) (fun _=>cM) cL (fun _=>B.lp k) (fun _=>B.lz k)
    (fun _ : Fin 1=>B.D d) (fun _=>B.dm d) (fun _=>B.dz d) (fun _=>dM) (fun _=>sponsor) (fun _=>cM) kill
    (fun D h=>Lτ _ _ (P.iw D h)) (fun D h j=>Lτ _ _ (P.iv D h j))
  exact ⟨⟨fun t=>τ (out.σ t),strict_steps_compose_sequences τ out.σ rs out.ss,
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
