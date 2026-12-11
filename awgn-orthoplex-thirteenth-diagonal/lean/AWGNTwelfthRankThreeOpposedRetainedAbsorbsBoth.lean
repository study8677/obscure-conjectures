import AWGNTenthLowAllGuardsInitialActivationSixResidual
import AWGNTwelfthRankThreeOpposedTwoGuardPacket
import AWGNStableGroupsAfterOpposedSponsorsSix
import AWGNAnyOrthogonalThreeFamilyFullSpanSix
import AWGNCenteredSimplexRatesRebase

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def ActivatedSimplexGuards.reindexCard {m n d a b h : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R}
    {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    (P : ActivatedSimplexGuards W Z o good s K H Q S G fr A E) (e : b=a) :
    ActivatedSimplexGuards W Z o good s K H Q S G fr (fun j=>A (Fin.cast e j)) E := by
  cases e
  exact P

set_option maxHeartbeats 20000000 in
theorem RankThreeOpposedTwoGuardPacket.retained_absorbs_both_guards {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacket H (fun _=>k)) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r₀ : R) (r₀p : 0<r₀) (old : (P.cov i).pk.val=(fun a=> -(r₀*(P.cov j).pk.val a)))
    (kz : (P.cov k).pk.weight=0) (c : Fin B.b→R) (cp : ∀ d,0<c d)
    (opp : (P.cov k).pk.val=(fun a=> -(coordinates (fun d=>v (B.D d)) c a))) :
    let ρ := fun t=>R0.σ t+H.J
    let U := fun t=>coordinates (fun a=>Z (ρ t) (B.opposedSites i j a)) (H.α (R0.σ t))
    let Q := fun t=>orthogonalResidual (fun a=>P.W (ρ t) (R0.head.p a)) (R0.head.hp t) (U t)
    (∀ a,RealConverges (fun t=>Q t a) 0) →
    (∀ u a,RealConverges (fun t=>Z (ρ t) (B.F u) a) 0) →
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  intro ρ U Q zero finite
  classical
  let good := fun D=>D∈base
  let A := B.opposedSites i j
  let C := B.A k
  let D := fun d=>v (B.D d)
  let E := B.opposedProbes i j (P.cov j).pk.val
  have rs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
  let Lρ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ρ rs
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
  have TD a d : dot (tail a) (D d)=0 := B.ed k a.succ d
  let ref := joinVectors tail D
  have ri : CoordinateIndependent ref := AwgnFieldProjection.independent_orthogonal_join _ _
    (B.tail_independent k) B.dd TD
  have Wr a b : dot (P.W0 a) (ref b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (ref b)=0)
    (fun b=>by simpa only [ref,joinVectors,Fin.addCases_left,dot_comm (P.W0 a)] using tW a b)
    (fun d=>by simpa only [ref,joinVectors,Fin.addCases_right] using DW a d) b
  have Er a b : dot (E a) (ref b)=0 := Fin.addCases (motive:=fun b=>dot (E a) (ref b)=0)
    (fun b=>by simpa only [ref,joinVectors,Fin.addCases_left,dot_comm (E a)] using tE b a)
    (fun d=>by simpa only [ref,joinVectors,Fin.addCases_right] using ED a d) b
  let coreAr : Fin 2→Nat := Fin.cases (B.k i+1) (fun _=>B.k j+1)
  let core : (a : Fin 2)→Fin (coreAr a)→CentroidBlock m := Fin.cases (motive:=fun a=>Fin (coreAr a)→CentroidBlock m) (B.A i) (fun _=>B.A j)
  let coreL : (a : Fin 2)→Fin (coreAr a)→R := Fin.cases (motive:=fun a=>Fin (coreAr a)→R) (B.l i) (fun _=>B.l j)
  let ray := (P.cov j).pk.val
  have span (x : Fin (n+6)→R) (xw : ∀ a,dot (P.W0 a) x=0) (xr : ∀ a,dot (ref a) x=0) (xc : ∀ a u,dot (v (core a u)) x=0) (xd : dot ray x=0) : x=(fun _=>0) := by
    apply any_orthogonal_three_family_full_span_six (by omega) P.W0 E ref geom.1 H.pInd ri Ew Wr Er x xw _ xr
    exact fun u=>Fin.cases (motive:=fun u=>dot (E u) x=0) xd
      (fun u=>Fin.addCases (motive:=fun u=>dot (E u.succ) x=0)
        (fun u=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using
          (show dot (v (B.A i u.succ)) x=0 from xc 0 u.succ))
        (fun u=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using
          (show dot (v (B.A j u.succ)) x=0 from xc 1 u.succ)) u) u
  let Wρ := fun t=>P.W (ρ t)
  let Zρ := fun t=>Z (ρ t)
  let sρ := fun t=>s (ρ t)
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G ρ rs P.frame
  let D0 := B.D
  let M := B.activatesAllSites k
  have ma a : ∀ b,C a≠D0 b := fun b=>Ne.symm (B.da b k a)
  have MI : Function.Injective M :=
    fin_join_injective_disjoint C D0 (B.ai k) B.di ma
  have mg a : good (M a) := Fin.addCases (motive:=fun a=>good (M a))
    (fun a=>by simpa only [M,TenthLowFamilyLabelsSixResidual.activatesAllSites,Fin.addCases_left] using B.am k a)
    (fun d=>by simpa only [M,TenthLowFamilyLabelsSixResidual.activatesAllSites,Fin.addCases_right] using B.dm d) a
  have mz a (ca : ∀ b,a≠C b) (da : ∀ d,a≠B.D d) l : a≠M l :=
    Fin.addCases (motive:=fun l=>a≠M l)
      (fun l=>by simpa only [M,TenthLowFamilyLabelsSixResidual.activatesAllSites,Fin.addCases_left] using ca l)
      (fun d=>by simpa only [M,TenthLowFamilyLabelsSixResidual.activatesAllSites,Fin.addCases_right] using da d) l
  let pk := (P.cov k).pk.rebase ρ rs
  obtain ⟨Kp⟩ := (P.cov k).centered P.WL P.frame (B.am k) kz (B.lp k) (B.lm k) (B.lz k)
    (fun a=>P.iv _ (B.am k a))
  obtain ⟨act⟩ := physical_simplex_first_regular_activation Wρ P.W0 geom.1 (fun a b=>Lρ _ _ (P.WL a b)) Zρ P.o good sρ
    K P.H P.Q P.S P.G fr K0 (fun t=>sp (ρ t)) C D0 (B.am k) B.dm MI v pk kz (Kp.along ρ rs)
    0 (fun a=>a.succ) c cp opp ri Wr
    (fun d a=>Lρ _ _ (P.iv _ (B.dm d) a)) (fun d=>B.dz d ▸ Lρ _ _ (P.iw _ (B.dm d)))
    (fun d a=>B.da d k a)
  let plus := (HistoricalGuardSponsor.ofCover (P.cov i).pk (B.am i) sp ray r₀ r₀p iz old).along ρ rs
  let minus := (HistoricalGuardSponsor.ofCover (P.cov j).pk (B.am j) sp (fun a=> -ray a) 1 (by grind only) jz
    (by funext a;change ray a= -(1* -ray a);grind only)).along ρ rs
  let b : Fin 1→Nat := fun _=>(B.k i+1)+B.k j
  let Aold : (u : Fin 1)→Fin (b u+1)→CentroidBlock m := fun _=>A
  let α : Nat→(u : Fin 1)→Fin (b u+1)→R := fun t _=>H.α (R0.σ t)
  have an a l : A a≠M l := Fin.addCases (motive:=fun a=>A a≠M l)
    (fun a=>by simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using mz _ (B.dis i k (Ne.symm ki) a) (fun d=>Ne.symm (B.da d i a)) l)
    (fun a=>by simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using mz _ (B.dis j k (Ne.symm kj) a) (fun d=>Ne.symm (B.da d j a)) l) a
  have cg u : ∀ a,good (core u a) := Fin.cases (motive:=fun u=>∀ a,good (core u a)) (B.am i) (fun _=>B.am j) u
  have cz u : ∀ a,ω (core u a)=0 := Fin.cases (motive:=fun u=>∀ a,ω (core u a)=0) (B.az i) (fun _=>B.az j) u
  have ci a l : B.A i a≠M l := mz _ (B.dis i k (Ne.symm ki) a) (fun d=>Ne.symm (B.da d i a)) l
  have cj a l : B.A j a≠M l := mz _ (B.dis j k (Ne.symm kj) a) (fun d=>Ne.symm (B.da d j a)) l
  have cn u : ∀ a l,core u a≠M l := Fin.cases (motive:=fun u=>∀ a l,core u a≠M l) ci (fun _=>cj) u
  have cp' u : ∀ a,0<coreL u a := Fin.cases (motive:=fun u=>∀ a,0<coreL u a) (B.lp i) (fun _=>B.lp j) u
  have clz u : coordinates (fun a=>v (core u a)) (coreL u)=(fun _=>0) :=
    Fin.cases (motive:=fun u=>coordinates (fun a=>v (core u a)) (coreL u)=(fun _=>0)) (B.lz i) (fun _=>B.lz j) u
  have hc : (B.k k+B.b)+1=(B.k k+1)+B.b := by omega
  let M' := fun a=>M (Fin.cast hc a)
  have M'I : Function.Injective M' := fun x y e=>Fin.ext
    (congrArg (fun z : Fin ((B.k k+1)+B.b)=>z.val) (MI e))
  let act' := act.reindexCard hc
  obtain ⟨out⟩ := stable_groups_after_opposed_sponsors_six b coreAr Wρ P.W0 (fun a b=>Lρ _ _ (P.WL a b)) Zρ P.o good
    sρ K P.H P.Q P.S P.G (fun t=>sp (ρ t)) fr M' (fun a=>mg (Fin.cast hc a)) M'I ref act' Aold (fun _=>H.mem) (fun _ a j=>an a (Fin.cast hc j))
    (fun a b ne=>(ne (Subsingleton.elim _ _)).elim) α
    (fun t u a=>le_of_lt (H.pos (R0.σ t) a)) (fun t _=>H.mass (R0.σ t)) (fun _=>R0.head) (fun _=>zero)
    B.F B.fm B.fi (fun u j=>mz _ (B.fa u k) (fun d=>Ne.symm (B.df d u)) (Fin.cast hc j)) (fun u _=>H.fdis u) finite
    core cg v ω cz (fun u a j=>cn u a (Fin.cast hc j)) coreL cp' clz ray plus minus
    (fun a j=>ci a (Fin.cast hc j)) (fun a j=>cj a (Fin.cast hc j)) span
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
