import AWGNTwelfthRankThreeOpposedHeadOneGuardRoutes
import AWGNTwelfthRankThreeOpposedRetainedAbsorbsBoth
import AWGNStableGroupsAfterOpposedAndGuardSponsorSix
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 2500000 in
theorem RankThreeHeadAfterOneGuardPacket.retained_absorbs_last {m n f h : Nat}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {base : List (CentroidBlock m)} {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {k : Fin B.q}
    {R0 : RankThreeOpposedTwoGuardPacket H (fun _=>k)} {d : Fin B.b}
    (H1 : RankThreeHeadAfterOneGuardPacket R0 d) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3)
    (qd : ∀ a,dot (P.cov j).pk.val (v (B.D a))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (e : Fin B.b) (de : d≠e) (ort : dot (v (B.D d)) (v (B.D e))=0)
    (dp : 0<dot (v (B.D d)) (v (B.D d))) (ep : 0<dot (v (B.D e)) (v (B.D e)))
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r₀ : R) (r₀p : 0<r₀) (old : (P.cov i).pk.val=(fun a=> -(r₀*(P.cov j).pk.val a)))
    (wz : R0.Ω=0) (c₀ : R) (c₀p : 0<c₀) (cx : R0.x=(fun a=> -(c₀*v (B.D d) a)))
    (kz : (P.cov k).pk.weight=0) (c : R) (cp : 0<c)
    (opp : (P.cov k).pk.val=(fun a=> -(c*v (B.D e) a))) :
    let τ := fun t=>R0.σ (H1.act.σ (H1.σ t))+H.J
    let U := fun t=>coordinates (fun a=>Z (τ t) (Fin.addCases (B.opposedSites i j) (fun _ : Fin 1=>B.D d) a)) (H1.act.θ (H1.σ t))
    let Q := fun t=>orthogonalResidual (fun a=>P.W (τ t) (H1.compact.block.p a)) (H1.compact.block.hp t) (U t)
    (∀ a,RealConverges (fun t=>Q t a) 0) →
    (∀ u a,RealConverges (fun t=>Z (τ t) (B.F u) a) 0) →
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  intro τ U Q zero finite
  classical
  let good := fun D=>D∈base
  let A := B.opposedSites i j
  let C := B.A k
  let D := v (B.D e)
  let E := B.opposedProbes i j (P.cov j).pk.val
  let ρ := fun t=>R0.σ t+H.J
  have rsρ : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
  let η := fun t=>H1.act.σ (H1.σ t)
  have es : StrictSteps η := strict_steps_compose_sequences H1.act.σ H1.σ H1.act.ss H1.ss
  have rs : StrictSteps τ := strict_steps_compose_sequences ρ η rsρ es
  let Lρ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ρ rsρ
  let Lτ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H τ rs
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
  have DW a : dot (P.W0 a) D=0 := geom.2.1 _ (B.dm e) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm e)) a
  have ED a : dot (E a) D=0 := Fin.cases (motive:=fun a=>dot (E a) D=0) (qd e)
    (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) D=0)
      (fun a=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ e)
      (fun a=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ e) a) a
  let ref := joinVectors tail (fun _ : Fin 1=>D)
  have ri : CoordinateIndependent ref := AwgnFieldProjection.independent_orthogonal_join _ _
    (B.tail_independent k) (one_row_independent_of_positive _ ep) (fun a _=>B.ed k a.succ e)
  have Wr a b : dot (P.W0 a) (ref b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (ref b)=0)
    (fun b=>by simpa only [ref,joinVectors,Fin.addCases_left] using tW a b)
    (fun _=>by simpa only [ref,joinVectors,Fin.addCases_right] using DW a) b
  have Er a b : dot (E a) (ref b)=0 := Fin.addCases (motive:=fun b=>dot (E a) (ref b)=0)
    (fun b=>by simpa only [ref,joinVectors,Fin.addCases_left,dot_comm (E a)] using tE b a)
    (fun _=>by simpa only [ref,joinVectors,Fin.addCases_right] using ED a) b
  let J := joinVectors ref (fun _ : Fin 1=>v (B.D d))
  have rd b : dot (ref b) (v (B.D d))=0 := Fin.addCases (motive:=fun b=>dot (ref b) (v (B.D d))=0)
    (fun b=>by simpa only [ref,joinVectors,Fin.addCases_left,tail,C] using B.ed k b.succ d)
    (fun _=>by simpa only [ref,joinVectors,Fin.addCases_right,D,dot_comm (v (B.D e))] using ort) b
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _
    ri (one_row_independent_of_positive _ dp) (fun a _=>rd a)
  have Jw a b : dot (P.W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
    (fun a'=>by simpa only [J,joinVectors,Fin.addCases_left] using Wr a a')
    (fun _=>by simpa only [J,joinVectors,Fin.addCases_right] using (geom.2.1 _ (B.dm d) _ _
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm d)) a)) b
  have EJ a b : dot (E a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (E a) (J b)=0)
    (fun a'=>by simpa only [J,joinVectors,Fin.addCases_left] using Er a a')
    (fun _=>by
      simp only [J,joinVectors,Fin.addCases_right]
      refine Fin.cases (motive:=fun a=>dot (E a) (v (B.D d))=0) (qd d) ?_ a
      intro u
      exact Fin.addCases (motive:=fun u=>dot (E u.succ) (v (B.D d))=0)
        (fun a=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
        (fun a=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ d) u) b
  let coreAr : Fin 2→Nat := Fin.cases (B.k i+1) (fun _=>B.k j+1)
  let core : (a : Fin 2)→Fin (coreAr a)→CentroidBlock m := Fin.cases (motive:=fun a=>Fin (coreAr a)→CentroidBlock m) (B.A i) (fun _=>B.A j)
  let coreL : (a : Fin 2)→Fin (coreAr a)→R := Fin.cases (motive:=fun a=>Fin (coreAr a)→R) (B.l i) (fun _=>B.l j)
  let ray := (P.cov j).pk.val
  have span (x : Fin (n+6)→R) (xw : ∀ a,dot (P.W0 a) x=0) (xr : ∀ a,dot (ref a) x=0) (xc : ∀ a u,dot (v (core a u)) x=0) (xd : dot ray x=0) (xd₀ : dot (v (B.D d)) x=0) : x=(fun _=>0) := by
    have card : (B.k i+B.k j+1)+((B.k k+1)+1)=6 := by omega
    apply any_orthogonal_three_family_full_span_six card P.W0 E J geom.1 H.pInd Ji Ew Jw EJ x xw _ _
    · apply Fin.cases (motive:=fun u=>dot (E u) x=0) xd
      intro u
      exact Fin.addCases (motive:=fun u=>dot (E u.succ) x=0)
        (fun u=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using
          (show dot (v (B.A i u.succ)) x=0 from xc 0 u.succ))
        (fun u=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using
          (show dot (v (B.A j u.succ)) x=0 from xc 1 u.succ)) u
    · exact fun u=>Fin.addCases (motive:=fun u=>dot (J u) x=0)
        (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using xr a)
        (fun _=>by simpa only [J,joinVectors,Fin.addCases_right] using xd₀) u
  let Wτ := fun t=>P.W (τ t)
  let Zτ := fun t=>Z (τ t)
  let sτ := fun t=>s (τ t)
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ rs P.frame
  let M : Fin ((B.k k+1)+1)→CentroidBlock m := Fin.addCases C (fun _ : Fin 1=>B.D e)
  have MI : Function.Injective M := fin_join_injective_disjoint C (fun _ : Fin 1=>B.D e) (B.ai k)
    (fun _ _ _=>Subsingleton.elim _ _) (fun a _=>Ne.symm (B.da e k a))
  have mg a : good (M a) := Fin.addCases (motive:=fun a=>good (M a))
    (fun a=>by simpa only [M,Fin.addCases_left] using B.am k a)
    (fun _=>by simpa only [M,Fin.addCases_right] using B.dm e) a
  have mz a (ca : ∀ b,a≠C b) (da : a≠B.D e) l : a≠M l :=
    Fin.addCases (motive:=fun l=>a≠M l)
      (fun l=>by simpa only [M,Fin.addCases_left] using ca l)
      (fun _=>by simpa only [M,Fin.addCases_right] using da) l
  let pk := (P.cov k).pk.rebase τ rs
  obtain ⟨Kp⟩ := (P.cov k).centered P.WL P.frame (B.am k) kz (B.lp k) (B.lm k) (B.lz k)
    (fun a=>P.iv _ (B.am k a))
  have anti : pk.val=(fun a=> -(coordinates (fun _ : Fin 1=>v (B.D e)) (fun _=>c) a)) := by
    change (P.cov k).pk.val=_
    rw [opp]
    funext a
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  obtain ⟨act⟩ := physical_simplex_first_regular_activation Wτ P.W0 geom.1 (fun a b=>Lτ _ _ (P.WL a b)) Zτ P.o good sτ
    K P.H P.Q P.S P.G fr K0 (fun t=>sp (τ t)) C (fun _ : Fin 1=>B.D e) (B.am k) (fun _=>B.dm e) MI v pk kz
    (Kp.along τ rs) 0 Fin.succ (fun _=>c) (fun _=>cp) anti ri Wr
    (fun _ a=>Lτ _ _ (P.iv _ (B.dm e) a)) (fun _=>B.dz e ▸ Lτ _ _ (P.iw _ (B.dm e))) (fun _=>B.da e k)
  let plus := (HistoricalGuardSponsor.ofCover (P.cov i).pk (B.am i) sp ray r₀ r₀p iz old).along τ rs
  let minus := (HistoricalGuardSponsor.ofCover (P.cov j).pk (B.am j) sp (fun a=> -ray a) 1 (by grind only) jz
    (by funext a;change ray a= -(1* -ray a);grind only)).along τ rs
  let q := fun t=>compactSiteWeight (fun _ : Fin 1=>orthogonalResidual (fun a=>P.W (ρ t) (R0.head.p a)) (R0.head.hp t)
    (coordinates (fun a=>Z (ρ t) (A a)) (H.α (R0.σ t)))) 0
  let gd := (HistoricalGuardSponsor.ofPreparedRay R0.head H.mem
    (fun t i=>le_of_lt (H.pos (R0.σ t) i)) (fun t=>H.mass (R0.σ t))
    q (fun _=>le_of_lt (compact_weight_positive _ _)) (wz ▸ R0.wL) (v (B.D d)) c₀ c₀p R0.x cx R0.xL).along η es
  let b : Fin 1→Nat := fun _=>(B.k i+1)+(B.k j+1)
  let Aold : (u : Fin 1)→Fin (b u+1)→CentroidBlock m := fun _=>Fin.addCases A (fun _ : Fin 1=>B.D d)
  let α : Nat→(u : Fin 1)→Fin (b u+1)→R := fun t _=>H1.act.θ (H1.σ t)
  have dgM : ∀ u,B.D d≠M u := mz _ (B.da d k) (fun eq=>de (B.di eq))
  have ci a l : B.A i a≠M l := mz _ (B.dis i k (Ne.symm ki) a) (Ne.symm (B.da e i a)) l
  have cj a l : B.A j a≠M l := mz _ (B.dis j k (Ne.symm kj) a) (Ne.symm (B.da e j a)) l
  have an a l : A a≠M l := Fin.addCases (motive:=fun a=>A a≠M l)
    (fun a=>by simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using ci a l)
    (fun a=>by simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using cj a l) a
  have oldDis a l : Aold 0 a≠M l := Fin.addCases (motive:=fun a=>Aold 0 a≠M l)
    (fun a=>by simpa only [Aold,Fin.addCases_left] using an a l)
    (fun _=>by simpa only [Aold,Fin.addCases_right] using dgM l) a
  have oldGood a : good (Aold 0 a) := Fin.addCases (motive:=fun a=>good (Aold 0 a))
    (fun a=>by simpa only [Aold,Fin.addCases_left] using H.mem a)
    (fun _=>by simpa only [Aold,Fin.addCases_right] using B.dm d) a
  have oldF a u : B.F a≠Aold 0 u := Fin.addCases (motive:=fun u=>B.F a≠Aold 0 u)
    (fun a'=>by simpa only [Aold,Fin.addCases_left] using H.fdis a a')
    (fun _=>by simpa only [Aold,Fin.addCases_right] using Ne.symm (B.df d a)) u
  have cg u : ∀ a,good (core u a) := Fin.cases (motive:=fun u=>∀ a,good (core u a)) (B.am i) (fun _=>B.am j) u
  have cz u : ∀ a,ω (core u a)=0 := Fin.cases (motive:=fun u=>∀ a,ω (core u a)=0) (B.az i) (fun _=>B.az j) u
  have cn u : ∀ a l,core u a≠M l := Fin.cases (motive:=fun u=>∀ a l,core u a≠M l) ci (fun _=>cj) u
  have cp' u : ∀ a,0<coreL u a := Fin.cases (motive:=fun u=>∀ a,0<coreL u a) (B.lp i) (fun _=>B.lp j) u
  have clz u : coordinates (fun a=>v (core u a)) (coreL u)=(fun _=>0) :=
    Fin.cases (motive:=fun u=>coordinates (fun a=>v (core u a)) (coreL u)=(fun _=>0)) (B.lz i) (fun _=>B.lz j) u
  obtain ⟨out⟩ := stable_groups_after_opposed_and_guard_sponsor_six b coreAr Wτ P.W0
    (fun a b=>Lτ _ _ (P.WL a b)) Zτ P.o good sτ K P.H P.Q P.S P.G (fun t=>sp (τ t)) fr M mg MI ref act
    Aold (fun _=>oldGood) (fun _=>oldDis) (fun a b ne=>(ne (Subsingleton.elim _ _)).elim) α
    (fun t u a=>le_of_lt (H1.act.tp (H1.σ t) a)) (fun t _=>H1.act.tm (H1.σ t))
    (fun _=>H1.compact.block) (fun _=>zero) B.F B.fm B.fi
    (fun u=>mz _ (B.fa u k) (Ne.symm (B.df e u))) (fun u _=>oldF u) finite
    core cg v ω cz cn coreL cp' clz ray plus minus ci cj (B.D d) (B.dm d) (B.dz d) dgM gd an span
    (fun D h=>Lτ _ _ (P.iw D h)) (fun D h j=>Lτ _ _ (P.iv D h j))
  exact ⟨⟨fun t=>τ (out.σ t),strict_steps_compose_sequences τ out.σ rs out.ss,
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
