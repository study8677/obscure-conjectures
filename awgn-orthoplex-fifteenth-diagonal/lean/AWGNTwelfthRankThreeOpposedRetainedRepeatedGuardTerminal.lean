import AWGNTwelfthRankThreeOpposedRetainedOneGuardRoutes
import AWGNHistoricalHeadAbsorbLastWithOpposedSponsors
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 2500000 in
theorem RankThreeRetainedAfterOneGuardPacket.repeated_retained_absorbs_last {m n f h : Nat}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {base : List (CentroidBlock m)} {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {k : Fin B.q}
    {R0 : RankThreeOpposedTwoGuardPacket H (fun _=>k)} {d : Fin B.b}
    (H1 : RankThreeRetainedAfterOneGuardPacket R0 d) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3)
    (qd : ∀ a,dot (P.cov j).pk.val (v (B.D a))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (e : Fin B.b) (de : d≠e) (ort : dot (v (B.D d)) (v (B.D e))=0)
    (dp : 0<dot (v (B.D d)) (v (B.D d))) (ep : 0<dot (v (B.D e)) (v (B.D e)))
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r₀ : R) (r₀p : 0<r₀) (old : (P.cov i).pk.val=(fun a=> -(r₀*(P.cov j).pk.val a)))
    (wz : H1.compact.weight=0) (c : R) (cp : 0<c)
    (cx : H1.compact.val=(fun u=> -(c*v (B.D e) u))) :
    let τ := fun t=>R0.σ (H1.act.σ (H1.σ t))+H.J
    let V := fun t=>coordinates (fun a=>Z (τ t) (B.opposedSites i j a)) (H.α (R0.σ (H1.act.σ (H1.σ t))))
    let T := fun t=>orthogonalResidual (fun a=>P.W (τ t) (R0.head.p a)) (R0.head.hp (H1.act.σ (H1.σ t))) (V t)
    (∀ a,RealConverges (fun t=>T t a) 0) →
    (∀ u a,RealConverges (fun t=>Z (τ t) (B.F u) a) 0) →
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  intro τ V T zero finite
  classical
  let good := fun D=>D∈base
  let A := B.opposedSites i j
  let C := B.A k
  let D := v (B.D e)
  let E := B.opposedProbes i j (P.cov j).pk.val
  let ρ := fun t=>R0.σ t+H.J
  have rsρ : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
  let Lρ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ρ rsρ
  let S := fun t=>sp (ρ t)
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
  let A1 : Fin ((B.k k+1)+1)→CentroidBlock m := Fin.addCases C (fun _ : Fin 1=>B.D d)
  let E1 := joinVectors tail (fun _ : Fin 1=>v (B.D d))
  have ai : Function.Injective A1 := fin_join_injective_disjoint C (fun _ : Fin 1=>B.D d) (B.ai k)
    (fun _ _ _=>Subsingleton.elim _ _) (fun a _=>Ne.symm (B.da d k a))
  have ag a : good (A1 a) := Fin.addCases (motive:=fun a=>good (A1 a))
    (fun a=>by simpa only [A1,Fin.addCases_left] using B.am k a)
    (fun _=>by simpa only [A1,Fin.addCases_right] using B.dm d) a
  have E1i : CoordinateIndependent E1 := AwgnFieldProjection.independent_orthogonal_join _ _
    (B.tail_independent k) (one_row_independent_of_positive _ dp) (fun a _=>B.ed k a.succ d)
  have E1w u a : dot (P.W0 u) (E1 a)=0 := Fin.addCases (motive:=fun a=>dot (P.W0 u) (E1 a)=0)
    (fun a=>by simpa only [E1,joinVectors,Fin.addCases_left] using tW u a)
    (fun _=>by simpa only [E1,joinVectors,Fin.addCases_right] using
      (geom.2.1 _ (B.dm d) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
        (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm d)) u)) a
  have Ee a : dot (E1 a) D=0 := Fin.addCases (motive:=fun a=>dot (E1 a) D=0)
    (fun a=>by simpa only [E1,joinVectors,Fin.addCases_left,tail,C,D] using B.ed k a.succ e)
    (fun _=>by simpa only [E1,joinVectors,Fin.addCases_right,D] using ort) a
  have sep X (xC : ∀ a,X≠C a) (xd : X≠B.D d) a : X≠A1 a :=
    Fin.addCases (motive:=fun a=>X≠A1 a)
      (fun a=>by simpa only [A1,Fin.addCases_left] using xC a)
      (fun _=>by simpa only [A1,Fin.addCases_right] using xd) a
  have eA := sep _ (B.da e k) (fun eq=>de (B.di eq.symm))
  have iA a := sep _ (B.dis i k (Ne.symm ki) a) (Ne.symm (B.da d i a))
  have jA a := sep _ (B.dis j k (Ne.symm kj) a) (Ne.symm (B.da d j a))
  have coreA u : ∀ a b,core u a≠A1 b := Fin.cases (motive:=fun u=>∀ a b,core u a≠A1 b) iA (fun _=>jA) u
  have coreD u : ∀ a,core u a≠B.D e := Fin.cases (motive:=fun u=>∀ a,core u a≠B.D e)
    (fun a=>Ne.symm (B.da e i a)) (fun _ a=>Ne.symm (B.da e j a)) u
  have cg u : ∀ a,good (core u a) := Fin.cases (motive:=fun u=>∀ a,good (core u a)) (B.am i) (fun _=>B.am j) u
  have cz u : ∀ a,ω (core u a)=0 := Fin.cases (motive:=fun u=>∀ a,ω (core u a)=0) (B.az i) (fun _=>B.az j) u
  have cpos u : ∀ a,0<coreL u a := Fin.cases (motive:=fun u=>∀ a,0<coreL u a) (B.lp i) (fun _=>B.lp j) u
  have clz u : coordinates (fun a=>v (core u a)) (coreL u)=(fun _=>0) :=
    Fin.cases (motive:=fun u=>coordinates (fun a=>v (core u a)) (coreL u)=(fun _=>0)) (B.lz i) (fun _=>B.lz j) u
  have ba a u : A a≠A1 u := Fin.addCases (motive:=fun a=>A a≠A1 u)
    (fun a=>by simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using iA a u)
    (fun a=>by simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using jA a u) a
  have be a : A a≠B.D e := Fin.addCases (motive:=fun a=>A a≠B.D e)
    (fun a=>by simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using Ne.symm (B.da e i a))
    (fun a=>by simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using Ne.symm (B.da e j a)) a
  have full (x : Fin (n+6)→R) xW (xE : ∀ a,dot (E1 a) x=0) xe
      (xc : ∀ i j,dot (v (core i j)) x=0) xR : x=(fun _=>0) :=
    span x xW (fun u=>Fin.addCases (motive:=fun u=>dot (ref u) x=0)
      (fun a=>by simpa only [ref,joinVectors,Fin.addCases_left,E1] using xE (Fin.castAdd 1 a))
      (fun _=>by simpa only [ref,joinVectors,Fin.addCases_right,D] using xe) u)
      xc xR (by simpa only [E1,joinVectors,Fin.addCases_right] using xE (Fin.natAdd (B.k k) (0:Fin 1)))
  let plus := (HistoricalGuardSponsor.ofCover (P.cov i).pk (B.am i) sp ray r₀ r₀p iz old).along ρ rsρ
  let minus := (HistoricalGuardSponsor.ofCover (P.cov j).pk (B.am j) sp (fun a=> -ray a) 1
    (by grind only) jz (by funext a;change ray a= -(1* -ray a);grind only)).along ρ rsρ
  obtain ⟨out⟩ := H1.compact.absorb_last_guard_then_stable_opposed_sponsors_six H1.ss
    (fun a b=>Lρ _ _ (P.WL a b)) K0 S ag ai E1i E1w (B.D e) (B.dm e) eA (B.dz e) ep Ee c cp wz cx
    (fun _ : Fin 1=>B.k i+1+B.k j) (fun _=>A) (fun _=>H.mem) (fun _=>ba) (fun _=>be)
    (fun _ _ ne=>(ne (Subsingleton.elim _ _)).elim)
    (fun t _=>H.α (R0.σ t)) (fun t _ a=>le_of_lt (H.pos (R0.σ t) a)) (fun t _=>H.mass (R0.σ t))
    (fun _=>R0.head) B.F B.fm B.fi (fun u=>sep _ (B.fa u k) (Ne.symm (B.df d u))) (fun u=>Ne.symm (B.df e u))
    (fun u _=>H.fdis u) coreAr core cg cz coreA coreD coreL cpos clz ray plus minus iA
    (fun a=>Ne.symm (B.da e i a)) jA (fun a=>Ne.symm (B.da e j a)) full
    (fun D h=>Lρ _ _ (P.iw D h)) (fun D h j=>Lρ _ _ (P.iv D h j)) (fun _=>zero) finite
  exact ⟨⟨fun t=>ρ (out.σ t),strict_steps_compose_sequences ρ out.σ rsρ out.ss,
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
