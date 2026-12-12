import AWGNTwelfthCalibratedMixedPairLastLineGeometry
import AWGNPreparedHeadOrRetainedLastActivation
import AWGNStableGroupsAfterOpposedAndGuardSponsorSix
import AWGNOnePreparedHeadLastGuardDichotomy
import AWGNThreeSimplexesSecondSingletonOnHeadClosed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 33000000 in
theorem FirstMixedGuardFamilyPacket.calibrated_retained_pair_then_guard_closes {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j₀ : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : LowOneGuardInitialActivationSixResidual B i j₀ d P y} {I₀ : Fin 2→Fin B.q}
    (R0 : FirstMixedGuardFamilyPacket H I₀) (j k : Fin B.q) (ik : i≠k) (jk : j≠k)
    (rank : B.k i+1+B.k k=3) (e : Fin B.b) (ed : e≠d)
    (de : dot (v (B.D d)) (v (B.D e))=0)
    (ij : i≠j) (pair : B.k j=1)
    (iz : (P.cov i).pk.weight=0) (r₀ : R) (rp₀ : 0<r₀)
    (op₀ : ∀ a,(P.cov i).pk.val a+r₀*v (B.D d) a=0)
    (ep : 0<dot (v (B.D e)) (v (B.D e))) (K0 : 0≤K)
    (wz : R0.Ω=0) (jz : (P.cov j).pk.weight=0) (r : R) (rp : 0<r)
    (op : ∀ a,R0.x a+r*(P.cov j).pk.val a=0)
    (sp : ∀ t,0<s t) (yl : ∀ a j,RealConverges (fun t=>Z t (B.F a) j) (y a j)) :
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  classical
  let good := fun D=>D∈base
  let M := Fin.addCases (motive:=fun _=>CentroidBlock m) (B.activatesOneSites i d) (B.A j)
  let c1 := (⟨0,B.kpos j⟩ : Fin (B.k j)).succ
  let E := joinVectors (B.activatesOneProbes i d) (Fin.cases (P.cov j).pk.val
    (fun _ : Fin 1=>v (B.A j c1)))
  let T := fun a : Fin (B.k k)=>v (B.A k a.succ)
  let Q := joinVectors E T
  let G := B.D e
  obtain ⟨J⟩ := B.low_one_guard_initial_activation i j ij d P iz r₀ rp₀ op₀ K0 sp y yl
  obtain ⟨L⟩ := B.low_one_guard_initial_activation i k ik d P iz r₀ rp₀ op₀ K0 sp y yl
  have dj : dot (v (B.D d)) (P.cov j).pk.val=0 := by
    simpa only [TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using
      J.pJ (Fin.natAdd (B.k i) (0:Fin 1))
  have dk : dot (v (B.D d)) (P.cov k).pk.val=0 := by
    simpa only [TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using
      L.pJ (Fin.natAdd (B.k i) (0:Fin 1))
  obtain ⟨mg,mi,eInd,eW,shift,rawAct,whenAct⟩ := R0.calibrated_opposed_retained_pair j (Ne.symm ij) pair dj wz jz r rp op K0 sp yl
  let act := rawAct.withExactScheduleSix (fun t=>H.stage.σ (R0.σ (t+shift))) whenAct
  obtain ⟨dim,qi5,qw5,ge5,pe5,ye5,Kp,Yp⟩ := R0.calibrated_pair_last_line_geometry j k ik jk rank e ed de dk wz jz r rp op sp yl eInd eW
  let Q5 := fun a : Fin 5=>Q (Fin.cast dim.symm a)
  let p := (P.cov k).pk
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have Gm : good G := B.dm e
  have Gz : ω G=0 := B.dz e
  have gW a : dot (P.W0 a) (v G)=0 := geo.2.1 G Gm _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ Gm) a
  have gT a : dot (T a) (v G)=0 := B.ed k a.succ e
  have gD a : dot (E a) (v G)=0 := by
    have u := ge5 (Fin.cast dim (Fin.castAdd (B.k k) a))
    change dot (Q (Fin.cast dim.symm (Fin.cast dim (Fin.castAdd (B.k k) a)))) (v G)=0 at u
    rw [show Fin.cast dim.symm (Fin.cast dim (Fin.castAdd (B.k k) a))=Fin.castAdd (B.k k) a from Fin.ext rfl] at u
    simpa only [Q,joinVectors,Fin.addCases_left] using u
  let Hd := joinVectors P.W0 Q5
  have hi : CoordinateIndependent Hd := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 qi5 qw5
  have orth x (xw : ∀ a,dot (P.W0 a) x=0) (xe : ∀ a,dot (E a) x=0)
      (xt : ∀ a,dot (T a) x=0) j : dot (Hd j) x=0 := by
    refine Fin.addCases (motive:=fun j=>dot (Hd j) x=0) ?_ ?_ j
    · intro a;simpa only [Hd,joinVectors,Fin.addCases_left] using xw a
    · intro b
      simp only [Hd,joinVectors,Fin.addCases_right,Q5]
      exact Fin.addCases (motive:=fun a=>dot (Q a) x=0)
        (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using xe a)
        (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using xt a) (Fin.cast dim.symm b)
  have hdG a : dot (Hd a) (v G)=0 := Fin.addCases (motive:=fun a=>dot (Hd a) (v G)=0)
    (fun a=>by simpa only [Hd,joinVectors,Fin.addCases_left] using gW a)
    (fun a=>by simp only [Hd,joinVectors,Fin.addCases_right]; exact ge5 a) a
  have kill x xw xe xt (xg : dot (v G) x=0) : x=(fun _=>0) :=
    full_normal_guard_orthogonal_zero Hd hi
      (fun _ : Fin 1=>v G) (one_row_independent_of_positive _ ep) (fun a _=>hdG a)
      (fun a b ne=>(ne (Subsingleton.elim a b)).elim) x (orth x xw xe xt) (fun _=>xg)

  have pHd a : dot (Hd a) p.val=0 := Fin.addCases (motive:=fun a=>dot (Hd a) p.val=0)
    (fun a=>by simpa only [Hd,joinVectors,Fin.addCases_left] using p.Wval a)
    (fun a=>by simp only [Hd,joinVectors,Fin.addCases_right]; exact pe5 a) a
  have yHd a j : dot (Hd a) (y j)=0 := Fin.addCases (motive:=fun a=>dot (Hd a) (y j)=0)
    (fun a=>by simpa only [Hd,joinVectors,Fin.addCases_left] using geo.2.2 _ (B.fm j) _ (yl j) a)
    (fun a=>by simp only [Hd,joinVectors,Fin.addCases_right]; exact ye5 a j) a
  have Asep X (xi : ∀ a,X≠B.A i a) (xd : X≠B.D d) a : X≠B.activatesOneSites i d a :=
    Fin.addCases (motive:=fun a=>X≠B.activatesOneSites i d a)
      (fun a=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_left] using xi a)
      (fun _=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_right] using xd) a
  have Msep X (xi : ∀ a,X≠B.A i a) (xj : ∀ a,X≠B.A j a) (xd : X≠B.D d) a : X≠M a :=
    Fin.addCases (motive:=fun a=>X≠M a)
      (fun a=>by simpa only [M,Fin.addCases_left] using Asep X xi xd a)
      (fun a=>by simpa only [M,Fin.addCases_right] using xj a) a
  have cm a : ∀ b,B.A k a≠M b := Msep _ (B.dis k i (Ne.symm ik) a) (B.dis k j (Ne.symm jk) a) (Ne.symm (B.da d k a))
  have fm a : ∀ b,B.F a≠M b := Msep _ (B.fa a i) (B.fa a j) (Ne.symm (B.df d a))
  have gm : ∀ a,G≠M a := Msep _ (B.da e i) (B.da e j) (fun eq=>ed (B.di eq))
  let b := fun _ : Fin 1=>B.k k
  let C := fun _ : Fin 1=>B.A k
  let noDup (a b : Fin 1) (ne : a≠b) : False := ne (Subsingleton.elim a b)
  have Cnorm x xw xe (xc : ∀ (a : Fin 1) j,dot (v (C a j)) x=0) : ∀ j,dot (Hd j) x=0 :=
    orth x xw xe (fun a=>xc 0 a.succ)
  apply one_prepared_head_last_guard_dichotomy_six b P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G sp P.frame
    M mg mi E act C (fun _=>B.am k) (fun _ a=>cm a) (fun a b ne=>(noDup a b ne).elim)
    v ω (fun _=>B.az k) (fun _=>p) (fun _=>B.l k) (fun _=>B.lp k) (fun _=>B.lz k)
    B.F B.fm B.fi fm (fun a _=>B.fa a k) y yl Hd hi G Gm Gz gm ep hdG (fun a _=>pHd a) yHd
    (fun _=>Kp) Yp Cnorm P.iw P.iv ?_
  intro σ ss head τ ar atoms _α prep _M _res _x _Ω sel β βp wzLast rep stable fs
  have ts : StrictSteps τ := strict_steps_compose_sequences act.σ σ act.ss ss
  let Lτ := fun (u : Nat→R) (x : R) (l : RealConverges u x)=>limit_along_strict_steps u x l τ ts
  let Wτ := fun t=>P.W (τ t)
  let Zτ := fun t=>Z (τ t)
  let sτ := fun t=>s (τ t)
  let frτ := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ ts P.frame
  let er : Fin 2→Nat := Fin.cases ((B.k i+1)+2) b
  let pr : (a : Fin 2)→Fin (er a)→Fin (n+6)→R := Fin.cases (motive:=fun a=>Fin (er a)→Fin (n+6)→R) E (fun _=>T)
  let cols a := joinVectors (pr a) (fun _ : Fin 1=>v G)
  have need (_ : Fin 1) (z : p.weight=0) :
      Nonempty (CenteredSimplexPhysicalRates P.W P.W0 Z P.o good (B.A k) s K P.H P.Q P.S P.G P.frame v p) :=
    (P.cov k).centered P.WL P.frame (B.am k) z (B.lp k) (B.lm k) (B.lz k) (fun a=>P.iv _ (B.am k a))
  obtain ⟨stage⟩ : Nonempty (ActivatedSimplexGuards Wτ Zτ P.o good sτ K P.H P.Q P.S P.G frτ
        (appendReservedOwner (atoms sel) G) (cols sel)) :=
    prepared_head_or_retained_last_activation_six b P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G K0 sp P.frame
      M mg mi C (fun _=>B.am k) (fun _=>B.ai k) v ω (fun _=>p) need E eInd eW act σ ss head G Gm Gz gm
      (fun _=>B.da e k) ep gD (fun _=>gT) (fun _=>B.tail_independent k) P.iw P.iv sel β βp wzLast rep
  let wrap (out : StableGroupTargetWitness 2 good Zτ B.F) : StableGroupTargetWitness 2 good Z B.F :=
    ⟨fun t=>τ (out.σ t),strict_steps_compose_sequences τ out.σ ts out.ss,
      out.arity,out.A,out.ag,out.aa,out.af,out.α,out.ap,out.am,out.edges⟩
  let iwτ D (h : good D) := Lτ _ _ (P.iw D h)
  let ivτ D (h : good D) a := Lτ _ _ (P.iv D h a)
  have cases : sel=0 ∨ sel=1 := by
    exact Fin.cases (motive:=fun l=>l=0 ∨ l=1) (Or.inl rfl)
      (fun l=>Or.inr (show l.succ=(0:Fin 1).succ from congrArg Fin.succ (Subsingleton.elim l 0))) sel
  rcases cases with rfl|rfl
  · let Idx := appendReservedOwner M G
    have ig : ∀ a,good (Idx a) := Fin.addCases (motive:=fun a=>good (Idx a))
      (fun a=>by simpa only [Idx,append_reserved_owner_left] using mg a)
      (fun _=>by simpa only [Idx,append_reserved_owner_right] using Gm)
    have ii : Function.Injective Idx := append_reserved_owner_injective _ _ mi (fun a=>Ne.symm (gm a))
    have dis X (xm : ∀ a,X≠M a) (xg : X≠G) a : X≠Idx a := Fin.addCases (motive:=fun a=>X≠Idx a)
      (fun a=>by simpa only [Idx,append_reserved_owner_left] using xm a)
      (fun _=>by simpa only [Idx,append_reserved_owner_right] using xg) a
    let empty : Fin 0→CentroidBlock m := fun a=>Fin.elim0 a
    have span (x : Fin (n+6)→R) (xw : ∀ a,dot (P.W0 a) x=0) (xr : ∀ u,dot (cols 0 u) x=0) (xb : ∀ (a : Fin 1) j,dot (v (C a j)) x=0)
        (_ : ∀ a,dot (v (empty a)) x=0) : x=(fun _=>0) :=
      kill x xw (fun a=>by
        have h := xr (Fin.castAdd 1 a)
        change dot (joinVectors E (fun _ : Fin 1=>v G) (Fin.castAdd 1 a)) x=0 at h
        simpa only [joinVectors,Fin.addCases_left] using h)
        (fun a=>xb 0 a.succ) (by
          simpa only [cols,pr,Fin.cases_zero,joinVectors,Fin.addCases_right] using xr (Fin.natAdd (er 0) (0:Fin 1)))
    obtain ⟨out⟩ := stable_groups_after_last_guard_six (g:=0) b (fun _ : Fin 1=>B.k k+1)
      Wτ P.W0 (fun a j=>Lτ _ _ (P.WL a j)) Zτ P.o good sτ K P.H P.Q P.S P.G (fun t=>sp (τ t)) frτ Idx ig ii
      (cols 0) stage C (fun _=>B.am k) (fun _ a=>dis _ (cm a) (Ne.symm (B.da e k a))) (fun a b ne=>(noDup a b ne).elim)
      (fun t _=>(p.α (τ t))) (fun t _ a=>le_of_lt (p.ap (τ t) a)) (fun t _=>p.am (τ t))
      (fun a=>prep a.succ) (fun a=>stable a.succ (Fin.succ_ne_zero a))
      B.F B.fm B.fi (fun a=>dis _ (fm a) (Ne.symm (B.df e a))) (fun a _=>B.fa a k) fs
      C (fun _=>B.am k) v ω (fun _=>B.az k) (fun _ a=>dis _ (cm a) (Ne.symm (B.da e k a)))
      (fun _=>B.l k) (fun _=>B.lp k) (fun _=>B.lz k) empty
      (fun a=>Fin.elim0 a) (fun a=>Fin.elim0 a) (fun a=>Fin.elim0 a) (fun a=>Fin.elim0 a) (fun a=>Fin.elim0 a)
      span iwτ ivτ
    exact ⟨wrap out⟩
  · let Idx := appendReservedOwner (B.A k) G
    have ig : ∀ a,good (Idx a) := Fin.addCases (motive:=fun a=>good (Idx a))
      (fun a=>by simpa only [Idx,append_reserved_owner_left] using B.am k a)
      (fun _=>by simpa only [Idx,append_reserved_owner_right] using Gm)
    have ii : Function.Injective Idx := append_reserved_owner_injective _ _ (B.ai k) (fun a=>Ne.symm (B.da e k a))
    have dis X (xk : ∀ a,X≠B.A k a) (xg : X≠G) a : X≠Idx a := Fin.addCases (motive:=fun a=>X≠Idx a)
      (fun a=>by simpa only [Idx,append_reserved_owner_left] using xk a)
      (fun _=>by simpa only [Idx,append_reserved_owner_right] using xg) a
    have md a l : M a≠Idx l := dis _ (fun u=>Ne.symm (cm u a)) (Ne.symm (gm a)) l
    let m₀ := ((B.k i+1)+1)+B.k j
    let coreAr : Fin 2→Nat := Fin.cases (B.k i+1) (fun _ : Fin 1=>B.k j+1)
    let O : (a : Fin 2)→Fin (coreAr a)→CentroidBlock m := Fin.cases (motive:=fun a=>Fin (coreAr a)→CentroidBlock m)
      (B.A i) (fun _=>B.A j)
    let coeff : (a : Fin 2)→Fin (coreAr a)→R := Fin.cases (motive:=fun a=>Fin (coreAr a)→R) (B.l i) (fun _=>B.l j)
    have og a : ∀ u,good (O a u) := Fin.cases (motive:=fun a=>∀ u,good (O a u)) (B.am i) (fun _=>B.am j) a
    have oz a : ∀ u,ω (O a u)=0 := Fin.cases (motive:=fun a=>∀ u,ω (O a u)=0) (B.az i) (fun _=>B.az j) a
    have corePos a : ∀ u,0<coeff a u := Fin.cases (motive:=fun a=>∀ u,0<coeff a u) (B.lp i) (fun _=>B.lp j) a
    have oc a : coordinates (fun u=>v (O a u)) (coeff a)=(fun _=>0) :=
      Fin.cases (motive:=fun a=>coordinates (fun u=>v (O a u)) (coeff a)=(fun _=>0)) (B.lz i) (fun _=>B.lz j) a
    have od a : ∀ u l,O a u≠Idx l := Fin.cases (motive:=fun a=>∀ u l,O a u≠Idx l)
      (fun u=>dis _ (B.dis i k ik u) (Ne.symm (B.da e i u)))
      (fun _ u=>dis _ (B.dis j k jk u) (Ne.symm (B.da e j u))) a

    let ray := (P.cov j).pk.val
    let ρ := fun t=>H.stage.σ (R0.σ t)
    let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>orthogonalResidual
      (fun a=>P.W (ρ t) (R0.head.p a)) (R0.head.hp t)
      (coordinates (fun a=>Z (ρ t) (B.activatesOneSites i d a)) (H.stage.θ (R0.σ t)))) 0
    have oldEq : R0.x=(fun a=> -(r*ray a)) := by
      funext a
      have h := op a
      change R0.x a+r*ray a=0 at h
      grind only
    let plus0 := HistoricalGuardSponsor.ofPreparedRay R0.head H.mem
      (fun t a=>le_of_lt (H.stage.tp (R0.σ t) a)) (fun t=>H.stage.tm (R0.σ t)) κ
      (fun _=>le_of_lt (compact_weight_positive _ _)) (wz ▸ R0.wL) ray r rp R0.x oldEq R0.xL
    have jump : StrictSteps (fun t=>σ t+shift) := fun t=>Nat.add_lt_add_right (ss t) shift
    let plus := plus0.along (fun t=>σ t+shift) jump
    let minus := (HistoricalGuardSponsor.ofCover (P.cov j).pk (B.am j) sp (fun a=> -ray a) 1
      (by grind only) jz (by funext a;change ray a= -(1* -ray a);grind only)).along τ ts
    let D := B.D d
    have dOld : (P.cov i).pk.val=(fun a=> -(r₀*v D a)) := by
      funext a;have e := op₀ a;change (P.cov i).pk.val a+r₀*v D a=0 at e;grind only
    let gs := (HistoricalGuardSponsor.ofCover (P.cov i).pk (B.am i) sp (v D) r₀ rp₀ iz dOld).along τ ts
    have ds : ∀ l,D≠Idx l := dis _ (B.da d k) (fun eq=>ed (B.di eq).symm)
    have plusDis a l : plus.atoms a≠Idx l := Fin.addCases (motive:=fun a=>plus.atoms a≠Idx l)
      (fun a=>by simpa only [plus,plus0,HistoricalGuardSponsor.along,HistoricalGuardSponsor.ofPreparedRay,
        TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_left]
        using (show B.A i a≠Idx l from od 0 a l))
      (fun _=>by simpa only [plus,plus0,HistoricalGuardSponsor.along,HistoricalGuardSponsor.ofPreparedRay,
        TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_right] using ds l) a
    have span (x : Fin (n+6)→R) (xw : ∀ a,dot (P.W0 a) x=0) (xr : ∀ u,dot (cols 1 u) x=0)
        (xo : ∀ a u,dot (v (O a u)) x=0) (xray : dot ray x=0) (xd : dot (v D) x=0) :
        x=(fun _=>0) := by
      apply kill x xw _ _ _
      · intro a
        refine Fin.addCases (motive:=fun a=>dot (E a) x=0) ?_ ?_ a
        · intro u
          simp only [E,joinVectors,Fin.addCases_left]
          exact Fin.addCases (motive:=fun u=>dot (B.activatesOneProbes i d u) x=0)
            (fun u=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_left]
              using (show dot (v (B.A i u.succ)) x=0 from xo 0 u.succ))
            (fun _=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using xd) u
        · intro u
          simp only [E,joinVectors,Fin.addCases_right]
          exact Fin.cases (motive:=fun u=>dot (Fin.cases ray (fun _ : Fin 1=>v (B.A j c1)) u) x=0)
            xray (fun _=>xo 1 c1) u
      · intro a
        have e := xr (Fin.castAdd 1 a)
        change dot (joinVectors T (fun _ : Fin 1=>v G) (Fin.castAdd 1 a)) x=0 at e
        simpa only [joinVectors,Fin.addCases_left] using e
      · simpa only [cols,joinVectors,Fin.addCases_right] using xr (Fin.natAdd (er 1) (0:Fin 1))
    obtain ⟨out⟩ := stable_groups_after_opposed_and_guard_sponsor_six (fun _ : Fin 1=>m₀) coreAr
      Wτ P.W0 (fun a j=>Lτ _ _ (P.WL a j)) Zτ P.o good sτ K P.H P.Q P.S P.G (fun t=>sp (τ t)) frτ Idx ig ii
      (cols 1) stage (fun _=>M) (fun _=>mg) (fun _=>md) (fun a b ne=>(noDup a b ne).elim)
      (fun t _=>act.θ (σ t)) (fun t _ a=>le_of_lt (act.tp (σ t) a)) (fun t _=>act.tm (σ t))
      (fun _=>prep 0) (fun _=>stable 0 (by decide)) B.F B.fm B.fi
      (fun a=>dis _ (B.fa a k) (Ne.symm (B.df e a))) (fun a _=>fm a) fs
      O og v ω oz od coeff corePos oc ray plus minus plusDis (od 1) D (B.dm d) (B.dz d) ds gs (od 0) span iwτ ivτ
    exact ⟨wrap out⟩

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
