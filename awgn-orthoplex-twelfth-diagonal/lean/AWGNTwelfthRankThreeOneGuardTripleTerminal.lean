import AWGNTwelfthRankThreeGuardTripleLineGeometry
import AWGNPreparedHeadOrRetainedLastActivation
import AWGNStableGroupsAfterPositiveCircuitSponsorsSix

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors finSum)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 35000000 in
theorem TenthLowFamilyLabelsSixResidual.rank_three_one_guard_triple_terminal {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (d e : Fin B.b) (de : d≠e) (ep : 0<dot (v (B.D e)) (v (B.D e)))
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (tri : PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d)))
    (ind : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d))))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+6)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  classical
  let good := fun D=>D∈base
  let M := entryJoin3 (B.A i) (B.A j) (fun _ : Fin 1=>B.D d)
  let Tail := joinVectors (fun a : Fin (B.k i)=>v (B.A i a.succ)) (fun a : Fin (B.k j)=>v (B.A j a.succ))
  let E : Fin (((B.k i+B.k j)+1)+1)→Fin (n+6)→R := Fin.cases (P.cov j).pk.val (Fin.cases (v (B.D d)) Tail)
  let T := fun a : Fin (B.k k)=>v (B.A k a.succ)
  let Q := joinVectors E T
  let V : Fin 3→Fin (n+6)→R := Fin.cases (P.cov i).pk.val
      (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d)))
  let G := B.D e
  obtain ⟨WQ,QI,Mg,Mi,⟨act⟩⟩ := B.rank_three_guard_triple_first_calibrated P i j k ij ik jk d iz jz tri ind K0 sp y yl
  obtain ⟨c,cp,cz,EG,Ek,Ey,Kp,Yp⟩ := B.rank_three_guard_triple_line_geometry P i j k ik jk d e de iz jz tri y yl
  have mg : ∀ a,good (M a) := Mg
  have mi : Function.Injective M := Mi
  have eInd : CoordinateIndependent E := by
    simpa only [Q,joinVectors,Fin.addCases_left] using (independent_left_rows (n:=B.k k) Q QI)
  have eW a b : dot (P.W0 a) (E b)=0 := by
    have q := WQ a (Fin.castAdd (B.k k) b)
    simpa only [joinVectors,Fin.addCases_left] using q
  have gD : ∀ a,dot (E a) (v G)=0 := EG
  have qW a b : dot (P.W0 a) (Q b)=0 := WQ a b
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have Gm : good G := B.dm e
  have Gz : ω G=0 := B.dz e
  have gW a : dot (P.W0 a) (v G)=0 := geo.2.1 G Gm _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ Gm) a
  have gT a : dot (T a) (v G)=0 := B.ed k a.succ e
  let Gn := fun _ : Fin 1=>v G
  have gI : CoordinateIndependent Gn := one_row_independent_of_positive _ ep
  let QG := joinVectors Q Gn
  have qg b : dot (Q b) (v G)=0 := Fin.addCases (motive:=fun b=>dot (Q b) (v G)=0)
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using gD a)
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using gT a) b
  have QGI : CoordinateIndependent QG := AwgnFieldProjection.independent_orthogonal_join _ _ QI gI (fun b _=>qg b)
  have QGW a b : dot (P.W0 a) (QG b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (QG b)=0)
    (fun b=>by simpa only [QG,joinVectors,Fin.addCases_left] using qW a b)
    (fun _=>by simpa only [QG,joinVectors,Fin.addCases_right,Gn] using gW a) b
  have dl := AwgnFieldProjection.ambient_dimension_bound _ (AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 QGI QGW)
  have dim : ((B.k i+B.k j)+1+1)+B.k k=5 := by
    have L := B.kpos i
    have M := B.kpos j
    have N := B.kpos k
    change n+((((B.k i+B.k j)+1+1)+B.k k)+1)≤n+6 at dl
    omega
  let Q5 := fun a : Fin 5=>Q (Fin.cast dim.symm a)
  have qi5 : CoordinateIndependent Q5 := independent_rows_cast dim.symm _ QI
  have qw5 a b : dot (P.W0 a) (Q5 b)=0 := qW a _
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
  have hdG := orth _ gW gD gT
  have kill x xw xe xt (xg : dot (v G) x=0) : x=(fun _=>0) :=
    full_normal_guard_orthogonal_zero Hd hi
      (fun _ : Fin 1=>v G) (one_row_independent_of_positive _ ep) (fun a _=>hdG a)
      (fun a b ne=>(ne (Subsingleton.elim a b)).elim) x (orth x xw xe xt) (fun _=>xg)
  let gg := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k k)=>⟨k,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun l=>(P.cov l).pk) y yl P.iw P.iv
  let p := (P.cov k).pk
  have pT a : dot (T a) p.val=0 := by simpa only [T,p,Fin.addCases_left] using gg.2.1 a (Fin.castAdd f k)
  have yT a j : dot (T a) (y j)=0 := by simpa only [T,Fin.addCases_right] using gg.2.1 a (Fin.natAdd B.q j)
  have pHd a : dot (Hd a) p.val=0 := orth p.val p.Wval Ek pT a
  have yHd a j : dot (Hd a) (y j)=0 :=
    orth (y j) (fun a=>geo.2.2 _ (B.fm j) _ (yl j) a) (fun a=>Ey a j) (fun a=>yT a j) a
  have Msep X (xi : ∀ a,X≠B.A i a) (xj : ∀ a,X≠B.A j a) (xd : X≠B.D d) a : X≠M a := by
    refine Fin.addCases (motive:=fun a=>X≠M a) ?_ ?_ a
    · intro a
      refine Fin.addCases (motive:=fun a=>X≠M (Fin.castAdd 1 a)) ?_ ?_ a
      · intro a;simpa only [M,entryJoin3_left] using xi a
      · intro a;simpa only [M,entryJoin3_middle] using xj a
    · intro a;simpa only [M,entryJoin3_right] using xd
  have cm a : ∀ b,B.A k a≠M b := Msep _ (B.dis k i (Ne.symm ik) a) (B.dis k j (Ne.symm jk) a) (Ne.symm (B.da d k a))
  have fm a : ∀ b,B.F a≠M b := Msep _ (B.fa a i) (B.fa a j) (Ne.symm (B.df d a))
  have gm : ∀ a,G≠M a := Msep _ (B.da e i) (B.da e j) (fun eq=>de (B.di eq).symm)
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
  intro σ ss head τ ar atoms α prep _M res x Ω sel β βp wz rep stable fs
  have ts : StrictSteps τ := strict_steps_compose_sequences act.σ σ act.ss ss
  let Lτ := fun (u : Nat→R) (x : R) (l : RealConverges u x)=>limit_along_strict_steps u x l τ ts
  let Wτ := fun t=>P.W (τ t)
  let Zτ := fun t=>Z (τ t)
  let sτ := fun t=>s (τ t)
  let frτ := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ ts P.frame
  let er : Fin 2→Nat := Fin.cases (((B.k i+B.k j)+1)+1) b
  let pr : (a : Fin 2)→Fin (er a)→Fin (n+6)→R := Fin.cases (motive:=fun a=>Fin (er a)→Fin (n+6)→R) E (fun _=>T)
  let cols a := joinVectors (pr a) (fun _ : Fin 1=>v G)
  have need (_ : Fin 1) (z : p.weight=0) :
      Nonempty (CenteredSimplexPhysicalRates P.W P.W0 Z P.o good (B.A k) s K P.H P.Q P.S P.G P.frame v p) :=
    (P.cov k).centered P.WL P.frame (B.am k) z (B.lp k) (B.lm k) (B.lz k) (fun a=>P.iv _ (B.am k a))
  obtain ⟨stage⟩ : Nonempty (ActivatedSimplexGuards Wτ Zτ P.o good sτ K P.H P.Q P.S P.G frτ
        (appendReservedOwner (atoms sel) G) (cols sel)) :=
    prepared_head_or_retained_last_activation_six b P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G K0 sp P.frame
      M mg mi C (fun _=>B.am k) (fun _=>B.ai k) v ω (fun _=>p) need E eInd eW act σ ss head G Gm Gz gm
      (fun _=>B.da e k) ep gD (fun _=>gT) (fun _=>B.tail_independent k) P.iw P.iv sel β βp wz rep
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
    let m₀ := ((B.k i+1)+(B.k j+1))
    let r : Fin 2→Nat := Fin.cases (B.k i+1) (fun _ : Fin 1=>B.k j+1)
    let O : (a : Fin 2)→Fin (r a)→CentroidBlock m := Fin.cases (motive:=fun a=>Fin (r a)→CentroidBlock m)
      (B.A i) (fun _=>B.A j)
    let coeff : (a : Fin 2)→Fin (r a)→R := Fin.cases (motive:=fun a=>Fin (r a)→R) (B.l i) (fun _=>B.l j)
    have og a : ∀ u,good (O a u) := Fin.cases (motive:=fun a=>∀ u,good (O a u)) (B.am i) (fun _=>B.am j) a
    have oz a : ∀ u,ω (O a u)=0 := Fin.cases (motive:=fun a=>∀ u,ω (O a u)=0) (B.az i) (fun _=>B.az j) a
    have op a : ∀ u,0<coeff a u := Fin.cases (motive:=fun a=>∀ u,0<coeff a u) (B.lp i) (fun _=>B.lp j) a
    have oc a : coordinates (fun u=>v (O a u)) (coeff a)=(fun _=>0) :=
      Fin.cases (motive:=fun a=>coordinates (fun u=>v (O a u)) (coeff a)=(fun _=>0)) (B.lz i) (fun _=>B.lz j) a
    have od a : ∀ u l,O a u≠Idx l := Fin.cases (motive:=fun a=>∀ u l,O a u≠Idx l)
      (fun u=>dis _ (B.dis i k ik u) (Ne.symm (B.da e i u)))
      (fun _ u=>dis _ (B.dis j k jk u) (Ne.symm (B.da e j u))) a
    let pcI := (P.cov i).pk
    let pcJ := (P.cov j).pk
    have one : (0:R)<1 := by grind only
    let spI := (HistoricalGuardSponsor.ofCover pcI (B.am i) sp (fun l=> -pcI.val l) 1 one iz
      (by funext l;grind only)).along τ ts
    let spJ := (HistoricalGuardSponsor.ofCover pcJ (B.am j) sp (fun l=> -pcJ.val l) 1 one jz
      (by funext l;grind only)).along τ ts
    let Pol := fun (a : Fin 3)=>
        (∃ D : CentroidBlock m,good D ∧ ω D=0 ∧ (∀ l,D≠Idx l) ∧ v D=V a) ∨
        (∃ H : HistoricalGuardSponsor Wτ Zτ P.o good sτ K P.S (fun j=> -V a j),∀ j l,H.atoms j≠Idx l)
    have pol a : Pol a :=
      Fin.cases (motive:=Pol) (Or.inr ⟨spI,od 0⟩) (Fin.cases (motive:=fun a=>Pol a.succ)
        (Or.inr ⟨spJ,od 1⟩) (fun _=>Or.inl ⟨B.D d,B.dm d,B.dz d,dis _ (B.da d k) (fun eq=>de (B.di eq)),rfl⟩)) a
    have span (x : Fin (n+6)→R) (xw : ∀ a,dot (P.W0 a) x=0) (xr : ∀ u,dot (cols 1 u) x=0) (xo : ∀ a u,dot (v (O a u)) x=0)
        (xV : ∀ a,dot (V a) x=0) : x=(fun _=>0) := by
      apply kill x xw _ _ _
      · intro a
        refine Fin.cases (motive:=fun a=>dot (E a) x=0) (xV 1) ?_ a
        exact Fin.cases (motive:=fun a=>dot (E a.succ) x=0) (xV 2) (fun a=>Fin.addCases
          (motive:=fun a=>dot (E a.succ.succ) x=0)
          (fun a=>by simpa only [E,Fin.cases_succ,Tail,joinVectors,Fin.addCases_left] using (show dot (v (B.A i a.succ)) x=0 from xo 0 a.succ))
          (fun a=>by simpa only [E,Fin.cases_succ,Tail,joinVectors,Fin.addCases_right] using (show dot (v (B.A j a.succ)) x=0 from xo ((0:Fin 1).succ) a.succ)) a)
      · intro a
        have e := xr (Fin.castAdd 1 a)
        change dot (joinVectors T (fun _ : Fin 1=>v G) (Fin.castAdd 1 a)) x=0 at e
        simpa only [joinVectors,Fin.addCases_left] using e
      · simpa only [cols,joinVectors,Fin.addCases_right] using xr (Fin.natAdd (er 1) (0:Fin 1))
    obtain ⟨out⟩ := stable_groups_after_positive_circuit_sponsors_six (fun _ : Fin 1=>m₀) r
      Wτ P.W0 (fun a j=>Lτ _ _ (P.WL a j)) Zτ P.o good sτ K P.H P.Q P.S P.G (fun t=>sp (τ t)) frτ Idx ig ii
      (cols 1) stage (fun _=>M) (fun _=>mg) (fun _=>md) (fun a b ne=>(noDup a b ne).elim)
      (fun t _=>act.θ (σ t)) (fun t _ a=>le_of_lt (act.tp (σ t) a)) (fun t _=>act.tm (σ t))
      (fun _=>prep 0) (fun _=>stable 0 (by decide)) B.F B.fm B.fi
      (fun a=>dis _ (B.fa a k) (Ne.symm (B.df e a))) (fun a _=>fm a) fs
      O og v ω oz od coeff op oc V c cp cz pol span iwτ ivτ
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
