import AWGNFourteenthOneGuardTwoRetainedAtMostThree
import AWGNActivatedHistoryExactSample
import AWGNHistoryRetainedOpposedWithRetainedCoverAndGuardSeven
import AWGNHistoricalCompactAsGuardSponsor
import AWGNStableGroupsAfterPositiveCircuitSponsorsSix
import AWGNHeightEightWitnessUnbase
import AWGNFourteenthAlignedDisjointGuardActivationSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_history_cover_opposed {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j k : Fin B.q) (ik : i≠k) (jk : j≠k) (d l : Fin B.b) (dl : d≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : (B.k i+1+B.k j)+B.k k=4)
    (z : Fin B.q) (L : LowOneGuardInitialActivationSevenResidual B i z d P y)
    (jd : ∀ u l,B.A j u≠B.activatesOneSites i d l)
    (kd : ∀ u l,B.A k u≠B.activatesOneSites i d l)
    (jE : ∀ a u,dot (B.activatesOneProbes i d a) (v (B.A j u))=0)
    (kE : ∀ a u,dot (B.activatesOneProbes i d a) (v (B.A k u))=0)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn L.stage P.W0 ω v σ)
    (xz : X.weight=0) (jz : (P.cov j).pk.weight=0)
    (r u : R) (rp : 0<r) (up : 0<u)
    (iz : (P.cov i).pk.weight=0)
    (initial : (P.cov i).pk.val=(fun a=> -(u*v (B.D d) a)))
    (opp : X.val=(fun a=> -(r*(P.cov j).pk.val a)))
    (jg : dot (P.cov j).pk.val (v (B.D l))=0)
    (jkP : dot (P.cov j).pk.val (P.cov k).pk.val=0)
    (jy : ∀ u,dot (P.cov j).pk.val (y u)=0) :
    let E := B.activatesOneProbes i d
    (∀ a,dot (E a) (P.cov j).pk.val=0) →
    (∀ a,dot (E a) (P.cov k).pk.val=0) →
    (∀ a,dot (E a) (v (B.D l))=0) →
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  intro E Ej Ek El
  let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
  let U := fun a : Fin (B.k k)=>v (B.A k a.succ)
  let H := joinVectors E T
  have HI : CoordinateIndependent H := AwgnFieldProjection.independent_orthogonal_join _ _
    L.pInd (B.tail_independent j) (fun a b=>jE a b.succ)
  let sel : Fin (B.k j+B.k k)→Sigma (fun a : Fin B.q=>Fin (B.k a+1)) :=
    Fin.addCases (motive:=fun _=>Sigma (fun a : Fin B.q=>Fin (B.k a+1)))
      (fun u=>⟨j,u.succ⟩) (fun u=>⟨k,u.succ⟩)
  have Jsel u : sel (Fin.castAdd (B.k k) u)=⟨j,u.succ⟩ := Fin.addCases_left u
  have Ksel u : sel (Fin.natAdd (B.k j) u)=⟨k,u.succ⟩ := Fin.addCases_right u
  have JA u : B.A (sel (Fin.castAdd (B.k k) u)).1 (sel (Fin.castAdd (B.k k) u)).2=B.A j u.succ := by rw [Jsel]
  have KA u : B.A (sel (Fin.natAdd (B.k j) u)).1 (sel (Fin.natAdd (B.k j) u)).2=B.A k u.succ := by rw [Ksel]
  have G := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    sel id (fun t=>Nat.lt_succ_self t) (fun l=>(P.cov l).pk) y yl P.iw P.iv
  have JT a b : dot (T a) (P.cov b).pk.val=0 := by
    simpa only [Fin.addCases_left,JA,T] using G.2.1 (Fin.castAdd (B.k k) a) (Fin.castAdd f b)
  have KT a b : dot (U a) (P.cov b).pk.val=0 := by
    simpa only [Fin.addCases_left,KA,U] using G.2.1 (Fin.natAdd (B.k j) a) (Fin.castAdd f b)
  have JY a b : dot (T a) (y b)=0 := by
    simpa only [Fin.addCases_right,JA,T] using G.2.1 (Fin.castAdd (B.k k) a) (Fin.natAdd B.q b)
  have KY a b : dot (U a) (y b)=0 := by
    simpa only [Fin.addCases_right,KA,U] using G.2.1 (Fin.natAdd (B.k j) a) (Fin.natAdd B.q b)
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have w D (dg : D∈base) a : dot (P.W0 a) (v D)=0 := geo.2.1 _ dg _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) a
  have HW a b : dot (P.W0 a) (H b)=0 :=
    Fin.addCases (motive:=fun b=>dot (P.W0 a) (H b)=0)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_left] using L.pW a b)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_right,T] using w _ (B.am j b.succ) a) b
  have HJ b : dot (H b) (P.cov j).pk.val=0 :=
    Fin.addCases (motive:=fun b=>dot (H b) (P.cov j).pk.val=0)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_left] using Ej b)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_right] using JT b j) b
  have HK b : dot (H b) (P.cov k).pk.val=0 :=
    Fin.addCases (motive:=fun b=>dot (H b) (P.cov k).pk.val=0)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_left] using Ek b)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_right] using JT b k) b
  have HY a b : dot (H a) (y b)=0 :=
    Fin.addCases (motive:=fun a=>dot (H a) (y b)=0)
      (fun a=>by simpa only [H,joinVectors,Fin.addCases_left] using L.pY a b)
      (fun a=>by simpa only [H,joinVectors,Fin.addCases_right] using JY a b) a
  have HT a b : dot (H a) (U b)=0 :=
    Fin.addCases (motive:=fun a=>dot (H a) (U b)=0)
      (fun a=>by simpa only [H,joinVectors,Fin.addCases_left,U] using kE a b.succ)
      (fun a=>by simpa only [H,joinVectors,Fin.addCases_right,T,U] using B.ao j k jk a.succ b.succ) a
  have ext a : B.D l≠B.activatesOneSites i d a :=
    Fin.addCases (motive:=fun a=>B.D l≠B.activatesOneSites i d a)
      (fun a=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.da l i a)
      (fun _=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using fun e=>dl (B.di e.symm)) a
  have Hd a : dot (H a) (v (B.D l))=0 :=
    Fin.addCases (motive:=fun a=>dot (H a) (v (B.D l))=0)
      (fun a=>by simpa only [H,joinVectors,Fin.addCases_left] using El a)
      (fun a=>by simpa only [H,T,joinVectors,Fin.addCases_right] using B.ed j a.succ l) a
  let ρ := fun t=>L.stage.σ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences L.stage.σ σ L.stage.ss ss
  let ps := P.rebase ρ rs
  let zs := fun t=>Z (ρ t)
  let Ss := fun t=>s (ρ t)
  have spp t : 0<Ss t := sp (ρ t)
  let act : ActivatedSimplexGuards ps.W zs ps.o (fun D=>D∈base) Ss K ps.H ps.Q ps.S ps.G ps.frame
    (B.activatesOneSites i d) E := L.stage.exactSample σ ss
  let xp : HistoricalCompactOn act ps.W0 ω v id := X.exactSample ss
  have center a (zz : (ps.cov a).pk.weight=0) :=
    (ps.cov a).centered ps.WL ps.frame (B.am a) zz (B.lp a) (B.lm a) (B.lz a) (fun t j=>ps.iv _ (B.am a t) j)
  obtain ⟨rates⟩ := center j jz
  have gn : ∃ a,v (B.D l) a≠0 := by
    apply Classical.byContradiction
    intro no
    have z : v (B.D l)=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun e=>no ⟨a,e⟩))
    have ind : CoordinateIndependent (fun _ : Fin 1=>v (B.D l)) :=
      independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd (fun _=>l) (fun _ _ _=>Subsingleton.elim _ _)
    rw [z] at ind
    have C := ind (fun _=>1) (fun j=>by simp only [AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]) 0
    grind only
  have make : Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) zs B.F (f+1)) ∨
      Nonempty (TwoMacroSubtargetWitness base zs B.F (f+1)) ∨ OneMacroTerminalSevenResidual base zs B.F (f+1) := by
    refine history_retained_opposed_with_retained_cover_and_guard_seven act id strictStepsIdentity xp
      (ps.cov j).pk rates Fin.succ (fun _=>rfl) L.mem (B.am j) L.inj (B.ai j)
      (fun a b=>Ne.symm (jd b a)) 0 0 K0 spp ps.WL ps.iw ps.iv r rp xz jz opp HI HW HJ
      (B.A k) (B.am k) (B.ai k) kd (B.dis k j (Ne.symm jk)) (B.az k) (B.l k) (B.lp k) (B.lz k)
      (ps.cov k).pk (center k) (B.D l) (B.dm l) (B.dz l) ext (B.da l j) (B.da l k) gn jg Hd
      (fun j=>B.ed k j.succ l)
      B.F B.fm B.fi L.fdis (fun a b=>B.fa a j b) (fun a b=>B.fa a k b) (B.df l)
      y (fun a j=>limit_along_strict_steps _ _ (yl a j) ρ rs) jy HY (by omega)
      (B.tail_independent k) (fun a b=>w _ (B.am k b.succ) a)
      (fun a=>(dot_comm _ _).trans (KT a j)) HT jkP HK (fun a=>KT a k) KY ?_
    intro R0 δ PB ds
    let η := fun t=>R0.σ (δ t)
    have es : StrictSteps η := strict_steps_compose_sequences R0.σ δ R0.ss ds
    let D := B.D l
    let q := (ps.cov j).pk.val
    have apart t (tk : t≠k) a b : B.A t a≠appendReservedOwner (B.A k) D b :=
      Fin.addCases (motive:=fun b=>B.A t a≠appendReservedOwner (B.A k) D b)
        (fun b=>by simpa only [append_reserved_owner_left] using B.dis t k tk a b)
        (fun _=>by simpa only [append_reserved_owner_right] using Ne.symm (B.da l t a)) b
    have as0 a b : B.activatesOneSites i d a≠appendReservedOwner (B.A k) D b := by
      refine Fin.addCases (motive:=fun b=>B.activatesOneSites i d a≠appendReservedOwner (B.A k) D b)
        (fun b=>by simpa only [append_reserved_owner_left] using Ne.symm (kd b a))
        (fun _=>by simpa only [append_reserved_owner_right] using Ne.symm (ext a)) b
    have dsep b : B.D d≠appendReservedOwner (B.A k) D b :=
      Fin.addCases (motive:=fun b=>B.D d≠appendReservedOwner (B.A k) D b)
        (fun b=>by simpa only [append_reserved_owner_left] using B.da d k b)
        (fun _=>by simpa only [append_reserved_owner_right] using fun h=>dl (B.di h)) b
    have qq : q=(fun a=> -((1:R)*(-q a))) := by funext a;grind only
    let sat := HistoricalGuardSponsor.ofCover (ps.cov j).pk (B.am j) spp (fun a=> -q a) 1 (by grind only) jz qq
    let old := xp.asGuardSponsor L.mem q r rp xz opp
    let fi := HistoricalGuardSponsor.ofCover (ps.cov i).pk (B.am i) spp (v (B.D d)) u up iz initial
    have qo := PB.noReturnFromSponsor spp q (old.along η es) as0
      (PB.polarOfDisjointCompactSponsor spp q (sat.along η es) (apart j jk))
    have gd := PB.noReturnFromSponsor spp (v (B.D d)) (fi.along η es) (apart i ik)
      (PB.polar _ (B.dm d) dsep (B.dz d))
    have ti := PB.orthogonalPositiveCore (B.A i) (B.am i) (B.az i) (apart i ik) (B.l i) (B.lp i) (B.lz i)
    have tj := PB.orthogonalPositiveCore (B.A j) (B.am j) (B.az j) (apart j jk) (B.l j) (B.lp j) (B.lz j)
    refine ⟨qo,fun a=>?_⟩
    exact Fin.addCases (motive:=fun b=>dot (H b) PB.val=0)
      (fun b=>Fin.addCases (motive:=fun b=>dot (H (Fin.castAdd (B.k j) b)) PB.val=0)
        (fun b=>by simpa only [H,E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using ti b.succ)
        (fun _=>by simpa only [H,E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left,Fin.addCases_right] using gd) b)
      (fun b=>by simpa only [H,T,joinVectors,Fin.addCases_right] using tj b.succ) a
  cases make with
  | inl w =>
    obtain ⟨w⟩ := w
    exact Or.inl ⟨w.unbase rs⟩
  | inr q =>
    cases q with
    | inl w =>
      obtain ⟨w⟩ := w
      exact Or.inr (Or.inl ⟨w.unbase ρ rs⟩)
    | inr win => exact Or.inr (Or.inr (win.unbase rs))

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
