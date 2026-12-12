import AWGNCompactPreparedExternalGuardFive
import AWGNTenthBothDivergentSupportGeometry
import AWGNTenthTwoPairsThreeRegularSubsetHistorical

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def PreparedBlockCrossBudget.toZero {m n d a : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R}
    {K S : R} {A : Fin a→CentroidBlock m} {γ : Nat→Fin a→R}
    (P : PreparedBlockCrossBudget W Z o good s K S A γ)
    (zero : ∀ j,RealConverges (fun t=>orthogonalResidual (fun i=>W t (P.p i)) (P.hp t)
      (coordinates (fun i=>Z t (A i)) (γ t)) j) 0) :
    ZeroMergedBlockCrossPacket W Z o good s K S A γ :=
  ⟨P.r,P.p,P.loc,P.po,P.hp,zero,P.loss,P.axis,P.coeff,P.loss0,P.axis0,P.coeff0,
    P.lossL,P.axisL,P.coeffL,P.ext,P.ax,P.budget⟩

def TwoPairsThreeRegularDivergentPacket.along {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : TwoPairsThreeRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : TwoPairsThreeRegularDivergentPacket base ω v L F y Z s K) (σ : Nat→Nat) (ss : StrictSteps σ) :
    TwoPairsThreeRegularDivergentPacket base ω v L F y (fun t=>Z (σ t)) (fun t=>s (σ t)) K := by
  let M := fun (u : Nat→R) (a : R) (h : RealConverges u a)=>limit_along_strict_steps u a h σ ss
  exact ⟨(fun t=>P.W (σ t)),P.W0,(fun i j=>M _ _ (P.WL i j)),P.o,P.H,P.Q,P.Sa,P.Ga,
    physical_mixed_frame_along_strict_steps _ _ _ _ _ _ _ _ _ _ σ ss P.frame,
    (fun i=>(P.pk i).rebase σ ss),P.c,P.cp,P.op,(fun D h=>M _ _ (P.iw D h)),(fun D h j=>M _ _ (P.iv D h j)),
    (fun i j=>M _ _ (P.yf i j)),P.b,P.b0,P.be,P.sep,P.route⟩

set_option maxHeartbeats 18500000 in
theorem TwoPairsThreeRegularDivergentPacket.full_cover_one_lane {m n f b : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : TwoPairsThreeRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : TwoPairsThreeRegularDivergentPacket base ω v L F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (mass : ∀ D∈base,ω D+coordSize (v D)=1)
    (r q : Fin 2) (rq : r≠q) (wz : (P.pk r).weight=0) (zq : (P.pk q).weight=0)
    (pick : Fin b→Fin 3) (pi : Function.Injective pick)
    (coef : Fin b→R) (act : ∀ a,0<coef a)
    (aRep : (P.pk r).val=(fun j=> -(coordinates (fun a=>v (L.D (pick a))) coef j)))
    (c : Fin 3→R) (c0 : ∀ a,0≤c a) (qRep : (P.pk q).val=(fun j=> -(coordinates (fun a=>v (L.D a)) c j)))
    (cover : ∀ a,(∃ i,pick i=a) ∨ 0<c a) :
    let A := pairRegularSites (L.A r) (fun i=>L.D (pick i))
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ γ : Nat→Fin (2+b)→R,
      (∀ t i,0<γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      Nonempty (ZeroMergedBlockCrossPacket (fun t=>P.W (σ t)) (fun t=>Z (σ t)) P.o
        (fun D=>D∈base) (fun t=>s (σ t)) K P.Sa A γ) := by
  classical
  intro A
  let a := v (L.A r 0)
  let E : Fin (b+1)→Fin (n+5)→R := Fin.cases (fun j=>a j/dot a a) (fun i=>v (L.D (pick i)))
  obtain ⟨J,γ,gp,gm,rate,probe,_⟩ := P.activate_regular_subset_history K0 sp sL mass r wz pick pi coef act aRep
  let τ := fun t=>t+J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let Pτ := P.along τ ts
  let good := fun D=>D∈base
  let D := fun i=>L.D (pick i)
  have di : Function.Injective D := fun i j H=>pi (L.di H)
  have ag i : good (A i) := Fin.addCases (m:=2) (n:=b)
    (fun i=>by simpa only [A,pairRegularSites,Fin.addCases_left] using L.am r i)
    (fun i=>by simpa only [A,pairRegularSites,Fin.addCases_right] using L.dm (pick i)) i
  have ai : Function.Injective A := fin_join_injective_disjoint (L.A r) D (L.ai r) di
    (fun i j=>Ne.symm (L.ad (pick j) r i))
  have dis (B : CentroidBlock m) (x : ∀ i,B≠L.A r i) (y : ∀ i,B≠D i) : ∀ i,B≠A i :=
    Fin.addCases (m:=2) (n:=b) (motive:=fun i=>B≠A i)
      (fun i=>by simpa only [A,pairRegularSites,Fin.addCases_left] using x i)
      (fun i=>by simpa only [A,pairRegularSites,Fin.addCases_right] using y i)
  have bA i : ∀ j,L.A q i≠A j := dis _ (L.aa q r (Ne.symm rq) i) (fun j=>Ne.symm (L.ad (pick j) q i))
  obtain ⟨k,p,loc,po,pi',co,_,hp⟩ :=
    selected_union_owner_frame Pτ.W Pτ.frame.2.2.2.2.2.2.2.1 P.o A (fun i : Fin 0=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  let pc := simplex_covering_from_opposite_pair_five (Pτ.pk q) (P.c q) (P.op q)
  obtain ⟨σ,ss,Ω,x,wL,xL,_,xM,xW,xE,pol,guard,B,prEq⟩ :=
    compact_merge_against_external_guard_five Pτ.W P.W0 Pτ.WL (fun t=>Z (τ t)) P.o good
      (fun t=>s (τ t)) K P.H P.Q P.Sa P.Ga (fun t=>sp (τ t)) Pτ.frame
      A ag (fun _ _ h=>ai h) p loc pi' po co hp γ gp gm rate E (L.A q) (L.am q) bA v ω pc zq
      probe Pτ.iw Pτ.iv
  have aPos : 0<dot a a := by
    apply centroid_heavy_self_positive
    have T := mass _ (L.am r 0)
    rwa [L.az,AwgnFieldToolkit.zero_add] at T
  have xA i : dot (v (L.A i 0)) x=0 := by
    rcases two_polar_label_covers r i with h|h
    · rw [h]
      have H := xE 0
      change dot (fun j=>a j/dot a a) x=0 at H
      have e : (fun j=>a j/dot a a)=(fun j=>(1/dot a a)*a j) := by funext j;grind only
      rw [e,dot_scale_left_real] at H
      have C := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show dot a a≠0 by grind only)
      have D := congrArg (fun g:R=>g*dot a a) H
      change dot a x=0
      grind only
    · have qr : q=other_polar_label r := by
        rcases two_polar_label_covers r q with hq|hq
        · exact False.elim (rq hq.symm)
        · exact hq
      rw [h,←qr]
      exact positive_dependency_polar_is_orthogonal (fun i=>v (L.A q i)) (L.l q) (L.lp q) (L.lz q) x
        (fun i=>pol _ (L.am q i) (bA i) (L.az q i)) 0
  have polD i : dot (v (L.D i)) x≤0 := by
    by_cases I : ∃ j,pick j=i
    · obtain ⟨j,h⟩ := I
      have z : dot (v (L.D i)) x=0 := by rw [←h];exact xE j.succ
      rw [z];exact AwgnFieldToolkit.le_refl
    · exact pol _ (L.dm i) (dis _ (L.ad i r) (fun j h=>I ⟨j,(L.di h).symm⟩)) (L.dz i)
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.Sa P.Ga P.frame
  have norm D (dg : good D) i : dot (P.W0 i) (v D)=0 :=
    geom.2.1 _ dg _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) i
  have x0 : x=(fun _=>0) := by
    apply two_pair_three_polar_full_span P.W0 (fun i=>v (L.A i 0)) (fun i=>v (L.D i)) geom.1 L.ee L.dd
      (fun i j=>norm _ (L.am j 0) i) (fun i j=>norm _ (L.dm j) i) L.eo x xW xA
    intro i
    rcases cover i with ⟨j,h⟩|ip
    · rw [←h];exact xE j.succ
    · exact polar_guard_blocks_every_positive_coordinate (fun i=>v (L.D i)) c x (P.pk q).val c0 qRep polD guard i ip
  have Ω1 : Ω=1 := by
    rw [x0] at xM
    have Z : coordSize (fun _ : Fin (n+5)=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
    rwa [Z,AwgnFieldToolkit.add_zero] at xM
  have zero j : RealConverges (fun t=>orthogonalResidual (fun i=>P.W (τ (σ t)) (B.p i)) (B.hp t)
      (coordinates (fun i=>Z (τ (σ t)) (A i)) (γ (σ t))) j) 0 := by
    have Q : RealConverges _ 1 := Ω1 ▸ wL
    have J := xL j
    rw [congrFun x0 j] at J
    have M := recovery_limit_when_weight_positive _ _ _ _ (show (0:R)<1 by grind only) Q J
    have goalEq : (fun t=>orthogonalResidual (fun i=>P.W (τ (σ t)) (B.p i)) (B.hp t)
      (coordinates (fun i=>Z (τ (σ t)) (A i)) (γ (σ t))) j) = _ :=
      funext (fun t=>congrFun (prEq t) j)
    rw [goalEq]
    simpa only [show (0:R)/1=0 by grind only] using M
  exact ⟨(fun t=>τ (σ t)), strict_steps_compose_sequences τ σ ts ss,(fun t=>γ (σ t)),
    (fun t=>gp (σ t)),(fun t=>gm (σ t)),⟨B.toZero zero⟩⟩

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
