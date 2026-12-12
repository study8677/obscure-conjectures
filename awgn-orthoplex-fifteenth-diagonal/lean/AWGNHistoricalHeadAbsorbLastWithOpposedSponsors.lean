import AWGNStableGroupsAfterOpposedSponsorsSix
import AWGNHistoricalCompactLastGuardActivation
import AWGNStableGroupsAfterLastGuard

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 1600000 in
theorem HistoricalCompactOn.absorb_last_guard_then_stable_opposed_sponsors_six {m n a h k f q : Nat}
    {W : Nat→Fin n→Fin (n+6)→R} {Z : Nat→CentroidBlock m→Fin (n+6)→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin (n+6)→R}
    {act : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {W0 : Fin n→Fin (n+6)→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R} {σ : Nat→Nat}
    (P : HistoricalCompactOn act W0 ω v σ) (ss : StrictSteps σ)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (ei : CoordinateIndependent E) (ew : ∀ i j,dot (W0 i) (E j)=0)
    (D : CentroidBlock m) (dg : good D) (da : ∀ i,D≠A i) (dz : ω D=0)
    (dp : 0<dot (v D) (v D)) (de : ∀ i,dot (E i) (v D)=0)
    (β : R) (βp : 0<β) (wz : P.weight=0) (rep : P.val=(fun j=> -(β*v D j)))
    (b : Fin k→Nat) (B : (i : Fin k)→Fin (b i+1)→CentroidBlock m) (bg : ∀ i j,good (B i j))
    (ba : ∀ i j u,B i j≠A u) (bd : ∀ i j,B i j≠D) (bb : ∀ i j,i≠j→∀ u w,B i u≠B j w)
    (μ : Nat→(i : Fin k)→Fin (b i+1)→R) (μp : ∀ t i j,0≤μ t i j) (μm : ∀ t i,finSum (μ t i)=1)
    (PB : ∀ i,PreparedBlockCrossBudget W Z o good s K S (B i) (fun t=>μ t i))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fd : ∀ i,F i≠D) (fb : ∀ i j k,F i≠B j k)
    (r : Fin q→Nat) (C : (i : Fin q)→Fin (r i)→CentroidBlock m)
    (cg : ∀ i j,good (C i j)) (cz : ∀ i j,ω (C i j)=0)
    (ca : ∀ i j u,C i j≠A u) (cd : ∀ i j,C i j≠D)
    (γ : (i : Fin q)→Fin (r i)→R) (γp : ∀ i j,0<γ i j)
    (γz : ∀ i,coordinates (fun j=>v (C i j)) (γ i)=(fun _=>0))
    (ray : Fin (n+6)→R) (plus : HistoricalGuardSponsor W Z o good s K S ray)
    (minus : HistoricalGuardSponsor W Z o good s K S (fun j=> -ray j))
    (pa : ∀ i j,plus.atoms i≠A j) (pd : ∀ i,plus.atoms i≠D)
    (ma : ∀ i j,minus.atoms i≠A j) (md : ∀ i,minus.atoms i≠D)
    (span : ∀ x : Fin (n+6)→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→
       dot (v D) x=0→(∀ i j,dot (v (C i j)) x=0)→dot ray x=0→x=(fun _=>0)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    let τ := fun t=>act.σ (σ t)
    (∀ i j,RealConverges (fun t=>orthogonalResidual (fun k=>W (τ t) ((PB i).p k)) ((PB i).hp (τ t))
      (coordinates (fun k=>Z (τ t) (B i k)) (μ (τ t) i)) j) 0) →
    (∀ i j,RealConverges (fun t=>Z (τ t) (F i) j) 0) →
    Nonempty (StableGroupTargetWitness (k+1) good Z F) := by
  intro inv iw iv τ b0 f0
  have ts : StrictSteps τ := strict_steps_compose_sequences act.σ σ act.ss ss
  let Lτ := fun (x : Nat→R) (u : R) (H : RealConverges x u)=>limit_along_strict_steps x u H τ ts
  let water := fun t=>W (τ t)
  let points := fun t=>Z (τ t)
  let scale := fun t=>s (τ t)
  let frame := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr
  let M := appendReservedOwner A D
  let E' := joinVectors E (fun _ : Fin 1=>v D)
  obtain ⟨_,stage,_⟩ := P.activateRemainingGuardOnSampledBaseSix ss WL K0 sp ag ai ei ew D dg da dz dp de
    β βp wz rep iw iv
  have mg j : good (M j) := Fin.addCases (motive:=fun j=>good (M j))
    (fun j=>by simpa only [M,append_reserved_owner_left] using ag j)
    (fun _=>by simpa only [M,append_reserved_owner_right] using dg) j
  have mi : Function.Injective M := append_reserved_owner_injective _ _ ai (fun i=>Ne.symm (da i))
  have sep X (xA : ∀ j,X≠A j) (xD : X≠D) j : X≠M j :=
    Fin.addCases (motive:=fun j=>X≠M j)
      (fun j=>by simpa only [M,append_reserved_owner_left] using xA j)
      (fun _=>by simpa only [M,append_reserved_owner_right] using xD) j
  have kill x xW (xE : ∀ j,dot (E' j) x=0) xC xR :
      x=(fun _=>0) :=
    span x xW (fun j=>by simpa only [E',joinVectors,Fin.addCases_left] using xE (Fin.castAdd 1 j))
      (by simpa only [E',joinVectors,Fin.addCases_right] using xE (Fin.natAdd h (0:Fin 1))) xC xR
  obtain ⟨out⟩ := stable_groups_after_opposed_sponsors_six b r water W0 (fun i j=>Lτ _ _ (WL i j)) points o good
    scale K H Q S G (fun t=>sp (τ t)) frame M mg mi E' stage B bg (fun i j=>sep _ (ba i j) (bd i j)) bb
    (fun t=>μ (τ t)) (fun t=>μp (τ t)) (fun t=>μm (τ t)) (fun i=>(PB i).alongPreparedFamily τ ts) b0
    F fg fi (fun i=>sep _ (fa i) (fd i)) fb f0 C cg v ω cz (fun i j=>sep _ (ca i j) (cd i j)) γ γp γz
    ray (plus.along τ ts) (minus.along τ ts) (fun i=>sep _ (pa i) (pd i))
    (fun i=>sep _ (ma i) (md i)) kill
    (fun D h=>Lτ _ _ (iw D h)) (fun D h j=>Lτ _ _ (iv D h j))
  exact ⟨⟨fun t=>τ (out.σ t),strict_steps_compose_sequences τ out.σ ts out.ss,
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
