import AWGNTenthAlignedDisjointGuardActivationSixResidual
import AWGNDisjointHeadsLastGuardDichotomy
import AWGNActivatedHeadAbsorbsNextSingleGuard

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def ActivatedSimplexGuards.relativeToOwnStageSix {m n d a e : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m}
    {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G} {A : Fin a→CentroidBlock m} {E : Fin e→Fin d→R}
    (act : ActivatedSimplexGuards W Z o good s K H Q S G fr A E) (σ : Nat→Nat) (ss : StrictSteps σ) :
    let τ := fun t=>act.σ (σ t)
    let ts := strict_steps_compose_sequences act.σ σ act.ss ss
    ActivatedSimplexGuards (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K H Q S G
      (physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr) A E := by
  intro τ ts
  let al := act.alongSixResidual σ ss
  exact ⟨id,(fun t=>Nat.lt_succ_self t),al.θ,al.tp,al.tm,al.rate,al.probe,al.g,al.gp,al.small,al.sr,
    al.hist,al.Cal,al.cL,al.cRoom⟩

set_option maxHeartbeats 19000000 in
theorem HistoricalCompactOn.activateRemainingGuardOnSampledBaseSix {m n a h : Nat}
    {W : Nat→Fin n→Fin (n+6)→R}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin (n+6)→R}
    {L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {W0 : Fin n→Fin (n+6)→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R} {σ : Nat→Nat}
    (P : HistoricalCompactOn L W0 ω v σ) (ss : StrictSteps σ)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (ei : CoordinateIndependent E) (ew : ∀ i j,dot (W0 i) (E j)=0)
    (D : CentroidBlock m) (dg : good D) (da : ∀ i,D≠A i) (dz : ω D=0)
    (dp : 0<dot (v D) (v D)) (de : ∀ i,dot (E i) (v D)=0)
    (β : R) (βp : 0<β) (wz : P.weight=0) (rep : P.val=(fun j=> -(β*v D j))) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    let τ := fun t=>L.σ (σ t)
    let ts := strict_steps_compose_sequences L.σ σ L.ss ss
    let F := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr
    ∃ J : Nat,∃ stage : ActivatedSimplexGuards (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K H Q S G F
      (appendReservedOwner A D) (joinVectors E (fun _ : Fin 1=>v D)),∀ t,stage.σ t=t+J := by
  intro inv iw iv τ ts F
  let Lτ := fun (x : Nat→R) (c : R) (h : RealConverges x c)=>limit_along_strict_steps x c h τ ts
  let base := L.relativeToOwnStageSix σ ss
  let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (L.θ (σ t))
  let Rf := fun t=>orthogonalResidual (fun i=>W (τ t) (P.block.p i)) (P.block.hp t) (U t)
  let q := fun t=>compactSiteWeight (fun _ : Fin 1=>Rf t) 0
  have z : RealConverges q 0 := wz ▸ P.limW
  have own j : RealConverges (fun t=>q t*Rf t j) (-(β*v D j)) := by
    rw [←congrFun rep j];exact P.limV j
  have glob j : RealConverges (fun t=>q t*orthogonalResidual (W (τ t)) (fr.2.2.2.2.2.2.2.1 (τ t)) (U t) j) (-(β*v D j)) := by
    rw [←congrFun rep j];exact P.global j
  exact activated_head_absorbs_next_single_guard_six (fun t=>W (τ t)) W0 (fun i j=>Lτ _ _ (WL i j))
    (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K H Q S G K0 (fun t=>sp (τ t)) F A ag ai E ei ew base
    id (fun t=>Nat.lt_succ_self t) q (fun _=>compact_weight_positive _ _) v ω D dg da dz dp de β βp
    glob Rf own z (P.block.external_relative D dg da)
    (fun D h=>Lτ _ _ (iw D h)) (fun D h j=>Lτ _ _ (iv D h j))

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
