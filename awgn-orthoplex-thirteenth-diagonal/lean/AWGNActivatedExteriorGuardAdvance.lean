import AWGNExteriorProbeHistory
import AWGNActivatedSimplexHeadRetunePreservesHistory
import AWGNHistoricalCompactLastGuardActivation

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 26000000 in
theorem HistoricalCompactOn.advance_with_exterior_guard_aggregate_six {m n a h b : Nat}
    {W : Nat→Fin n→Fin (n+6)→R} {W0 : Fin n→Fin (n+6)→R}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin (n+6)→R}
    {L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R} {σ : Nat→Nat}
    (P : HistoricalCompactOn L W0 ω v σ) (ss : StrictSteps σ)
    (old : ExteriorProbeHistory fr W0 ω v L.σ A E)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (EI : CoordinateIndependent E) (EW : ∀ i j,dot (W0 i) (E j)=0)
    (D : Fin b→CentroidBlock m) (dg : ∀ i,good (D i)) (dz : ∀ i,ω (D i)=0)
    (da : ∀ i j,D i≠A j) (di : Function.Injective D)
    (DI : CoordinateIndependent (fun i=>v (D i))) (ED : ∀ i j,dot (E i) (v (D j))=0)
    (γ : Fin b→R) (γp : ∀ i,0<γ i) (wz : P.weight=0)
    (opp : P.val=(fun j=> -(coordinates (fun k=>v (D k)) γ j)))
    (iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    ∃ J : Nat,∃ L' : ActivatedSimplexGuards W Z o good s K H Q S G fr
        (Fin.addCases A D) (joinVectors E (fun j=>v (D j))),
      (∀ t,L'.σ t=L.σ (σ (t+J))) ∧
      ExteriorProbeHistory fr W0 ω v L'.σ (Fin.addCases A D) (joinVectors E (fun j=>v (D j))) := by
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let Lτ := fun (U : Nat→R) (a : R) (h : RealConverges U a)=>limit_along_strict_steps U a h τ ts
  let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (L.θ (σ t))
  let P0 := fun t=>orthogonalResidual (fun i=>W (τ t) (P.block.p i)) (P.block.hp t) (U t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P0 t) 0
  let e := fun i=>v (D i)
  let β := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) (D i)) 0
  have wg : RealConverges w 0 := wz ▸ P.limW
  have xnz : ∃ j,P.val j≠0 := by
    apply Classical.byContradiction
    intro no
    have h : P.val=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun e=>no ⟨j,e⟩))
    have m := P.mass
    rw [wz,h] at m
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at m
    grind only
  have defic i := nested_fine_macro_deficit_limit U (fun t=>Z (τ t) (D i)) P0 (fun t=>Z (τ t) (D i))
    w (fun t=>β t i) K P.val (e i) (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>le_of_lt (compact_weight_positive _ _)) wg (Lτ _ _ (dz i ▸ iw _ (dg i))) P.limV
    (fun j=>Lτ _ _ (iv _ (dg i) j)) (P.block.external_relative _ (dg i) (da i))
  obtain ⟨J,L',sched⟩ := activated_simplex_head_retune_preserves_history_six W W0 WL Z o good s K H Q S G K0 sp fr
    A ag ai E EI EW L σ ss w (fun _=>compact_weight_positive _ _) v ω D dg da dz DI di ED P.val xnz γ γp opp
    P.global defic iw iv
  let sponsor := HistoricalGuardSponsor.ofPreparedRay P.block ag (fun t j=>le_of_lt (L.tp (σ t) j))
    (fun t=>L.tm (σ t)) w (fun _=>le_of_lt (compact_weight_positive _ _)) wg
    (coordinates e γ) 1 (by grind only) P.val (by simpa only [Lean.Grind.Semiring.one_mul] using opp) P.limV
  have hist : ExteriorProbeHistory fr W0 ω v τ (Fin.addCases A D) (joinVectors E e) := ExteriorProbeHistory.appendSponsoredAggregate (ExteriorProbeHistory.along old σ ss) D dg dz γ γp sponsor (fun i=>⟨i,rfl⟩) sp
  have hist' : ExteriorProbeHistory fr W0 ω v (fun t=>τ (t+J)) (Fin.addCases A D) (joinVectors E e) := ExteriorProbeHistory.along hist (fun t=>t+J) (fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J)
  exact ⟨J,L',sched,(funext sched).symm ▸ hist'⟩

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
