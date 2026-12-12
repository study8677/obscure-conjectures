import AWGNHistoricalCompactLastGuardActivationSeven
import AWGNActivatedSimplexHeadRetunePreservesHistorySeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

theorem HistoricalCompactOn.activateSelectedGuardsSeven {m n a h b : Nat}
    {W : Nat→Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin (n+7)→R}
    {L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {W0 : Fin n→Fin (n+7)→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R} {σ : Nat→Nat}
    (P : HistoricalCompactOn L W0 ω v σ) (ss : StrictSteps σ)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (ei : CoordinateIndependent E) (ew : ∀ i j,dot (W0 i) (E j)=0)
    (D : Fin b→CentroidBlock m) (dg : ∀ j,good (D j)) (da : ∀ j i,D j≠A i) (dz : ∀ j,ω (D j)=0)
    (di : CoordinateIndependent (fun j=>v (D j))) (inj : Function.Injective D)
    (de : ∀ i j,dot (E i) (v (D j))=0)
    (β : Fin b→R) (βp : ∀ j,0<β j) (wz : P.weight=0) (rep : P.val=(fun j=> -(coordinates (fun l=>v (D l)) β j)))
    (iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    ∃ J : Nat,∃ stage : ActivatedSimplexGuards W Z o good s K H Q S G fr
      (Fin.addCases A D) (joinVectors E (fun j=>v (D j))),∀ t,stage.σ t=L.σ (σ (t+J)) := by
  let τ := fun t=>L.σ (σ t)
  have ts := strict_steps_compose_sequences L.σ σ L.ss ss
  let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (L.θ (σ t))
  let Rf := fun t=>orthogonalResidual (fun i=>W (τ t) (P.block.p i)) (P.block.hp t) (U t)
  let q := fun t=>compactSiteWeight (fun _ : Fin 1=>Rf t) 0
  have z : RealConverges q 0 := wz ▸ P.limW
  have nz : ∃ j,P.val j≠0 := by
    classical
    apply Classical.byContradiction
    intro no
    have eq : P.val=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun h=>no ⟨a,h⟩))
    have mass := P.mass
    rw [eq,wz] at mass
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mass
    grind only
  have deficit j := nested_fine_macro_deficit_limit U (fun t=>Z (τ t) (D j)) Rf (fun t=>Z (τ t) (D j)) q
    (fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) (D j)) 0) K P.val (v (D j))
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>le_of_lt (compact_weight_positive _ _)) z
    (limit_along_strict_steps _ _ (dz j ▸ iw _ (dg j)) τ ts) P.limV
    (fun a=>limit_along_strict_steps _ _ (iv _ (dg j) a) τ ts)
    (P.block.external_relative (D j) (dg j) (da j))
  exact activated_simplex_head_retune_preserves_history_seven W W0 WL Z o good s K H Q S G K0 sp fr
    A ag ai E ei ew L σ ss q (fun _=>compact_weight_positive _ _) v ω D dg da dz di inj de
    P.val nz β βp rep P.global deficit iw iv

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
