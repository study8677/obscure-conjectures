import AWGNAlignedCalibratedStageZeroRetainedFullSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 15000000 in
theorem HistoricalCompactOn.alignRetainedAfterExactStage
    {m n d a b e h : Nat} {W : Nat→Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {B : Fin b→CentroidBlock m}
    {E : Fin e→Fin d→R} {T : Fin h→Fin d→R}
    (L' : ActivatedSimplexGuards W Z o good s K H Q S G fr A E)
    (R' : ActivatedSimplexGuards W Z o good s K H Q S G fr B T)
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    {σ : Nat→Nat} (Y : HistoricalCompactOn R' W0 ω v σ)
    (τ : Nat→Nat) (ss : StrictSteps σ) (ts : StrictSteps τ)
    (tm : ∀ t,L'.σ t=R'.σ (σ (τ t))) (δ : Nat→Nat) (ds : StrictSteps δ) :
    let Ra := R'.alongSixResidual (fun t=>σ (τ t)) (strict_steps_compose_sequences σ τ ss ts)
    let rm t : Ra.σ t=L'.σ t := (tm t).symm
    ∃ Y' : HistoricalCompactOn (Ra.withExactScheduleSix L'.σ rm) W0 ω v δ,Y'.val=Y.val ∧ Y'.weight=Y.weight := by
  intro Ra rm
  let Ra' := Ra.withExactScheduleSix L'.σ rm
  let η := fun t=>τ (δ t)
  have es := strict_steps_compose_sequences τ δ ts ds
  let Y0 := Y.along η es
  have eq : (fun t=>R'.σ (σ (η t)))=(fun t=>L'.σ (δ t)) :=
    funext (fun t=>(tm (δ t)).symm)
  let β := fun t=>Ra'.θ (δ t)
  let packet (seq : Nat→Nat) :=
    ∃ block : PreparedBlockCrossBudget (fun t=>W (seq t)) (fun t=>Z (seq t)) o good
      (fun t=>s (seq t)) K S B β,
    let U := fun t=>coordinates (fun a=>Z (seq t) (B a)) (β t)
    let res := fun t=>orthogonalResidual (fun i=>W (seq t) (block.p i)) (block.hp t) (U t)
    let w := fun t=>compactSiteWeight (fun _ : Fin 1=>res t) 0
    RealConverges w Y.weight ∧
    (∀ i,RealConverges (fun t=>w t*res t i) (Y.val i)) ∧
    (∀ i,RealConverges (fun t=>w t*orthogonalResidual (W (seq t)) (fr.2.2.2.2.2.2.2.1 (seq t)) (U t) i) (Y.val i))
  have packet0 : packet (fun t=>R'.σ (σ (η t))) := ⟨Y0.block,Y0.limW,Y0.limV,Y0.global⟩
  obtain ⟨block,lw,lv,gl⟩ : packet (fun t=>L'.σ (δ t)) := eq ▸ packet0
  exact ⟨⟨Y.weight,Y.val,block,lw,lv,gl,Y.mass,Y.orthW,Y.orthE,Y.polar⟩,rfl,rfl⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
