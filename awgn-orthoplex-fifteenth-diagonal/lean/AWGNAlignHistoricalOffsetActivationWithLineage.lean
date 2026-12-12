import AWGNTwoHistoryCompactAlignment

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)

theorem align_historical_offset_activation_with_lineage {m n d a b e h : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m}
    {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {B : Fin b→CentroidBlock m}
    {E : Fin e→Fin d→R} {D : Fin h→Fin d→R}
    (L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E)
    (J : ActivatedSimplexGuards W Z o good s K H Q S G fr B D)
    (offset : Nat) (shift : ∀ t,J.σ t=t+offset)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L W0 ω v σ) :
    ∃ L' : ActivatedSimplexGuards W Z o good s K H Q S G fr A E,
      ∃ J' : ActivatedSimplexGuards W Z o good s K H Q S G fr B D,
      (∀ t,J'.σ t=L'.σ t) ∧
      (∃ φ : Nat→Nat,StrictSteps φ ∧ ∀ t,L'.σ t=L.σ (σ (φ t))) ∧
      ∃ X' : HistoricalCompactOn L' W0 ω v id,X'.val=X.val ∧ X'.weight=X.weight := by
  let q := fun t=>t+offset
  have qs : StrictSteps q := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) offset
  let υ := fun t=>σ (q t)
  have us : StrictSteps υ := strict_steps_compose_sequences σ q ss qs
  let L' := L.along υ us
  have ge t : offset≤L'.σ t := by
    have h := AwgnBisection.strict_steps_ge_id L.σ L.ss (υ t)
    have p := AwgnBisection.strict_steps_ge_id σ ss (q t)
    change q t≤υ t at p
    change υ t≤L'.σ t at h
    change t+offset≤υ t at p
    omega
  let ρ := fun t=>L'.σ t-offset
  have rs : StrictSteps ρ := by
    intro t
    have g := L'.ss t
    have k := ge t
    change L'.σ t-offset<L'.σ (t+1)-offset
    omega
  let J' := J.along ρ rs
  have time t : J'.σ t=L'.σ t := by
    change J.σ (ρ t)=L'.σ t
    rw [shift]
    have g:=ge t
    dsimp [ρ]
    omega
  let X' : HistoricalCompactOn L' W0 ω v id :=
    ⟨X.weight,X.val,X.block.along q qs,
      limit_along_strict_steps _ _ X.limW q qs,
      (fun a=>limit_along_strict_steps _ _ (X.limV a) q qs),
      (fun a=>limit_along_strict_steps _ _ (X.global a) q qs),
      X.mass,X.orthW,X.orthE,X.polar⟩
  exact ⟨L',J',time,⟨q,qs,fun _=>rfl⟩,X',rfl,rfl⟩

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
