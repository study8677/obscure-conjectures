import AWGNAlignHistoricalOffsetActivation
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)

theorem three_histories_compact_on_common_tail {m n d a b c e h j : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {B : Fin b→CentroidBlock m} {C : Fin c→CentroidBlock m}
    {E : Fin e→Fin d→R} {D : Fin h→Fin d→R} {T : Fin j→Fin d→R}
    (L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E)
    (M : ActivatedSimplexGuards W Z o good s K H Q S G fr B D)
    (U : ActivatedSimplexGuards W Z o good s K H Q S G fr C T)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (bg : ∀ i,good (B i)) (bi : Function.Injective B)
    (cg : ∀ i,good (C i)) (ci : Function.Injective C) (sp : ∀ t,0<s t)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧ Nonempty (HistoricalCompactOn L W0 ω v σ) ∧
      Nonempty (HistoricalCompactOn M W0 ω v σ) ∧ Nonempty (HistoricalCompactOn U W0 ω v σ) := by
  obtain ⟨σ,ss,⟨P⟩,⟨Q⟩⟩ := two_histories_compact_on_common_tail L M WL ag ai bg bi sp ω v iw iv
  obtain ⟨δ,ds,⟨X⟩⟩ := (U.along σ ss).compactOn_some WL cg ci sp ω v iw iv
  exact ⟨fun t=>σ (δ t),strict_steps_compose_sequences σ δ ss ds,⟨P.along δ ds⟩,⟨Q.along δ ds⟩,⟨X.unbase ss⟩⟩

theorem align_third_offset_to_two_histories {m n d a b c e h j : Nat}
    {W : Nat→Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {B : Fin b→CentroidBlock m} {C : Fin c→CentroidBlock m}
    {E : Fin e→Fin d→R} {D : Fin h→Fin d→R} {T : Fin j→Fin d→R}
    (L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E)
    (M : ActivatedSimplexGuards W Z o good s K H Q S G fr B D)
    (U : ActivatedSimplexGuards W Z o good s K H Q S G fr C T)
    (time : ∀ t,M.σ t=L.σ t)
    (offset : Nat) (shift : ∀ t,U.σ t=t+offset) :
    ∃ (L' : ActivatedSimplexGuards W Z o good s K H Q S G fr A E)
      (M' : ActivatedSimplexGuards W Z o good s K H Q S G fr B D)
      (U' : ActivatedSimplexGuards W Z o good s K H Q S G fr C T),
      (∀ t,M'.σ t=L'.σ t) ∧ (∀ t,U'.σ t=L'.σ t) := by
  let q := fun t=>t+offset
  have qs : StrictSteps q := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) offset
  let L' := L.along q qs
  let M' := M.along q qs
  have lm t : M'.σ t=L'.σ t := time (q t)
  have ge t : offset≤L'.σ t :=
    Nat.le_trans (Nat.le_add_left _ _) (AwgnBisection.strict_steps_ge_id L.σ L.ss (q t))
  let ρ := fun t=>L'.σ t-offset
  have rs : StrictSteps ρ := by
    intro t
    have gt := L'.ss t
    have go := ge t
    change L'.σ t-offset<L'.σ (t+1)-offset
    omega
  let U' := U.along ρ rs
  have lu t : U'.σ t=L'.σ t := by
    change U.σ (ρ t)=L'.σ t
    rw [shift]
    have go := ge t
    dsimp only [ρ]
    omega
  exact ⟨L',M',U',lm,lu⟩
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
