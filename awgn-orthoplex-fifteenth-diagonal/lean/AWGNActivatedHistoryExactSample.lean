import AWGNTwoHistoryCompactAlignment

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)

theorem strictStepsIdentity : StrictSteps id := fun t=>Nat.lt_succ_self t

def ActivatedSimplexGuards.exactSample {m n d a h : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R}
    {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    (L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E)
    (σ : Nat→Nat) (ss : StrictSteps σ) :
    let ρ := fun t=>L.σ (σ t)
    let rs := strict_steps_compose_sequences L.σ σ L.ss ss
    ActivatedSimplexGuards (fun t=>W (ρ t)) (fun t=>Z (ρ t)) o good (fun t=>s (ρ t)) K H Q S G
      (physical_mixed_frame_along_strict_steps Z W o good s K H Q S G ρ rs fr) A E :=
  let T := L.along σ ss
  ⟨id,strictStepsIdentity,T.θ,T.tp,T.tm,T.rate,T.probe,T.g,T.gp,T.small,T.sr,T.hist,T.Cal,T.cL,T.cRoom⟩

def HistoricalCompactOn.exactSample {m n d a h : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R}
    {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    {L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    {σ : Nat→Nat} (X : HistoricalCompactOn L W0 ω v σ) (ss : StrictSteps σ) :
    HistoricalCompactOn (L.exactSample σ ss) W0 ω v id :=
  ⟨X.weight,X.val,X.block,X.limW,X.limV,X.global,X.mass,X.orthW,X.orthE,X.polar⟩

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
