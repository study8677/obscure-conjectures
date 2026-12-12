import AWGNAppendGuardFamilySizedWitness
import AWGNOneMacroHistoryStateSevenResidual
import AWGNTwoMacroSubtargetWitness

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)

def DependentSizedSubtargetWitness.unbase {m d f k q : Nat}
    {good : CentroidBlock m→Prop} {Z : Nat→CentroidBlock m→Fin d→R} {F : Fin f→CentroidBlock m}
    {ρ : Nat→Nat} (rs : StrictSteps ρ)
    (w : DependentSizedSubtargetWitness q good (fun t=>Z (ρ t)) F k) :
    DependentSizedSubtargetWitness q good Z F k :=
  ⟨fun t=>ρ (w.σ t),strict_steps_compose_sequences ρ w.σ rs w.ss,w.arity,w.A,w.ag,w.aa,w.af,w.α,w.ap,w.am,w.edges⟩

theorem OneMacroTerminalSevenResidual.unbase {m n f k : Nat} {base : List (CentroidBlock m)}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {F : Fin f→CentroidBlock m}
    {ρ : Nat→Nat} (rs : StrictSteps ρ)
    (w : OneMacroTerminalSevenResidual base (fun t=>Z (ρ t)) F k) :
    OneMacroTerminalSevenResidual base Z F k := by
  rcases w with ⟨⟨w⟩⟩|⟨σ,ss,goal⟩
  · exact Or.inl ⟨⟨fun t=>ρ (w.σ t),strict_steps_compose_sequences ρ w.σ rs w.ss,w.a,w.A,w.apos,w.ag,w.fa,w.θ,w.tp,w.tm,w.score⟩⟩
  · exact Or.inr ⟨fun t=>ρ (σ t),strict_steps_compose_sequences ρ σ rs ss,goal⟩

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
