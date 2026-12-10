import AWGNSpanningTailAssembly

namespace AwgnCompletion
open AwgnBisection (StrictSteps)

theorem strict_steps_compose_sequences (σ τ : Nat→Nat)
    (ss : StrictSteps σ) (ts : StrictSteps τ) :
    StrictSteps (fun t=>σ (τ t)) := by
  intro t
  exact Nat.lt_of_lt_of_le (ss (τ t)) (AwgnBisection.strict_steps_mono σ ss _ _ (ts t))

/-- A finite collection of geometrical compactifications can be made on
one original sequence, provided each witness survives further extraction. -/
theorem finite_synchronous_strict_subsequence {k : Nat}
    (P : Fin k→(Nat→Nat)→Prop)
    (step : ∀ i σ,StrictSteps σ→∃ τ,StrictSteps τ ∧ P i (fun t=>σ (τ t)))
    (stable : ∀ i σ τ,StrictSteps τ→P i σ→P i (fun t=>σ (τ t))) :
    ∃ σ,StrictSteps σ∧∀ i,P i σ := by
  induction k with
  | zero => exact ⟨id,fun t=>Nat.lt_succ_self t,fun i=>Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨σ,ss,hσ⟩ := ih (fun i=>P i.succ) (fun i=>step i.succ) (fun i=>stable i.succ)
    obtain ⟨τ,ts,hτ⟩ := step 0 σ ss
    exact ⟨_,strict_steps_compose_sequences σ τ ss ts,
      fun i=>Fin.cases hτ (fun j=>stable _ σ τ ts (hσ j)) i⟩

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
