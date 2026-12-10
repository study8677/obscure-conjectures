import AWGNUpperEnergyCounting

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum dot finSum_add finSum_sub finSum_scale finSum_le dot_self_nonneg dot_comm)

theorem ordered_all_dot_sum {m d : Nat} (z : Fin m→Fin d→R) :
    finSum (fun i=>finSum (fun j=>dot (z i) (z j))) =
        dot (fun q=>finSum (fun i=>z i q)) (fun q=>finSum (fun i=>z i q)) := by
  rw [dot_sum_right]
  congr
  funext j
  rw [dot_comm, dot_sum_right]

theorem aux_energy_trace_bound {m d : Nat} (z : Fin m→Fin d→R) :
    (m:R)*((m:R)-1) - finSum (fun i=>dot (z i) (z i)) ≤
      orderedTangentEnergy realExp 1 z := by
  let f : Fin m→Fin m→R := fun i j=>if i=j then 0 else 1
  let g : Fin m→Fin m→R := fun i j=>if i=j then 0 else dot (z i) (z j)
  let e : Fin m→Fin m→R := fun i j=>if i=j then 0 else realExp (1*dot (z i) (z j))
  have H : finSum (fun i=>finSum (fun j=>f i j+g i j)) ≤ finSum (fun i=>finSum (e i)) := by
    apply finSum_le
    intro i
    apply finSum_le
    intro j
    by_cases h : i=j
    · simp [h,f,g,e,AwgnFieldToolkit.add_zero]
    · have E := real_exp_tangent (dot (z i) (z j))
      have O : 1*dot (z i) (z j)=dot (z i) (z j) := by grind
      simpa [h,f,g,e,O] using E
  have F : finSum (fun i=>finSum (f i))=(m:R)*((m:R)-1) := by
    have J : ∀ i, finSum (f i)=(m:R)-1 := fin_sum_distinct_ones
    simp only [J,finSum_const_real]
  have G : finSum (fun i=>finSum (g i)) =
      finSum (fun i=>finSum (fun j=>dot (z i) (z j))) - finSum (fun i=>dot (z i) (z i)) := by
    have K (i : Fin m) : finSum (g i) =
        finSum (fun j=>dot (z i) (z j)) - dot (z i) (z i) := by
      have A : g i=(fun j=>dot (z i) (z j)-mask i j (dot (z i) (z i))) := by
        funext j
        by_cases h : i=j
        · subst j
          simp [g,mask] <;> grind
        · simp [g,mask,h] <;> grind
      rw [A,finSum_sub,mask_one_bucket]
    simp only [K]
    rw [finSum_sub]
  have S : (fun i=>finSum (fun j=>f i j+g i j)) =
      (fun i=>finSum (f i)+finSum (g i)) := by
    funext i
    rw [finSum_add]
  rw [S,finSum_add,F,G,ordered_all_dot_sum] at H
  have NN := dot_self_nonneg (fun q=>finSum (fun i=>z i q))
  change (m:R)*((m:R)-1)-finSum (fun i=>dot (z i) (z i)) ≤ finSum (fun i=>finSum (e i))
  grind

theorem aux_energy_bounded_trace {k h d : Nat} (z : Fin (k+h)→Fin d→R)
    (bound : finSum (fun i=>dot (z i) (z i)) ≤ (h:R)*(2*(k:R)+(h:R)-1)) :
    (k:R)*((k:R)-1) ≤ orderedTangentEnergy realExp 1 z := by
  have B := aux_energy_trace_bound z
  rw [natr_add] at B
  grind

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
