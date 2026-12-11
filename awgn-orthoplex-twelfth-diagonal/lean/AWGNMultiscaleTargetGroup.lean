import AWGNMultiscaleRowBudget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum finSum_le finSum_add finSum_scale)

theorem multiscale_target_group_budget {m : Nat}
    (N β E z : Fin m→R) (a b c L : R)
    (hN : ∀ i,0≤N i) (hE : ∀ i,0≤E i)
    (ha : 0≤a) (hc : 0≤c)
    (hscale : ∀ i,N i≤L*β i)
    (hsmall : c*finSum (fun i=>N i*N i)≤1/2)
    (hrow : ∀ i,realAbs (z i)≤a*E i+b*N i+c*N i*weightedMagnitude N z) :
    let S := finSum (fun i=>N i*N i)
    let U := finSum (fun i=>β i*E i)
    weightedMagnitude N z≤2*(a*L*U+b*S) ∧
    ∀ i,realAbs (z i)≤a*E i+b*N i+2*c*N i*(a*L*U+b*S) := by
  intro S U
  have H := multiscale_block_row_absorption N z (fun i=>a*E i+b*N i) c hN hsmall hrow
  have J : finSum (fun i=>N i*E i)≤L*U := by
    have Q : finSum (fun i=>N i*E i)≤finSum (fun i=>L*(β i*E i)) := by
      apply finSum_le
      intro i
      have X := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (hscale i) (hE i)
      have O : (L*β i)*E i=L*(β i*E i) := by grind
      rwa [O] at X
    rwa [finSum_scale] at Q
  have K := AwgnFieldToolkit.mul_le_mul_of_nonneg_left J ha
  have F : finSum (fun i=>N i*(a*E i+b*N i))=a*finSum (fun i=>N i*E i)+b*S := by
    have Eo : (fun i=>N i*(a*E i+b*N i))=(fun i=>a*(N i*E i)+b*(N i*N i)) := by
      funext i
      grind
    unfold S
    rw [Eo,finSum_add,finSum_scale,finSum_scale]
  rw [F] at H
  have B : weightedMagnitude N z≤2*(a*L*U+b*S) := by grind
  refine ⟨B,fun i=>?_⟩
  have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_left B (AwgnFieldToolkit.mul_nonneg hc (hN i))
  have P := hrow i
  grind

theorem multiscale_target_dot_budget {m : Nat}
    (N z w : Fin m→R) (A h : R)
    (hh : 0≤h) (g : ∀ i,realAbs (w i)≤h*N i) (hz : weightedMagnitude N z≤A) :
    realAbs (finSum (fun i=>z i*w i))≤h*A := by
  have H := abs_sum_of_caps (fun i=>z i*w i) (fun i=>h*(N i*realAbs (z i)))
    (fun i=>by
      have J := abs_product_of_caps (z i) (w i) (realAbs (z i)) (h*N i)
        AwgnFieldToolkit.le_refl (g i)
      have E : realAbs (z i)*(h*N i)=h*(N i*realAbs (z i)) := by grind
      rwa [E] at J)
  rw [finSum_scale] at H
  have Z := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hz hh
  exact AwgnFieldToolkit.le_trans H Z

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
