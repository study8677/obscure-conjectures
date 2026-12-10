import AWGNWeightedRowContraction
import AWGNOwnRowExternalAxis
import AWGNSelectedMacroEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum finSum_scale CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)


theorem second_balance_projection_external_axis_of_row_budgets {n a d : Nat}
    (E : Fin n→Fin d→R) (h : CoordinateIndependent E)
    (X : Fin a→Fin d→R) (F B : Fin d→R) (ρ : Fin n→Fin a) (α : Fin a→R)
    (K s g M η : R) (s0 : 0≤s) (g0 : 0≤g) (M0 : 0≤M) (η0 : η≤1/2)
    (α0 : ∀ i,0<α i) (mass : finSum α=1)
    (sharp : ∀ i,realAbs (dot B (X i))≤s*(K-dot (X i) F))
    (gsharp : ∀ i,realAbs (dot B (E i))≤g*(K-dot (X (ρ i)) F))
    (upper : ∀ i,dot (X i) F≤K)
    (rhs : ∀ i,realAbs (dot (E i) (coordinates X α))≤M*α (ρ i))
    (diag : ∀ i,finSum (fun j=>realAbs (axisDefect E i j)*α (ρ j))≤η*α (ρ i)) :
    let U := coordinates X α
    let P := orthogonalResidual E h U
    realAbs (dot B P)≤(s+2*M*g*(n:R))*(K-dot U F) := by
  intro U P
  let c := projectionCoefficients E h U
  have rhs' i : realAbs (dot U (E i))≤M*α (ρ i) := by rw [dot_comm];exact rhs i
  have C := weighted_row_contraction_solve (fun i=>α (ρ i)) (fun i=>dot U (E i)) c
    (axisDefect E) η M (fun i=>α0 (ρ i)) rhs' η0 diag (projection_as_gram_solve E h U)
  have L := own_row_external_axis_relative E h X F B ρ α (fun j=>α (ρ j)) K (2*M) s g 1
    (mul_nonneg (by grind only) M0) s0 g0 (by grind only) (fun i=>AwgnFieldToolkit.le_of_lt (α0 i)) mass upper
    (fun j=>by rw [Lean.Grind.Semiring.one_mul];exact AwgnFieldToolkit.le_refl) C sharp gsharp
  dsimp only at L
  rwa [Lean.Grind.Semiring.mul_one] at L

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
