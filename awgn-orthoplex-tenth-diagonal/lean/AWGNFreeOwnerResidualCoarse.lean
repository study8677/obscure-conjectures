import AWGNMultiscaleRowBudget
import AWGNPhysicalOwnRows

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_sub dot_coordinates coordinates finSum finSum_scale CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

/-- At a different owner row, a coarse near-orthogonality budget survives
removing the source's own rows with at most a constant factor. -/
theorem free_owner_residual_coarse {r d : Nat}
    (A : Fin r→Fin d→R) (Ai : CoordinateIndependent A)
    (U Z : Fin d→R) (N : Fin r→R) (M h p : R)
    (M0 : 0≤M) (_h0 : 0≤h) (p0 : 0≤p) (_N0 : ∀ i,0≤N i)
    (size : h*finSum (fun i=>N i*N i)≤1/2)
    (raw : realAbs (dot Z U)≤p*M)
    (row : ∀ i,realAbs (dot Z (A i))≤h*N i*M)
    (coef : ∀ i,realAbs (projectionCoefficients A Ai U i)≤2*p*N i) :
    realAbs (dot Z (orthogonalResidual A Ai U))≤2*p*M := by
  let x := projectionCoefficients A Ai U
  have point i : realAbs (x i*dot Z (A i))≤(2*p*M*h)*(N i*N i) := by
    have E := abs_product_of_caps _ _ _ _ (coef i) (row i)
    exact AwgnFieldToolkit.le_trans E (by grind only)
  have B := abs_sum_of_caps _ _ point
  rw [finSum_scale] at B
  have Q := mul_le_mul_of_nonneg_left size (mul_nonneg (mul_nonneg (show (0:R)≤2 by grind only) p0) M0)
  have G : realAbs (dot Z (coordinates A x))≤p*M := by
    rw [dot_coordinates]
    exact AwgnFieldToolkit.le_trans B (by grind only)
  unfold orthogonalResidual
  rw [dot_sub]
  have E := realAbs_bounds (dot Z U)
  have F := realAbs_bounds (dot Z (coordinates A x))
  change realAbs (dot Z U-dot Z (coordinates A x))≤2*p*M
  unfold realAbs
  split <;> grind only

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
