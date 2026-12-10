import AWGNWeightedRowContraction
import AWGNOneSidedOwnerProjection
import AWGNSelectedMacroEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum finSum_scale CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

/-- Any row-budget proof measured directly against the final convex weights
suffices for a vanishing relative physical score error. No lower bound is
imposed on the smallest convex weight. -/
theorem second_balance_projection_relative_of_row_budgets {n a d : Nat}
    (E : Fin n→Fin d→R) (h : CoordinateIndependent E)
    (X : Fin a→Fin d→R) (F : Fin d→R) (ρ : Fin n→Fin a) (α : Fin a→R)
    (K s M η : R) (s0 : 0≤s) (M0 : 0≤M) (η0 : η≤1/2)
    (α0 : ∀ i,0<α i) (mass : finSum α=1)
    (sharp : ∀ i,realAbs (dot (E i) F)≤s*(K-dot (X (ρ i)) F))
    (upper : ∀ i,dot (X i) F≤K)
    (rhs : ∀ i,realAbs (dot (E i) (coordinates X α))≤M*α (ρ i))
    (diag : ∀ i,finSum (fun j=>realAbs (axisDefect E i j)*α (ρ j))≤η*α (ρ i)) :
    let U := coordinates X α
    let P := orthogonalResidual E h U
    realAbs (dot U F-dot P F)≤(2*M*s*(n:R))*(K-dot U F) := by
  intro U P
  let c := projectionCoefficients E h U
  have rhs' i : realAbs (dot U (E i))≤M*α (ρ i) := by rw [dot_comm];exact rhs i
  have C := weighted_row_contraction_solve (fun i=>α (ρ i)) (fun i=>dot U (E i)) c
    (axisDefect E) η M (fun i=>α0 (ρ i)) rhs' η0 diag (projection_as_gram_solve E h U)
  let D := fun i=>K-dot (X i) F
  have d0 i : 0≤D i := by have H:=upper i;unfold D;grind only
  have sD : finSum (fun i=>α i*D i)=K-dot U F := by
    have J : (fun i=>α i*D i)=(fun i=>K*α i-α i*dot F (X i)) := by
      funext i
      rw [dot_comm F]
      dsimp [D]
      grind only
    rw [J,AwgnFieldProjection.finSum_sub,finSum_scale,mass,←dot_coordinates,dot_comm F]
    grind only
  have Each i : realAbs (c i*dot F (E i))≤(2*M*s)*(K-dot U F) := by
    rw [dot_comm F]
    have H := abs_product_of_caps (c i) (dot (E i) F) (2*M*α (ρ i)) (s*D (ρ i)) (C i) (sharp i)
    have J := finite_sum_entry_le (fun j=>α j*D j)
      (fun j=>mul_nonneg (AwgnFieldToolkit.le_of_lt (α0 j)) (d0 j)) (ρ i)
    rw [sD] at J
    have T := mul_le_mul_of_nonneg_left J
      (mul_nonneg (mul_nonneg (show (0:R)≤2 by grind only) M0) s0)
    grind only
  have A := abs_sum_of_caps _ _ Each
  rw [finSum_const_real] at A
  have Eq : dot U F-dot P F=finSum (fun i=>c i*dot F (E i)) := by
    rw [dot_comm U F,dot_comm P F]
    unfold P orthogonalResidual
    rw [AwgnFieldProjection.dot_sub,dot_coordinates E (projectionCoefficients E h U) F]
    grind only
  rw [Eq]
  grind only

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
