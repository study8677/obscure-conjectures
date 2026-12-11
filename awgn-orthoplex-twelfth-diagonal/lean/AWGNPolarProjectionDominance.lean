import AWGNGenericRegularFrameDeletion
import AWGNZMatrixPositive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates dot_coordinates finSum matVec codeGram CoordinateIndependent)

/-- Orthogonal projection away from nonacute independent reference rows
cannot increase scores on the common polar cone. The assertion uses
nonnegativity of the inverse Gram, not an orthogonality assumption. -/
theorem polar_projection_dominates {p d : Nat} (W : Fin p→Fin d→R)
    (wi : CoordinateIndependent W) (wn : ∀ i j,i≠j→dot (W i) (W j)≤0)
    (x y : Fin d→R) (xp : ∀ i,dot (W i) x≤0) (yp : ∀ i,dot (W i) y≤0) :
    dot (orthogonalResidual W wi x) (orthogonalResidual W wi y)≤dot x y := by
  let A := codeGram W
  have hk : TrivialKernel A := independent_gram_trivial W wi
  have hz : ∀ i j,i≠j→A i j≤0 := wn
  obtain ⟨w,wp,ws⟩ := pd_z_matrix_positive_barrier A hk (independent_gram_positive W wi) hz
  have ip i j := z_matrix_barrier_inverse_nonnegative A hk w hz wp
    (fun i=>by rw [ws];grind only) i j
  let ycoef := fun i=>dot (W i) y
  have c : projectionCoefficients W wi y=matVec (matrixInverse A hk) ycoef := by
    apply matVec_injective A hk
    rw [matrix_inverse_right]
    exact linearSolve_spec A hk ycoef
  have nc i : projectionCoefficients W wi y i≤0 := by
    rw [c]
    unfold matVec
    exact AwgnFieldProjection.finSum_nonpos _ (fun j=>by
      have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (yp j) (ip i j)
      simpa only [ycoef,AwgnFieldToolkit.mul_zero] using H)
  have h0 : 0≤dot x (coordinates W (projectionCoefficients W wi y)) := by
    rw [dot_coordinates]
    apply AwgnFieldProjection.finSum_nonneg
    intro i
    rw [dot_comm x (W i)]
    have H := AwgnFieldToolkit.mul_nonneg (show 0≤ -(projectionCoefficients W wi y i) by have P:=nc i;grind only)
      (show 0≤ -(dot (W i) x) by have Q:=xp i;grind only)
    grind only
  have H := orthogonal_residual_pair W wi x y
  grind only

theorem polar_projection_compress_dominance {p d f : Nat}
    (W : Fin p→Fin (p+d)→R) (wi : CoordinateIndependent W)
    (wn : ∀ i j,i≠j→dot (W i) (W j)≤0) (X : Fin f→Fin (p+d)→R)
    (pol : ∀ i j,dot (W i) (X j)≤0) :
    ∃ Y : Fin f→Fin d→R,∀ i j,dot (Y i) (Y j)≤dot (X i) (X j) := by
  let P := fun i=>orthogonalResidual W wi (X i)
  obtain ⟨Y,Yeq⟩ := compression_of_normal_unit_family W wi P (fun i j=>orthogonal_residual_spec W wi (X j) i)
  exact ⟨Y,fun i j=>by rw [Yeq];exact polar_projection_dominates W wi wn _ _ (fun a=>pol a i) (fun a=>pol a j)⟩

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
