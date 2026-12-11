import AWGNMultiscaleRowBudget
import AWGNPhysicalWeightedDeficitAxisRate
import AWGNResidualReceiverProjectionIrrelevant

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

theorem row_deficit_cap_from_projected_receiver (K a u p : R)
    (cap : u≤K) (small : a≤1/2) (err : realAbs (u-p)≤a*(K-u)) :
    K-u≤2*(K+realAbs p) := by
  have A := (realAbs_bounds (u-p)).2.1
  have P := (realAbs_bounds p).2.1
  have E := mul_le_mul_of_nonneg_right small (show 0≤K-u by grind only)
  grind only

set_option maxHeartbeats 3000000 in
theorem full_frame_cross_budget_from_row_envelopes {n : Nat}
    (h u v z : Fin n→R) (C X d a b : R) (E : Fin n→Fin n→R)
    (h0 : ∀ i,0≤h i) (C0 : 0≤C) (X0 : 0≤X)
    (contract : C*finSum (fun i=>h i*h i)≤1/2)
    (ed : ∀ i j,realAbs (E i j)≤C*h i*h j)
    (solve : ∀ i,z i=v i+finSum (fun j=>E i j*z j))
    (vR : ∀ i,realAbs (v i)≤X*h i)
    (diag : ∀ i,realAbs (u i*v i)≤d)
    (localSum : ∀ i,h i*realAbs (u i)≤a+b) :
    realAbs (finSum (fun i=>u i*z i))≤(n:R)*d+
      (2*C*(n:R)*finSum (fun i=>h i*h i))*(X*a+X*b) := by
  let S := finSum (fun i=>h i*h i)
  have S0 : 0≤S := AwgnFieldProjection.finSum_nonneg _ (fun i=>mul_nonneg (h0 i) (h0 i))
  have bound := multiscale_solve_preserves_profile h z v E C X C0 X0 h0 contract ed vR solve
  have each i : realAbs (z i-v i)≤2*C*X*h i*S := by
    have e : z i-v i=finSum (fun j=>E i j*z j) := by have H:=solve i;grind only
    rw [e]
    have M := abs_sum_of_caps (fun j=>E i j*z j) (fun j=>(2*C*X*h i)*(h j*h j))
      (fun j=>by
        have H := abs_product_of_caps _ _ _ _ (ed i j) (bound j)
        have U : (C*h i*h j)*(2*X*h j)=(2*C*X*h i)*(h j*h j) := by grind only
        rwa [U] at H)
    rwa [AwgnFieldProjection.finSum_scale] at M
  have drift i : realAbs (u i*(z i-v i))≤(2*C*S)*(X*a+X*b) := by
    have H := abs_product_of_caps _ _ _ _ (AwgnFieldToolkit.le_refl (a:=realAbs (u i))) (each i)
    have N : 0≤(2*C*S)*X := mul_nonneg (mul_nonneg (mul_nonneg (by grind only) C0) S0) X0
    have B := mul_le_mul_of_nonneg_left (localSum i) N
    apply AwgnFieldToolkit.le_trans H
    grind only
  have e i : realAbs (u i*z i)≤d+(2*C*S)*(X*a+X*b) := by
    have P := realAbs_bounds (u i*v i)
    have Q := realAbs_bounds (u i*(z i-v i))
    have D := diag i
    have H := drift i
    apply multiscale_abs_of_box
    constructor <;> grind only
  have A := abs_sum_of_caps (fun i=>u i*z i) (fun _=>d+(2*C*S)*(X*a+X*b)) e
  rw [finSum_const_real] at A
  dsimp only [S] at *
  grind only

theorem weighted_projection_solve_defect {n d : Nat} (W : Fin n→Fin d→R)
    (wi : CoordinateIndependent W) (x : Fin d→R) :
    let z := projectionCoefficients W wi x
    ∀ i,z i=dot (W i) x+finSum (fun j=>axisDefect W i j*z j) := by
  intro z i
  have H := orthogonal_residual_spec W wi x i
  change dot (W i) (fun j=>x j-coordinates W z j)=0 at H
  rw [AwgnFieldProjection.dot_sub,AwgnFieldProjection.dot_coordinates] at H
  have eq : (fun j=>axisDefect W i j*z j)=
      (fun j=>(if j=i then z i else 0)-z j*dot (W i) (W j)) := by
    funext j
    by_cases C : i=j
    · subst j
      simp only [axisDefect,ite_true]
      grind only
    · simp only [axisDefect,ite_eq_right C,ite_eq_right (Ne.symm C)]
      grind only
  rw [eq,AwgnFieldProjection.finSum_sub,AwgnFieldProjection.finSum_single]
  grind only

theorem crossed_residual_dot_correction {n d : Nat}
    (W : Fin n→Fin d→R) (wi : CoordinateIndependent W) (P Q : Fin d→R) :
    dot P Q-dot (orthogonalResidual W wi P) (orthogonalResidual W wi Q)=
      finSum (fun i=>dot (W i) P*projectionCoefficients W wi Q i) := by
  rw [dot_residual_with_raw_or_projected, dot_comm (orthogonalResidual W wi P),
    dot_comm P Q]
  -- Switch the residual to the second argument using symmetry on the
  -- two fully projected vectors, rather than a separate inverse symmetry lemma.
  have eq : dot (orthogonalResidual W wi P) Q=dot P (orthogonalResidual W wi Q) := by
    calc
      _ = dot (orthogonalResidual W wi P) (orthogonalResidual W wi Q) :=
        (dot_residual_with_raw_or_projected _ _ _ _).symm
      _ = dot (orthogonalResidual W wi Q) (orthogonalResidual W wi P) := dot_comm _ _
      _ = dot (orthogonalResidual W wi Q) P := dot_residual_with_raw_or_projected _ _ _ _
      _ = _ := dot_comm _ _
  rw [dot_comm Q,←dot_comm (orthogonalResidual W wi P),eq]
  change dot P Q-dot P (fun j=>Q j-coordinates W (projectionCoefficients W wi Q) j)=_
  rw [AwgnFieldProjection.dot_sub,AwgnFieldProjection.dot_coordinates]
  have E : (fun i=>projectionCoefficients W wi Q i*dot P (W i))=
      (fun i=>dot (W i) P*projectionCoefficients W wi Q i) := by
    funext i
    rw [dot_comm P]
    grind only
  rw [E]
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
