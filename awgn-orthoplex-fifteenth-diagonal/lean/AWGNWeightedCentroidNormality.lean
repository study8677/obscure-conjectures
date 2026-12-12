import AWGNWeightedPlanarBounded

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum finSum_scale)

/-- A test vector in the polar cone of a positively dependent block
is orthogonal to each site in the block. This is not restricted to pairs. -/
theorem positive_block_polar_forces_orthogonality {n d : Nat}
    (X : Fin n→Fin d→R) (v : Fin d→R) (q : Fin n→R)
    (qp : ∀ i,0<q i) (dep : ∀ j,coordinates X q j=0)
    (polar : ∀ i,dot v (X i)≤0) : ∀ i,dot v (X i)=0 := by
  have D := funext dep
  have E := dot_coordinates X q v
  rw [D,AwgnFieldProjection.dot_zero_right] at E
  have S : finSum (fun j=> -(q j*dot v (X j)))=0 := by
    have M : (fun j=> -(q j*dot v (X j)))=
        (fun j=>(-1:R)*(q j*dot v (X j))) := by funext j;grind
    rw [M,finSum_scale,←E]
    grind
  have NN (j : Fin n) : 0≤ -(q j*dot v (X j)) := by
    have H := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt (qp j))
      (show 0≤-dot v (X j) by have P:=polar j;grind)
    grind
  intro i
  by_cases H : dot v (X i)=0
  · exact H
  · have J := finite_sum_entry_le (fun j=> -(q j*dot v (X j))) NN i
    rw [S] at J
    have P := polar i
    have Q := AwgnFieldToolkit.mul_pos (qp i) (show 0< -dot v (X i) by grind)
    grind

/-- The equality of projections which defines a moving affine centroid,
plus the fixed limiting dependence, forces all limiting site projections
to vanish (the same-block case). -/
theorem affine_block_equal_projections_force_orthogonality {n d : Nat}
    (X : Fin n→Fin d→R) (v : Fin d→R) (q : Fin n→R) (c : R)
    (qm : finSum q=1) (dep : ∀ j,coordinates X q j=0)
    (eq : ∀ i,dot v (X i)=c) : ∀ i,dot v (X i)=0 := by
  have D := funext dep
  have E := dot_coordinates X q v
  rw [D,AwgnFieldProjection.dot_zero_right] at E
  have U : (fun j=>q j*dot v (X j))=fun j=>c*q j := by
    funext j
    rw [eq j,AwgnFieldToolkit.mul_comm]
  rw [U,finSum_scale,qm] at E
  intro i
  rw [eq i]
  grind

theorem triangle_weights_eventually_in_open_half (u : Nat→Fin 3→R) (q : Fin 3→R)
    (q0 : ∀ i,0<q i ∧ 2*q i<1) (hu : ∀ i,RealConverges (fun t=>u t i) (q i)) :
    ∃ N,∀ t,N≤t→∀ i,0<u t i ∧ 2*u t i<1 := by
  apply general_finite_common_tail
  intro i
  have P := (q0 i).1
  have Q := (q0 i).2
  obtain ⟨A,HA⟩ := hu i (q i/2) (by grind)
  obtain ⟨B,HB⟩ := hu i ((1-2*q i)/4) (by grind)
  refine ⟨A+B,fun t ht=>?_⟩
  have E := (HA t (by omega)).2
  have F := (HB t (by omega)).1
  constructor <;> grind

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
