import AWGNDualOwnRowsAssembly
import AWGNMergedOwnerTwoBlockProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)

theorem coordinates_of_two_row_parts {a b d : Nat}
    (W : Fin (a+b)→Fin d→R) (c : Fin a→R) (e : Fin b→R) :
    coordinates W (Fin.addCases c e)=
      (fun j=>coordinates (fun i : Fin a=>W (Fin.castAdd b i)) c j+
        coordinates (fun i : Fin b=>W (Fin.natAdd a i)) e j) := by
  funext j
  unfold coordinates
  rw [AwgnFieldProjection.finSum_partition]
  simp only [Fin.addCases_left,Fin.addCases_right]

theorem coordinates_add_coefficients {n d : Nat}
    (W : Fin n→Fin d→R) (c e : Fin n→R) :
    coordinates W (fun i=>c i+e i)=(fun j=>coordinates W c j+coordinates W e j) := by
  funext j
  unfold coordinates
  have eq : (fun i=>(c i+e i)*W i j)=(fun i=>c i*W i j+e i*W i j) := funext (fun i=>by grind only)
  rw [eq,AwgnFieldProjection.finSum_add]

set_option maxHeartbeats 1700000 in
theorem two_own_projection_representation {a b d : Nat}
    (W : Fin (a+b)→Fin d→R) (hi : CoordinateIndependent W)
    (ha : CoordinateIndependent (fun i : Fin a=>W (Fin.castAdd b i)))
    (hb : CoordinateIndependent (fun i : Fin b=>W (Fin.natAdd a i)))
    (U V : Fin d→R) :
    let A := fun i : Fin a=>W (Fin.castAdd b i)
    let B := fun i : Fin b=>W (Fin.natAdd a i)
    let P := orthogonalResidual A ha U
    let Q := orthogonalResidual B hb V
    let Pre := fun j=>P j+Q j
    let c0 : Fin (a+b)→R := Fin.addCases (projectionCoefficients A ha U) (projectionCoefficients B hb V)
    let c1 := projectionCoefficients W hi Pre
    let c := fun i=>c0 i+c1 i
    (orthogonalResidual W hi Pre=(fun j=>U j+V j-coordinates W c j)) ∧
    (orthogonalResidual W hi Pre=orthogonalResidual W hi (fun j=>U j+V j)) ∧
    (∀ i : Fin a,dot Pre (A i)=dot Q (A i)) ∧
    (∀ j : Fin b,dot Pre (B j)=dot P (B j)) := by
  intro A B P Q Pre c0 c1 c
  have E : coordinates W c0=(fun j=>coordinates A (projectionCoefficients A ha U) j+
      coordinates B (projectionCoefficients B hb V) j) := coordinates_of_two_row_parts W _ _
  have P1 : orthogonalResidual W hi P=orthogonalResidual W hi U :=
    orthogonal_residual_absorbs_source_rows W hi (Fin.castAdd b) A ha (fun _=>rfl) U
  have Q1 : orthogonalResidual W hi Q=orthogonalResidual W hi V :=
    orthogonal_residual_absorbs_source_rows W hi (Fin.natAdd a) B hb (fun _=>rfl) V
  refine ⟨?_,?_,fun i=>?_,fun j=>?_⟩
  · funext j
    have Eq : coordinates W c j=coordinates W c0 j+coordinates W c1 j :=
      congrFun (coordinates_add_coefficients W c0 c1) j
    have Ce := congrFun E j
    change U j-coordinates A (projectionCoefficients A ha U) j+
        (V j-coordinates B (projectionCoefficients B hb V) j)-coordinates W c1 j=
      U j+V j-coordinates W c j
    grind only
  · change orthogonalResidual W hi (fun j=>P j+Q j)=_
    rw [orthogonal_residual_add_vectors,P1,Q1,←orthogonal_residual_add_vectors]
  · change dot (fun j=>P j+Q j) (A i)=_
    rw [dot_add_left_real,dot_comm P,orthogonal_residual_spec,AwgnFieldToolkit.zero_add]
  · change dot (fun i=>P i+Q i) (B j)=_
    rw [dot_add_left_real,dot_comm Q,orthogonal_residual_spec,AwgnFieldToolkit.add_zero]

theorem scaled_abs_add_owner_bound (s x y A B C : R)
    (s0 : 0≤s)
    (h : s*realAbs x≤A) (k : s*realAbs y≤B) (add : A+B≤C) :
    s*realAbs (x+y)≤C := by
  have T := realAbs_bounds x
  have U := realAbs_bounds y
  have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left T.2.1 s0
  have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_left T.2.2 s0
  have P := AwgnFieldToolkit.mul_le_mul_of_nonneg_left U.2.1 s0
  have Q := AwgnFieldToolkit.mul_le_mul_of_nonneg_left U.2.2 s0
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
