import AWGNMatrixStability

namespace AwgnCompletion

open AwgnFieldProjection (matVec matVec_sub finSum basisVec coordinates CoordinateIndependent basis_spans)

local notation "R" => RatCompletion

def TrivialKernel {n : Nat} (A : Fin n → Fin n → R) : Prop :=
  ∀ v, (∀ i, matVec A v i = 0) → ∀ i, v i = 0

theorem matVec_columns {n : Nat} (A : Fin n → Fin n → R) (c : Fin n → R) :
    coordinates (fun i j => A j i) c = matVec A c := by
  funext j
  unfold coordinates matVec
  congr
  funext i
  exact AwgnFieldToolkit.mul_comm _ _

theorem matVec_surjective {n : Nat} (A : Fin n → Fin n → R) (h : TrivialKernel A)
    (b : Fin n → R) : ∃ x, matVec A x = b := by
  have hcol : CoordinateIndependent (fun (i j : Fin n) => A j i) := by
    intro c hc
    apply h c
    intro j
    rw [←matVec_columns]
    exact hc j
  obtain ⟨x,hx⟩ := basis_spans _ hcol b
  exact ⟨x, (matVec_columns A x).symm.trans hx⟩

theorem matVec_injective {n : Nat} (A : Fin n → Fin n → R) (h : TrivialKernel A)
    (x y : Fin n → R) (hxy : matVec A x = matVec A y) : x = y := by
  funext i
  have H := h (fun j => x j-y j) (by
    intro j
    rw [matVec_sub,hxy]
    grind)
  have Hi := H i
  grind

noncomputable def linearSolve {n : Nat} (A : Fin n → Fin n → R) (h : TrivialKernel A)
    (b : Fin n → R) : Fin n → R := Classical.choose (matVec_surjective A h b)

theorem linearSolve_spec {n : Nat} (A : Fin n → Fin n → R) (h : TrivialKernel A)
    (b : Fin n → R) : matVec A (linearSolve A h b) = b :=
  Classical.choose_spec (matVec_surjective A h b)

noncomputable def matrixInverse {n : Nat} (A : Fin n → Fin n → R) (h : TrivialKernel A) :
    Fin n → Fin n → R := fun i j => linearSolve A h (basisVec j) i

theorem matrix_inverse_product_right {n : Nat} (A : Fin n → Fin n → R) (h : TrivialKernel A) :
    matrixMul A (matrixInverse A h) = eye n := by
  funext i j
  change matVec A (linearSolve A h (basisVec j)) i = eye n i j
  rw [linearSolve_spec]
  rfl

theorem matrix_inverse_right {n : Nat} (A : Fin n → Fin n → R) (h : TrivialKernel A)
    (v : Fin n → R) : matVec A (matVec (matrixInverse A h) v) = v := by
  rw [←matrix_mul_matVec,matrix_inverse_product_right,matVec_eye]

theorem matrix_inverse_left {n : Nat} (A : Fin n → Fin n → R) (h : TrivialKernel A)
    (v : Fin n → R) : matVec (matrixInverse A h) (matVec A v) = v := by
  apply matVec_injective A h
  exact matrix_inverse_right A h _

theorem matrix_inverse_product_left {n : Nat} (A : Fin n → Fin n → R) (h : TrivialKernel A) :
    matrixMul (matrixInverse A h) A = eye n :=
  left_inverse_product_eye A (matrixInverse A h) (matrix_inverse_left A h)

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
