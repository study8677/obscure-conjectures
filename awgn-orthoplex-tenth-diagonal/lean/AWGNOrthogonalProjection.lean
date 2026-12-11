import AWGNLinearSolveLimit

namespace AwgnCompletion
open AwgnFieldProjection (codeGram coordinates CoordinateIndependent codeGram_kernel_iff
  codeGram_matVec dot dot_sub dot_comm dot_coordinates matVec)
local notation "R" => RatCompletion

theorem independent_gram_trivial {m d : Nat} (V : Fin m→Fin d→R)
    (h : CoordinateIndependent V) : TrivialKernel (codeGram V) :=
  fun c hc => h c ((codeGram_kernel_iff V c).mp hc)

noncomputable def projectionCoefficients {m d : Nat} (V : Fin m→Fin d→R)
    (h : CoordinateIndependent V) (x : Fin d→R) : Fin m→R :=
  linearSolve (codeGram V) (independent_gram_trivial V h) (fun i=>dot (V i) x)

noncomputable def orthogonalResidual {m d : Nat} (V : Fin m→Fin d→R)
    (h : CoordinateIndependent V) (x : Fin d→R) : Fin d→R :=
  fun j=>x j-coordinates V (projectionCoefficients V h x) j

theorem orthogonal_residual_spec {m d : Nat} (V : Fin m→Fin d→R)
    (h : CoordinateIndependent V) (x : Fin d→R) (i : Fin m) :
    dot (V i) (orthogonalResidual V h x)=0 := by
  unfold orthogonalResidual
  rw [dot_sub,←codeGram_matVec]
  have H := congrFun (linearSolve_spec (codeGram V) (independent_gram_trivial V h)
    (fun j=>dot (V j) x)) i
  change matVec (codeGram V) (projectionCoefficients V h x) i=dot (V i) x at H
  rw [H]
  grind

theorem orthogonal_residual_pair {m d : Nat} (V : Fin m→Fin d→R)
    (h : CoordinateIndependent V) (x y : Fin d→R) :
    dot x y = dot (orthogonalResidual V h x) (orthogonalResidual V h y) +
      dot x (coordinates V (projectionCoefficients V h y)) := by
  have H : dot (orthogonalResidual V h y) (coordinates V (projectionCoefficients V h x))=0 := by
    rw [dot_coordinates]
    simp only [dot_comm (orthogonalResidual V h y),orthogonal_residual_spec,
      AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
  rw [dot_comm (orthogonalResidual V h x)]
  conv => rhs; arg 1; arg 2; unfold orthogonalResidual
  rw [dot_sub,H, dot_comm (orthogonalResidual V h y) x]
  conv => rhs; arg 1; arg 1; arg 2; unfold orthogonalResidual
  rw [dot_sub]
  grind

theorem limit_projection_coefficients {m d : Nat} (V : Nat→Fin m→Fin d→R)
    (V0 : Fin m→Fin d→R) (x : Nat→Fin d→R) (x0 : Fin d→R)
    (hV : ∀ i j, RealConverges (fun t=>V t i j) (V0 i j))
    (hx : ∀ j, RealConverges (fun t=>x t j) (x0 j))
    (h : ∀ t, CoordinateIndependent (V t)) (h0 : CoordinateIndependent V0) :
    ∀ i, RealConverges (fun t=>projectionCoefficients (V t) (h t) (x t) i)
      (projectionCoefficients V0 h0 x0 i) := by
  apply limit_linear_solutions (fun t=>codeGram (V t)) (fun t i=>dot (V t i) (x t))
    _ (codeGram V0) (fun i=>dot (V0 i) x0) _
  · exact fun i j => limit_dot _ _ _ _ (hV i) (hV j)
  · exact fun i => limit_dot _ _ _ _ (hV i) hx
  · exact independent_gram_trivial V0 h0
  · exact linearSolve_spec _ _ _
  · exact ⟨0, fun t _ => linearSolve_spec (codeGram (V t))
      (independent_gram_trivial (V t) (h t)) (fun i=>dot (V t i) (x t))⟩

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
