import AWGNSimplexSingletonCommonLine

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates dot_coordinates dot_sub finSum CoordinateIndependent)

theorem dot_residual_with_raw_or_projected {n d : Nat}
    (W : Fin n→Fin d→R) (wi : CoordinateIndependent W) (M F : Fin d→R) :
    dot (orthogonalResidual W wi M) (orthogonalResidual W wi F)=
      dot (orthogonalResidual W wi M) F := by
  let P := orthogonalResidual W wi M
  let c := projectionCoefficients W wi F
  change dot P (fun j=>F j-coordinates W c j)=dot P F
  rw [dot_sub,dot_coordinates]
  have S : (fun i=>c i*dot P (W i))=(fun _=>0) := by
    funext i
    rw [dot_comm,show dot (W i) P=0 from orthogonal_residual_spec W wi M i,AwgnFieldToolkit.mul_zero]
  rw [S,AwgnFieldProjection.finSum_zero]
  grind only

theorem relative_score_tail_with_raw_residual_receiver {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (wi : ∀ t,CoordinateIndependent (W t))
    (M F : Nat→Fin d→R) (K : R)
    (H : RelativeScoreTail (fun t=>dot (M t) (F t))
      (fun t=>dot (orthogonalResidual (W t) (wi t) (M t)) (orthogonalResidual (W t) (wi t) (F t))) K) :
    RelativeScoreTail (fun t=>dot (M t) (F t))
      (fun t=>dot (orthogonalResidual (W t) (wi t) (M t)) (F t)) K := by
  simpa only [dot_residual_with_raw_or_projected] using H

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
