import AWGNConvexRelativeScoreSum

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum CoordinateIndependent)

theorem full_projection_score_owner_sum {n d : Nat}
    (W : Fin n→Fin d→R) (hW : CoordinateIndependent W) (P Q : Fin d→R) :
    dot P Q-dot (orthogonalResidual W hW P) (orthogonalResidual W hW Q)=
      finSum (fun i=>dot P (W i)*projectionCoefficients W hW Q i) := by
  have H := orthogonal_residual_pair W hW P Q
  rw [AwgnFieldProjection.dot_coordinates] at H
  have E : (fun i=>projectionCoefficients W hW Q i*dot P (W i))=
      (fun i=>dot P (W i)*projectionCoefficients W hW Q i) := funext (fun i=>by grind only)
  rw [E] at H
  grind only

theorem relative_score_tail_full_projection {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (P Q : Nat→Fin d→R) (U : Nat→R) (K : R)
    (Rr : RelativeScoreTail U (fun t=>dot (P t) (Q t)) K)
    (a b : Nat→R) (a0 : ∀ t,0≤a t) (b0 : ∀ t,0≤b t)
    (aL : RealConverges a 0) (bL : RealConverges b 0)
    (row : ∀ t,realAbs (finSum (fun i=>dot (P t) (W t i)*projectionCoefficients (W t) (hW t) (Q t) i))≤
       a t*(K-U t)+b t) :
    RelativeScoreTail U (fun t=>dot (orthogonalResidual (W t) (hW t) (P t))
      (orthogonalResidual (W t) (hW t) (Q t))) K := by
  apply relative_score_tail_add_same_deficit Rr a b a0 b0 aL bL
  intro t
  rw [full_projection_score_owner_sum]
  exact row t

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
