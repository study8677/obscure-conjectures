import AWGNOppositeOwnedGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot CoordinateIndependent coordinates basisVec)

theorem orthogonal_map_injective {d : Nat} (Q : FixedOrthogonalMap d)
    (x y : Fin d→R) (h : Q.run x=Q.run y) : x=y := by
  let z := fun j=>x j-y j
  have E : Q.run z=fun _=>0 := by
    have H := Q.mix_preserve x y 1 (-1)
    have eq (u v : Fin d→R) : vectorMix u v 1 (-1)=fun j=>u j-v j := by
      funext j; unfold vectorMix;grind only
    rw [eq,eq,h] at H
    have H₀ : (fun j=>Q.run y j-Q.run y j)=fun _=>0 := by funext j;grind only
    exact H.trans H₀
  have Z : dot z z=0 := by rw [←Q.dot_preserve z z,E,AwgnFieldProjection.dot_zero_right]
  have A := AwgnFieldProjection.dot_self_eq_zero z Z
  funext j
  have H := A j
  dsimp [z] at H
  grind only

theorem fixed_map_preserves_frame_independence {n d : Nat} (Q : FixedOrthogonalMap d)
    (E : Fin n→Fin d→R) (h : CoordinateIndependent E) :
    CoordinateIndependent (fun i=>Q.run (E i)) := by
  intro c H i
  have A : Q.run (coordinates E c)=Q.run (fun _=>0) := by
    rw [fixed_orthogonal_map_coordinates,fixed_orthogonal_map_zero]
    exact funext H
  exact h c (congrFun (orthogonal_map_injective Q _ _ A)) i

theorem fixed_map_preserves_residual {n d : Nat} (Q : FixedOrthogonalMap d)
    (E : Fin n→Fin d→R) (h : CoordinateIndependent E) (x : Fin d→R) :
    orthogonalResidual (fun i=>Q.run (E i)) (fixed_map_preserves_frame_independence Q E h) (Q.run x)=
      Q.run (orthogonalResidual E h x) := by
  apply orthogonal_residual_unique _ _ _ _ (projectionCoefficients E h x)
  · have F (u v : Fin d→R) : vectorMix u v 1 (-1)=fun j=>u j-v j := by
      funext j; unfold vectorMix;grind only
    unfold orthogonalResidual
    rw [←F,Q.mix_preserve,F,fixed_orthogonal_map_coordinates]
  · intro i
    rw [Q.dot_preserve,orthogonal_residual_spec]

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
