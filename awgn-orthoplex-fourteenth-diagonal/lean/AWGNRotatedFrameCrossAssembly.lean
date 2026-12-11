import AWGNRotatedNormalFrame
import AWGNWeightedNormalLineLimit
import AWGNPairWeightedProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum)

theorem dot_weighted_vector_eq_sum {n d : Nat} (V : Fin n→Fin d→R) (a : Fin n→R)
    (z : Fin d→R) : dot (coordinates V a) z=finSum (fun i=>a i*dot (V i) z) := by
  rw [dot_comm _ z,dot_coordinates]
  congr
  funext i
  rw [dot_comm z]

/-- Weighted cancellation against the two rotated axes yields two
exactly perpendicular projected aggregate centroids. -/
theorem grouped_cross_orthogonality {m a b : Nat} (V : Fin m→Fin (m+2)→R)
    (h : TrivialKernel (normalHead V)) (hi : AwgnFieldProjection.CoordinateIndependent V)
    (P : Fin a→Fin (m+2)→R) (Q : Fin b→Fin (m+2)→R)
    (α : Fin a→R) (β : Fin b→R) (p q : R) (hn : p≠0 ∨ q≠0) :
    let X := normalGraphX V h
    let Y := normalGraphY V h
    let E := normalRotateE X Y p q
    let F := normalRotateF X Y p q
    let RA := orthogonalResidual V hi (coordinates P α)
    let RB := orthogonalResidual V hi (coordinates Q β)
    (finSum (fun i=>α i*dot (orthogonalResidual V hi (P i)) E)=0)→
    (finSum (fun j=>β j*dot (orthogonalResidual V hi (Q j)) F)=0)→
    (∃ c:R,RA=(fun j=>c*F j)) ∧ (∃ c:R,RB=(fun j=>c*E j)) ∧ dot RA RB=0 := by
  intro X Y E F RA RB hE hF
  have aa : dot RA E=0 := by
    change dot (orthogonalResidual V hi (coordinates P α)) E=0
    rw [weighted_projection_residual_commute,dot_weighted_vector_eq_sum]
    exact hE
  have bb : dot RB F=0 := by
    change dot (orthogonalResidual V hi (coordinates Q β)) F=0
    rw [weighted_projection_residual_commute,dot_weighted_vector_eq_sum]
    exact hF
  have ar := (rotated_frame_normal_lines V h p q hn RA (orthogonal_residual_spec _ _ _)).1 aa
  have br := (rotated_frame_normal_lines V h p q hn RB (orthogonal_residual_spec _ _ _)).2 bb
  refine ⟨ar,br,?_⟩
  obtain ⟨c,hc⟩ := ar
  obtain ⟨e,he⟩ := br
  rw [hc,he,dot_scale_left_real,dot_scale_right_real,dot_comm F E]
  have H := (normal_graph_frame V h).2.2.2.2
  change dot X Y=0 at H
  have B := rotated_frame_orthogonal X Y p q H
  change dot E F=0 at B
  rw [B]
  grind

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
