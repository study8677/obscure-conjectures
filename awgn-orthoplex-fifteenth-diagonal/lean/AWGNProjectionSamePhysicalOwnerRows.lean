import AWGNProjectionReindex
import AWGNPreparedTwoBlockRelativeScore

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_sub coordinates CoordinateIndependent)

theorem orthogonal_residual_same_row_sets {r k d : Nat}
    (A : Fin r→Fin d→R) (B : Fin k→Fin d→R)
    (ai : CoordinateIndependent A) (bi : CoordinateIndependent B)
    (ab : ∀ i,∃ j,A i=B j) (ba : ∀ j,∃ i,A i=B j) (x : Fin d→R) :
    orthogonalResidual A ai x=orthogonalResidual B bi x := by
  let P := orthogonalResidual A ai x
  let Q := orthogonalResidual B bi x
  let w := fun j=>P j-Q j
  have wa i : dot (A i) w=0 := by
    change dot (A i) (fun j=>P j-Q j)=0
    rw [dot_sub,show dot (A i) P=0 from orthogonal_residual_spec _ _ _ _]
    obtain ⟨j,e⟩ := ab i
    rw [e,show dot (B j) Q=0 from orthogonal_residual_spec _ _ _ _]
    grind only
  have wb j : dot (B j) w=0 := by
    obtain ⟨i,e⟩ := ba j
    rw [←e];exact wa i
  have res : w=(fun j=>coordinates B (projectionCoefficients B bi x) j-
    coordinates A (projectionCoefficients A ai x) j) := by
    funext j
    dsimp [P,Q,w,orthogonalResidual]
    grind only
  have PA (α : Fin r→R) : dot w (coordinates A α)=0 := by
    rw [AwgnFieldProjection.dot_coordinates]
    simp only [dot_comm w,wa,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
  have PB (α : Fin k→R) : dot w (coordinates B α)=0 := by
    rw [AwgnFieldProjection.dot_coordinates]
    simp only [dot_comm w,wb,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
  have ww : dot w w=0 := by
    conv => lhs; arg 2; rw [res]
    rw [dot_sub,PB,PA]
    grind only
  funext j
  have E := AwgnFieldProjection.dot_self_eq_zero w ww j
  change P j-Q j=0 at E
  change P j=Q j
  grind only

theorem physical_owner_projection_independent_of_cover {m n r k a d : Nat}
    (W : Fin n→Fin d→R) (o : Fin n→CentroidBlock m)
    (A : Fin a→CentroidBlock m) (p : Fin r→Fin n) (q : Fin k→Fin n)
    (hp : CoordinateIndependent (fun i=>W (p i))) (hq : CoordinateIndependent (fun i=>W (q i)))
    (pa : ∀ j,∃ i,o (p j)=A i) (qa : ∀ j,∃ i,o (q j)=A i)
    (pall : ∀ j,(∃ i,o j=A i)→∃ k,p k=j) (qall : ∀ j,(∃ i,o j=A i)→∃ k,q k=j)
    (x : Fin d→R) :
    orthogonalResidual (fun i=>W (p i)) hp x=orthogonalResidual (fun i=>W (q i)) hq x := by
  apply orthogonal_residual_same_row_sets
  · intro i
    obtain ⟨k,e⟩ := qall (p i) (pa i)
    exact ⟨k,congrArg W e.symm⟩
  · intro j
    obtain ⟨k,e⟩ := pall (q j) (qa j)
    exact ⟨k,congrArg W e⟩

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
