import AWGNOppositeRotationInterface

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates basisVec basis_spans CoordinateIndependent)

theorem fixed_orthogonal_map_surjective {d : Nat} (Q : FixedOrthogonalMap d)
    (y : Fin d→R) : ∃ x,Q.run x=y := by
  have I : CoordinateIndependent (fun i : Fin d=>basisVec (F:=R) i) := by
    intro c H i
    have E : dot (basisVec i) (coordinates (fun i : Fin d=>basisVec i) c)=0 := by
      rw [AwgnFieldProjection.dot_basis_left]
      exact H i
    rw [AwgnFieldProjection.dot_coordinates] at E
    have B : (fun j=>c j*dot (basisVec (F:=R) i) (basisVec j))=(fun j=>if j=i then c i else 0) := by
      funext j
      rw [AwgnFieldProjection.dot_basis_left]
      by_cases h : j=i <;> simp [basisVec,h,Ne.symm,AwgnFieldToolkit.mul_zero,Lean.Grind.Semiring.mul_one]
    rwa [B,AwgnFieldProjection.finSum_single] at E
  obtain ⟨c,hc⟩ := basis_spans _ (fixed_map_preserves_frame_independence Q _ I) y
  refine ⟨coordinates (fun i : Fin d=>basisVec i) c,?_⟩
  rw [fixed_orthogonal_map_coordinates]
  exact hc

noncomputable def fixedOrthogonalPull {d : Nat} (Q : FixedOrthogonalMap d)
    (y : Fin d→R) : Fin d→R := fun i=>dot (Q.run (basisVec i)) y

theorem fixed_orthogonal_pull_run {d : Nat} (Q : FixedOrthogonalMap d) (x : Fin d→R) :
    fixedOrthogonalPull Q (Q.run x)=x := by
  funext j
  unfold fixedOrthogonalPull
  rw [Q.dot_preserve,AwgnFieldProjection.dot_basis_left]

theorem fixed_orthogonal_run_pull {d : Nat} (Q : FixedOrthogonalMap d) (x : Fin d→R) :
    Q.run (fixedOrthogonalPull Q x)=x := by
  obtain ⟨y,hy⟩ := fixed_orthogonal_map_surjective Q x
  rw [←hy,fixed_orthogonal_pull_run]

theorem fixed_orthogonal_pull_limits {d : Nat} (Q : FixedOrthogonalMap d)
    (X : Nat→Fin d→R) (x : Fin d→R)
    (h : ∀ i,RealConverges (fun t=>X t i) (x i)) (j : Fin d) :
    RealConverges (fun t=>fixedOrthogonalPull Q (X t) j) (fixedOrthogonalPull Q x j) :=
  limit_dot _ _ _ _ (fun _=>limit_const _) h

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
