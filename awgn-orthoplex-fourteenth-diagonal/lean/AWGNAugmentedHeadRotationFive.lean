import AWGNTriangleReferenceGeometry
import AWGNAllSingularBoundedGeneral
import AWGNFixedOrthogonalInverse

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates finSum CoordinateIndependent basisVec joinVectors)

theorem rotate_augmented_head_five {n : Nat}
    (x : Fin (n+5)→R) (xp : 0<dot x x) (xh : ∀ i : Fin n,x (Fin.castAdd 5 i)=0) :
    let B : Fin n→Fin (n+5)→R := fun i=>basisVec (Fin.castAdd 5 i)
    let A : Fin (n+1)→Fin (n+5)→R := joinVectors B (fun _ : Fin 1=>x)
    ∃ J : FixedOrthogonalMap (n+5),
      (∀ y,(∀ i,dot (A i) y=0)→∀ i,J.run y (Fin.castAdd 4 i)=0) ∧
      (∀ y,(∀ i,dot (J.run (A i)) y=0)→∀ i,y (Fin.castAdd 4 i)=0) := by
  intro B A
  have Bi : CoordinateIndependent B := by
    intro c cz i
    have E : (fun j=>c j*B j (Fin.castAdd 5 i))=(fun j=>if j=i then c j else 0) := by
      funext j
      by_cases H : j=i
      · subst j
        simp [B,basisVec,Lean.Grind.Semiring.mul_one]
      · have K : Fin.castAdd 5 i ≠ Fin.castAdd 5 j := by
          intro E
          exact H (Fin.ext (congrArg (fun q : Fin (n+5)=>q.val) E.symm))
        simp [B,basisVec,H,K,AwgnFieldToolkit.mul_zero]
    have H := cz (Fin.castAdd 5 i)
    rwa [E,AwgnFieldProjection.finSum_single] at H
  have ai : CoordinateIndependent A :=
    AwgnFieldProjection.independent_orthogonal_join B (fun _ : Fin 1=>x) Bi
      (one_row_independent_of_positive x xp) (fun i _=>by
        unfold B
        rw [dot_comm,basis_dot,xh])
  obtain ⟨J,H⟩ := independent_rows_normal_is_fixed_tail (m:=n+1) (d:=4) A ai
  have JZ y (hy : ∀ i,dot (A i) y=0) i := H y (fun j=>by rw [dot_comm];exact hy j) i
  refine ⟨J,JZ,?_⟩
  intro y hy
  obtain ⟨z,rfl⟩ := fixed_orthogonal_map_surjective J y
  exact JZ z (fun i=>by have T := hy i; rwa [J.dot_preserve] at T)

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
