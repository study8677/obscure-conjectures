import AWGNAugmentedHeadRotationFour
import AWGNMovingOrthogonalBlock

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum CoordinateIndependent basisVec joinVectors)

theorem canonical_head_polar_transport {p d : Nat}
    (W : Fin p→Fin (p+d)→R) (ind : CoordinateIndependent W) :
    ∃ J : FixedOrthogonalMap (p+d),
      (∀ y,(∀ i,dot (W i) y=0)→∀ i,J.run y (Fin.castAdd d i)=0) ∧
      ∀ y,(∀ i,dot (J.run (W i)) y=0)→∀ i,y (Fin.castAdd d i)=0 := by
  obtain ⟨J,H⟩ := independent_rows_normal_is_fixed_tail W ind
  have JS (y : Fin (p+d)→R) (h : ∀ i,dot (W i) y=0) i : J.run y (Fin.castAdd d i)=0 :=
    H y (fun j=>by rw [dot_comm];exact h j) i
  refine ⟨J,JS,fun y hy=>?_⟩
  obtain ⟨z,rfl⟩ := fixed_orthogonal_map_surjective J y
  exact JS z (fun i=>by have G:=hy i;rwa [J.dot_preserve] at G)

theorem indexed_basis_head_independent {n d : Nat} :
    CoordinateIndependent (fun i : Fin n=>(basisVec (Fin.castAdd d i) : Fin (n+d)→R)) := by
  apply AwgnFieldProjection.orthogonal_independent
  · intro i
    rw [basis_dot_eq_iff]
    simp
    grind only
  · intro i j nd
    have ne : (Fin.castAdd d i : Fin (n+d))≠Fin.castAdd d j :=
      fun h=>nd (Fin.ext (congrArg (fun x : Fin (n+d)=>x.val) h))
    rw [basis_dot_eq_iff]
    simp only [Ne.symm ne,ite_false]

theorem last_independent_reference_residual {p d : Nat} (u : Fin (p+1)→Fin d→R)
    (ui : CoordinateIndependent u) :
    let B := fun i : Fin p=>u (Fin.castAdd 1 i)
    ∃ a : Fin p→R,
      let e := fun j=>u (Fin.natAdd p (0:Fin 1)) j-coordinates B a j
      (∀ i,dot (B i) e=0) ∧ 0<dot e e := by
  intro B
  have bi : CoordinateIndependent B := independent_prefix_rows u ui
  let x := u (Fin.natAdd p (0:Fin 1))
  let a := projectionCoefficients B bi x
  let e := orthogonalResidual B bi x
  refine ⟨a,fun i=>orthogonal_residual_spec B bi x i,?_⟩
  change 0<dot e e
  have p0 := AwgnFieldProjection.dot_self_nonneg e
  by_cases h : dot e e=0
  · have Q := AwgnFieldProjection.dot_self_eq_zero _ h
    let w : Fin (p+1)→R := Fin.addCases (fun i=> -a i) (fun _ : Fin 1=>1)
    have wz j : coordinates u w j=0 := by
      unfold w
      rw [append_last_coordinates,coordinates_negative_real]
      have H := Q j
      change x j-coordinates B a j=0 at H
      change -(coordinates B a j)+1*x j=0
      grind only
    have V := ui w wz (Fin.natAdd p (0:Fin 1))
    simp only [w,Fin.addCases_right] at V
    grind only
  · grind only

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
