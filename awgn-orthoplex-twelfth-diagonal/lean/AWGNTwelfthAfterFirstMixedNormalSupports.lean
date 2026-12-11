import AWGNMinimalNonacutePositiveCircuit
import AWGNNormalCircuitExcessGuardBudget
import AWGNTwelfthRankThreeMixedPairCircuit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)

set_option maxHeartbeats 5000000 in
theorem remaining_guard_normal_plane_supports {n z f : Nat}
    (W : Fin n→Fin (n+2)→R) (WI : CoordinateIndependent W)
    (G : Fin (n+2)→R) (Gp : 0<dot G G) (gn : ∀ j,dot (W j) G=0)
    (X : Fin z→Fin (n+2)→R) (xn : ∀ i j,dot (W j) (X i)=0)
    (nz : ∀ i,∃ j,X i j≠0) (gx : ∀ i,dot G (X i)≤0)
    (xx : ∀ i j,i≠j→dot (X i) (X j)≤0)
    (Y : Fin f→Fin (n+2)→R) (yn : ∀ i j,dot (W j) (Y i)=0)
    (gy : ∀ i,dot G (Y i)≤0) (xy : ∀ i j,dot (X i) (Y j)≤0) :
    let D : Fin (z+1)→Fin (n+2)→R := Fin.cases G X
    (CoordinateIndependent D ∧ z≤1) ∨
    ∃ (a : Nat) (I : Fin (a+1)→Fin (z+1)) (c : Fin (a+1)→R),
      Function.Injective I ∧ (∀ i,0<c i) ∧ coordinates (fun i=>D (I i)) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>D (I (omitFamilyIndex j i)))) ∧
      (∀ j i,dot (D (I i)) (Y j)=0) ∧
      (∀ l, (∀ j,I j≠l)→∀ j,dot (D (I j)) (D l)=0) ∧
      (a=1 ∨ (a=2 ∧ (∃ i,I i=0) ∧ Y=(fun _ _=>0) ∧ ∀ l,∃ j,I j=l)) := by
  intro D
  classical
  obtain ⟨Q,_,ind⟩ := fixed_normal_subspace_dot_compression (d:=2) W WI
  have dn i j : dot (W j) (D i)=0 := Fin.cases
    (motive:=fun i=>dot (W j) (D i)=0) (gn j) (fun i=>xn i j) i
  have dg : ∃ j,G j≠0 := by
    apply Classical.byContradiction
    intro no

    have E : G=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun ne=>no ⟨j,ne⟩))
    have Z : dot G G=0 := by
      rw [E]
      simp [dot,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero]
    rw [Z] at Gp
    grind only
  have dz : ∀ i,∃ j,D i j≠0 :=
    Fin.cases (motive:=fun i=>∃ j,D i j≠0) dg nz
  have off (i j : Fin (z+1)) : i≠j→dot (D i) (D j)≤0 := by
    refine Fin.cases (motive:=fun i=>i≠j→dot (D i) (D j)≤0) ?_ ?_ i
    · exact Fin.cases (motive:=fun j=>(0:Fin (z+1))≠j→dot G (D j)≤0) (fun e=>(e rfl).elim) (fun j _=>gx j) j
    · intro i
      refine Fin.cases (motive:=fun j=>i.succ≠j→dot (X i) (D j)≤0) ?_ ?_ j
      · intro _
        rw [show D 0=G from rfl,dot_comm]
        exact gx i
      · exact fun j e=>xx i j (fun h=>e (congrArg Fin.succ h))
  by_cases independent : CoordinateIndependent D
  · have le := AwgnFieldProjection.ambient_dimension_bound _ (ind D dn independent)
    exact Or.inl ⟨independent,by omega⟩
  obtain ⟨a,I,c,lo,ii,cp,cz,base⟩ := minimal_nonacute_positive_circuit D dz off independent
  have le := AwgnFieldProjection.ambient_dimension_bound _
    (ind _ (fun i j=>dn (I (omitFamilyIndex 0 i)) j) (base 0))
  have py j i : dot (D (I i)) (Y j)=0 := positive_dependency_polar_is_orthogonal _ c cp cz (Y j)
    (fun i=>Fin.cases (motive:=fun l=>dot (D l) (Y j)≤0) (gy j) (fun l=>xy l j) (I i)) i
  have pd l (out : ∀ j,I j≠l) j : dot (D (I j)) (D l)=0 :=
    positive_dependency_polar_is_orthogonal _ c cp cz (D l) (fun i=>off (I i) l (out i)) j
  refine Or.inr ⟨a,I,c,ii,cp,cz,base,py,pd,?_⟩
  by_cases one : a=1
  · exact Or.inl one
  have two : a=2 := by omega
  subst a
  have limit (U : Fin (n+2)→R) (un : ∀ j,dot (W j) U=0)
      (up : ∀ j,dot (D (I j)) U≤0) (une : 0<dot U U) : False := by
    let T : Fin 1→Fin (n+2)→R := fun _=>U
    have bad := normal_circuit_spare_independent_rows_budget W WI _ (fun i j=>dn (I i) j) c cp cz
      (base 0) T (fun _=>un) (one_row_independent_of_positive U une) (fun i _=>up i)
    omega
  have all l : ∃ j,I j=l := by
    apply Classical.byContradiction
    intro no

    obtain ⟨j,ne⟩ := dz l
    have pos : 0<dot (D l) (D l) := by
      have ge := AwgnFieldProjection.dot_self_nonneg (D l)
      apply Classical.byContradiction
      intro h
      have eq : dot (D l) (D l)=0 := by grind only
      exact ne (AwgnFieldProjection.dot_self_eq_zero _ eq j)
    exact limit (D l) (dn l) (fun i=>off (I i) l (fun eq=>no ⟨i,eq⟩)) pos
  have zeroY j : Y j=(fun _=>0) := by
    have ge := AwgnFieldProjection.dot_self_nonneg (Y j)
    have notpos : ¬0<dot (Y j) (Y j) := fun pos=>limit (Y j) (yn j)
      (fun i=>by rw [py j i]; exact AwgnFieldToolkit.le_refl) pos
    exact funext (AwgnFieldProjection.dot_self_eq_zero _ (by grind only))
  exact Or.inr ⟨rfl,all 0,funext zeroY,all⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
