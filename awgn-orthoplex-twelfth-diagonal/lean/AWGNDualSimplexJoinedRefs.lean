import AWGNSimplexSingletonReferenceBasis
import AWGNRotatedDualSimplexSolve
import AWGNDualMacroFixedLineRoutes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent joinVectors)

theorem dual_simplex_fixed_normal_head {n p q : Nat}
    (W0 : Fin n→Fin (n+((p+q)+1))→R) (Wi : CoordinateIndependent W0)
    (a : Fin p→Fin (n+((p+q)+1))→R) (b : Fin q→Fin (n+((p+q)+1))→R)
    (ai : CoordinateIndependent a) (bi : CoordinateIndependent b)
    (an : ∀ i j,dot (W0 j) (a i)=0) (bn : ∀ i j,dot (W0 j) (b i)=0)
    (ab : ∀ i j,dot (a i) (b j)=0) :
    let H := joinVectors W0 (joinVectors a b)
    CoordinateIndependent H ∧
    ∀ y : Fin (n+((p+q)+1))→R,
      (∀ i,dot (W0 i) y=0)→(∀ i,dot (a i) y=0)→(∀ i,dot (b i) y=0)→
      ∀ i,dot (H i) y=0 := by
  intro H
  let V := joinVectors a b
  have Vi : CoordinateIndependent V := AwgnFieldProjection.independent_orthogonal_join a b ai bi ab
  have Vn i j : dot (W0 j) (V i)=0 := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [V,joinVectors,Fin.addCases_left] using an i j
    · simpa only [V,joinVectors,Fin.addCases_right] using bn i j
  refine ⟨AwgnFieldProjection.independent_orthogonal_join W0 V Wi Vi (fun i j=>Vn j i),?_⟩
  intro y ny ay by' i
  refine Fin.addCases (fun i=>?_) (fun i=>?_) i
  · simpa only [H,joinVectors,Fin.addCases_left] using ny i
  · rw [show H (Fin.natAdd n i)=V i by simp only [H,V,joinVectors,Fin.addCases_right]]
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [V,joinVectors,Fin.addCases_left] using ay i
    · simpa only [V,joinVectors,Fin.addCases_right] using by' i

theorem dual_simplex_add_common_divergence {n p q : Nat}
    (W0 : Fin n→Fin (n+((p+q)+1))→R)
    (a : Fin p→Fin (n+((p+q)+1))→R) (b : Fin q→Fin (n+((p+q)+1))→R)
    (y : Fin (n+((p+q)+1))→R) (ai : CoordinateIndependent a) (bi : CoordinateIndependent b)
    (an : ∀ i j,dot (W0 j) (a i)=0) (bn : ∀ i j,dot (W0 j) (b i)=0)
    (ab : ∀ i j,dot (a i) (b j)=0) (yp : 0<dot y y)
    (yn : ∀ i,dot (W0 i) y=0) (ay : ∀ i,dot (a i) y=0) (by' : ∀ i,dot (b i) y=0) :
    let V := Fin.cases y (joinVectors a b)
    CoordinateIndependent V ∧ ∀ i j,dot (W0 j) (V i)=0 := by
  intro V
  let H := joinVectors a b
  have Hi : CoordinateIndependent H := AwgnFieldProjection.independent_orthogonal_join a b ai bi ab
  have Hy i : dot y (H i)=0 := by
    rw [dot_comm]
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [H,joinVectors,Fin.addCases_left] using ay i
    · simpa only [H,joinVectors,Fin.addCases_right] using by' i
  refine ⟨append_singleton_orthogonal_basis_general H y Hi yp Hy,?_⟩
  intro i j
  refine Fin.cases (yn j) (fun i=>?_) i
  change dot (W0 j) (H i)=0
  refine Fin.addCases (fun i=>?_) (fun i=>?_) i
  · simpa only [H,joinVectors,Fin.addCases_left] using an i j
  · simpa only [H,joinVectors,Fin.addCases_right] using bn i j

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
