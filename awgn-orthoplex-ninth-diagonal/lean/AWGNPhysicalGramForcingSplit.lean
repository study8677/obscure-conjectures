import AWGNPairPhysicalMatrix
import AWGNRowRescaledGramSolve
import AWGNWeightedPairSiteSlack

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates dot_coordinates codeGram matVec
  finSum finSum_sub finSum_single CoordinateIndependent)

theorem arbitrary_rhs_axis_defect_solve {n d : Nat} (W : Fin n→Fin d→R)
    (wh : CoordinateIndependent W) (rhs : Fin n→R) :
    let x := linearSolve (codeGram W) (independent_gram_trivial W wh) rhs
    ∀ i,x i=rhs i+finSum (fun j=>axisDefect W i j*x j) := by
  intro x i
  have Eq := congrFun (linearSolve_spec (codeGram W) (independent_gram_trivial W wh) rhs) i
  change finSum (fun j=>dot (W i) (W j)*x j)=rhs i at Eq
  have E : (fun j=>axisDefect W i j*x j)=(fun j=>
      (if j=i then x i else 0)-dot (W i) (W j)*x j) := by
    funext j
    by_cases h : j=i
    · subst j
      simp [axisDefect] <;> grind only
    · simp [axisDefect,h,Ne.symm h] <;> grind only
  rw [E,finSum_sub,finSum_single,Eq]
  grind only

theorem matVec_add_grind {n : Nat} (A : Fin n→Fin n→R) (x y : Fin n→R) :
    matVec A (fun j=>x j+y j)=(fun i=>matVec A x i+matVec A y i) := by
  funext i
  unfold matVec
  have E : (fun j=>A i j*(x j+y j))=(fun j=>A i j*x j+A i j*y j) := by funext j;grind only
  rw [E,AwgnFieldProjection.finSum_add]

/-- Separate an unweighted vanishing RHS from the potentially enormous
heavy RHS. No relative assumption is needed on the free forcing. -/
theorem physical_gram_forcing_split {n d : Nat} (W : Fin n→Fin d→R)
    (wh : CoordinateIndependent W) (X : Fin d→R) (bH bF : Fin n→R)
    (b : ∀ i,dot (W i) X=bH i+bF i)
    (h c : R) (h0 : 0≤h) (c0 : 0≤c) (small : c*(n:R)≤1/2)
    (E : ∀ i j,realAbs (axisDefect W i j)≤c) (free : ∀ i,realAbs (bF i)≤h) :
    ∃ xH xF : Fin n→R,
      (∀ i,projectionCoefficients W wh X i=xH i+xF i) ∧
      (∀ i,xH i=bH i+finSum (fun j=>axisDefect W i j*xH j)) ∧
      (∀ i,realAbs (xF i)≤2*h) := by
  let k := independent_gram_trivial W wh
  let xH := linearSolve (codeGram W) k bH
  let xF := linearSolve (codeGram W) k bF
  have HC := arbitrary_rhs_axis_defect_solve W wh bH
  have FC := arbitrary_rhs_axis_defect_solve W wh bF
  have solve : projectionCoefficients W wh X=(fun i=>xH i+xF i) := by
    apply matVec_injective (codeGram W) k
    rw [matVec_add_grind]
    unfold projectionCoefficients
    rw [linearSolve_spec]
    have H := linearSolve_spec (codeGram W) k bH
    have F := linearSolve_spec (codeGram W) k bF
    rw [show matVec (codeGram W) xH=bH from H,show matVec (codeGram W) xF=bF from F]
    exact funext b
  have J := row_rescaled_gram_solve_preserves_profile (fun _ : Fin n=>(1:R)) xF bF (axisDefect W) c h
    (fun _=>by grind only) c0 h0 small (fun i j=>by simpa only [Lean.Grind.Semiring.mul_one] using E i j)
    (fun i=>by simpa only [Lean.Grind.Semiring.mul_one] using free i) FC
  exact ⟨xH,xF,congrFun solve,HC,fun i=>by simpa only [Lean.Grind.Semiring.mul_one] using J i⟩

theorem bounded_receiver_free_forcing_score {n d : Nat}
    (W : Fin n→Fin d→R) (Z : Fin d→R) (x : Fin n→R) (h M : R)
    (xb : ∀ i,realAbs (x i)≤2*h)
    (wz : ∀ i,realAbs (dot Z (W i))≤M) :
    realAbs (dot Z (coordinates W x))≤(n:R)*2*h*M := by
  rw [dot_coordinates]
  have E := abs_sum_of_caps _ _ (fun i=>abs_product_of_caps _ _ _ _ (xb i) (wz i))
  rw [finSum_const_real] at E
  exact AwgnFieldToolkit.le_trans E (by grind only)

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
