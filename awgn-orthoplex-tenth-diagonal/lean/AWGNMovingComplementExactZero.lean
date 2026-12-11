import AWGNMovingIndependentProbeCancel

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors codeGram CoordinateIndependent)

theorem moving_independent_square_frame_tail {d : Nat}
    (E : Nat→Fin d→Fin d→R) (E0 : Fin d→Fin d→R)
    (ei : CoordinateIndependent E0)
    (el : ∀ i j,RealConverges (fun t=>E t i j) (E0 i j)) :
    ∃ N : Nat,∀ t,N≤t→CoordinateIndependent (E t) := by
  have G i j : RealConverges (fun t=>codeGram (E t) i j) (codeGram E0 i j) :=
    limit_dot _ _ _ _ (el i) (el j)
  have h := independent_gram_trivial E0 ei
  obtain ⟨N,H⟩ := limit_invertibility_stable (fun t=>codeGram (E t)) (codeGram E0)
    (matrixInverse (codeGram E0) h) G (matrix_inverse_left _ h)
  refine ⟨N,fun t Nt x hx i=>H t Nt x ((AwgnFieldProjection.codeGram_kernel_iff (E t) x).mpr hx) i⟩

/-- Exact cancellation of all fixed normal probes kills a vector in the
moving physical normal space once the joined frame is independent. -/
theorem moving_normal_space_probes_exact_zero {n m : Nat}
    (W : Nat→Fin n→Fin (n+m)→R) (W0 : Fin n→Fin (n+m)→R) (E : Fin m→Fin (n+m)→R)
    (WI : CoordinateIndependent W0) (EI : CoordinateIndependent E)
    (cross : ∀ i j,dot (W0 i) (E j)=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) :
    ∃ N : Nat,∀ t,N≤t→∀ x : Fin (n+m)→R,
      (∀ i,dot (W t i) x=0)→(∀ i,dot (E i) x=0)→∀ j,x j=0 := by
  let B := fun t=>joinVectors (W t) E
  let B0 := joinVectors W0 E
  have BI : CoordinateIndependent B0 := AwgnFieldProjection.independent_orthogonal_join W0 E WI EI cross
  have BL i j : RealConverges (fun t=>B t i j) (B0 i j) := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>B t i j) (B0 i j))
      (fun i=>?_) (fun i=>?_) i
    · simpa only [B,B0,joinVectors,Fin.addCases_left] using WL i j
    · simpa only [B,B0,joinVectors,Fin.addCases_right] using limit_const (E i j)
  obtain ⟨N,NI⟩ := moving_independent_square_frame_tail B B0 BI BL
  refine ⟨N,fun t Nt x wx ex j=>?_⟩
  have orth i : dot x (B t i)=0 := by
    rw [dot_comm]
    refine Fin.addCases (motive:=fun i=>dot (B t i) x=0) (fun i=>?_) (fun i=>?_) i
    · simpa only [B,joinVectors,Fin.addCases_left] using wx i
    · simpa only [B,joinVectors,Fin.addCases_right] using ex i
  obtain ⟨a,ae⟩ := AwgnFieldProjection.basis_spans (B t) (NI t Nt) x
  have H : dot x x=0 := by
    rw [←ae,AwgnFieldProjection.dot_coordinates]
    -- Work with the original left vector; rewriting both occurrences
    -- would replace the argument of the available orthogonality proof.
    have eq i : dot (coordinates (B t) a) (B t i)=0 := by rw [ae];exact orth i
    have Z : (fun i=>a i*dot (coordinates (B t) a) (B t i))=(fun _=>0) := by
      funext i;rw [eq,AwgnFieldToolkit.mul_zero]
    rw [Z,AwgnFieldProjection.finSum_zero]
  exact AwgnFieldProjection.dot_self_eq_zero x H j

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
