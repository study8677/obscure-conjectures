import AWGNTriangleSingletonNormalSolve

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum codeGram CoordinateIndependent)

/-- Solve the nested balance at fixed independent probes. The full error
has limit zero even though the exact equations were on probes only. -/
theorem moving_independent_probe_cancel {m d : Nat}
    (C : Nat→Fin m→Fin d→R) (E : Fin m→Fin d→R) (U : Nat→Fin d→R)
    (u : Fin d→R) (a : Fin m→R) (ei : CoordinateIndependent E)
    (cL : ∀ i j,RealConverges (fun t=>C t i j) (E i j))
    (uL : ∀ j,RealConverges (fun t=>U t j) (u j))
    (base : coordinates E a=(fun j=> -(u j))) :
    ∃ J : Nat,∃ b : Nat→Fin m→R,(∀ i,RealConverges (fun t=>b t i) (a i)) ∧
      (∀ t i,dot (E i) (fun j=>U (t+J) j+coordinates (C (t+J)) (b t) j)=0) ∧
      (∀ j,RealConverges (fun t=>U (t+J) j+coordinates (C (t+J)) (b t) j) 0) := by
  let Q := fun t i j=>dot (E j) (C t i)
  let Q0 := fun i j=>dot (E j) (E i)
  let T := fun t j=> -(dot (E j) (U t))
  let y := fun j=> -(dot (E j) u)
  have EQ : Q0=codeGram E := by funext i j;exact dot_comm _ _
  have qi : CoordinateIndependent Q0 := by
    rw [EQ]
    intro k h i
    apply independent_gram_trivial E ei k _ i
    intro j
    have T : AwgnFieldProjection.matVec (codeGram E) k j=coordinates (codeGram E) k j := by
      unfold AwgnFieldProjection.matVec coordinates
      congr 1
      funext l
      rw [AwgnFieldProjection.codeGram_symm E j l]
      grind only
    rw [T]
    exact h j
  have QL i j : RealConverges (fun t=>Q t i j) (Q0 i j) :=
    limit_dot _ _ _ _ (fun _=>limit_const _) (cL i)
  have TL j : RealConverges (fun t=>T t j) (y j) :=
    limit_neg _ _ (limit_dot _ _ _ _ (fun _=>limit_const _) uL)
  have b0 : coordinates Q0 a=y := by
    funext j
    change finSum (fun i=>a i*dot (E j) (E i))=_
    rw [←dot_coordinates,base]
    have X : (fun l=> -(u l))=(fun l=>(-1:R)*u l) := by funext l;grind only
    rw [X,dot_scale_right_real]
    dsimp [y]
    grind only
  obtain ⟨J,b,bL,bb⟩ := moving_square_basis_exact_tail Q Q0 T y a qi QL TL b0
  refine ⟨J,b,bL,?_,?_⟩
  · intro t i
    have H := congrFun (bb t) i
    change finSum (fun j=>b t j*dot (E i) (C (t+J) j))= -(dot (E i) (U (t+J))) at H
    rw [←dot_coordinates] at H
    rw [AwgnFieldProjection.dot_add_right,H]
    grind only
  · intro j
    have C' i := limit_mul _ _ _ _ (bL i) (convergence_after_common_tail _ _ (cL i j) J)
    have Y := limit_finSum _ (fun i=>a i*E i j) C'
    change RealConverges (fun t=>coordinates (C (t+J)) (b t) j) (coordinates E a j) at Y
    rw [base] at Y
    have Q := limit_add _ _ _ _ (convergence_after_common_tail _ _ (uL j) J) Y
    rwa [show u j+ -(u j)=0 by grind only] at Q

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
