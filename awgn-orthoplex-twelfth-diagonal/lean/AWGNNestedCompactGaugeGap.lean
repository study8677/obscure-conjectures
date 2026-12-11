import AWGNMovingComplementExactZero

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
open AwgnFieldToolkit (le_of_lt div_mul_cancel mul_nonneg)

set_option maxHeartbeats 1100000 in
theorem nested_compact_gauge_gap {d : Nat}
    (g κ : Nat→R) (P : Nat→Fin d→R) (p : Fin d→R)
    (g0 : ∀ t,0≤g t) (κp : ∀ t,0<κ t)
    (gL : ∀ j,RealConverges (fun t=>g t*P t j) 0)
    (κL : ∀ j,RealConverges (fun t=>κ t*P t j) (p j))
    (nz : 0<dot p p) :
    RealConverges (fun t=>g t/κ t) 0 := by
  classical
  have H : ∃ j,p j≠0 := by
    by_cases H : ∃ j,p j≠0
    · exact H
    · have F : p=(fun _=>0) := by
        funext i
        by_cases I : p i=0
        · exact I
        · exact False.elim (H ⟨i,I⟩)
      have Z : dot p p=0 := by rw [F,AwgnFieldProjection.dot_zero_right]
      exact False.elim (by grind only)
  obtain ⟨i,hi⟩ := H
  let V := fun t=>realAbs (P t i)
  have L0 := limit_real_abs_general _ _ (gL i)
  have R0 : realAbs (0:R)=0 := by unfold realAbs;split <;> grind only
  have E0 : (fun t=>realAbs (g t*P t i))=(fun t=>g t*V t) := by
    funext t;rw [site_abs_mul_nonnegative _ _ (g0 t)]
  rw [E0,R0] at L0
  have L1 := limit_real_abs_general _ _ (κL i)
  have E1 : (fun t=>realAbs (κ t*P t i))=(fun t=>κ t*V t) := by
    funext t;rw [site_abs_mul_nonnegative _ _ (le_of_lt (κp t))]
  rw [E1] at L1
  have pos : 0<realAbs (p i) := by unfold realAbs;split <;> grind only
  have I := convergent_inverse_of_positive_limit (fun t=>κ t*V t) (realAbs (p i)) pos L1
  have G := limit_mul _ _ _ _ L0 I
  rw [AwgnFieldToolkit.zero_mul] at G
  obtain ⟨J,Hp⟩ := limit_strict_positive_eventually L1 pos
  intro ε ep
  obtain ⟨N,HN⟩ := G ε ep
  refine ⟨N+J,fun t ht=>?_⟩
  have Q := HN t (by omega)
  have Hp := Hp t (by omega)
  have ip := κp t
  have b := div_mul_cancel (a:=g t) (show κ t≠0 by grind only)
  have z := div_mul_cancel (a:=1) (show (κ t*V t)≠0 by grind only)
  have K : (g t/κ t)*(κ t*V t)=g t*V t := by grind only
  have J := congrArg (fun x:R=>x*(1/(κ t*V t))) K
  have E : g t/κ t=(g t*V t)*(1/(κ t*V t)) := by grind only
  change g t/κ t-0<ε ∧ 0-g t/κ t<ε
  rw [E]
  exact Q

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
