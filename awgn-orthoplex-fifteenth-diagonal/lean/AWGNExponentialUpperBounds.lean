import AWGNExponentialLower

namespace AwgnCompletion
local notation "R" => RatCompletion

theorem real_exp_nonnegative_argument_geometric (x : R) (hx : 0≤x) :
    (1-x)*realExp x≤1 := by
  unfold realExp
  rw [dite_eq_left hx]
  exact positive_exp_geometric_cap x hx

theorem real_exp_nonnegative_argument_near_one (x ε : R)
    (hε : 0<ε) (h0 : 0≤x) (h : (1+ε)*x≤ε) : realExp x≤1+ε := by
  have L := real_exp_nonnegative_argument_geometric x h0
  have hp : 0<1-x := by
    by_cases H : 0<1-x
    · exact H
    · have E := AwgnFieldToolkit.mul_le_mul_of_nonneg_left
        (show 1≤x by grind) (show 0≤1+ε by grind)
      grind
  have T : 1≤(1-x)*(1+ε) := by grind
  by_cases H : realExp x≤1+ε
  · exact H
  · exfalso
    have P := AwgnFieldToolkit.mul_pos hp (show 0<realExp x-(1+ε) by grind)
    grind

theorem real_exp_negative_argument_scaled (x : R) (hx : x<0) :
    (1-x)*realExp x≤1 := by
  unfold realExp
  have h : ¬0≤x := by grind
  rw [dite_eq_right h]
  have hp : 0<positiveExp (-x) (by grind) := by
    have H := positive_exp_tangent (-x) (by grind)
    grind
  have hL := positive_exp_tangent (-x) (by grind)
  have hi := inverse_positive_of_positive _ hp
  have J : (1/(positiveExp (-x) (by grind)))*(positiveExp (-x) (by grind))=1 :=
    AwgnFieldToolkit.div_mul_cancel (by grind)
  have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hL (AwgnFieldToolkit.le_of_lt hi)
  grind

theorem real_exp_vanishes_quantitative (x ε : R)
    (hx : x<0) (h : 1≤ε*(1-x)) : realExp x≤ε := by
  have R0 := real_exp_negative_argument_scaled x hx
  by_cases H : realExp x≤ε
  · exact H
  · exfalso
    have E := AwgnFieldToolkit.mul_pos (show 0<1-x by grind)
      (show 0<realExp x-ε by grind)
    grind

theorem real_exp_vanishes_at_negative_infinity (x : Nat→R)
    (h : DivergesPositively (fun t=> -x t)) : RealConverges (fun t=>realExp (x t)) 0 := by
  intro ε he
  let A : R := 2/ε
  have eA : A*ε=2 := AwgnFieldToolkit.div_mul_cancel (by grind)
  have hA : 0<A := by
    have H := inverse_positive_of_positive ε he
    have K := AwgnFieldToolkit.mul_pos (show (0:R)<2 by grind) H
    dsimp [A]
    grind
  obtain ⟨N,hN⟩ := h A
  refine ⟨N,fun t ht=>?_⟩
  have H := hN t ht
  have hx : x t<0 := by grind
  have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (show A≤ -x t by grind)
    (AwgnFieldToolkit.le_of_lt he)
  have J' : 1≤(ε/2)*(1-x t) := by grind
  have K := real_exp_vanishes_quantitative (x t) (ε/2) hx J'
  have P := real_exp_nonnegative (x t)
  grind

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
