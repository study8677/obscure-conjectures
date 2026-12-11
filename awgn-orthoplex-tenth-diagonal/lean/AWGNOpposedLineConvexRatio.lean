import AWGNDualSimplexConvexBalance

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_pos div_mul_cancel)

theorem opposed_line_positive_convex_ratio {d : Nat} (x : Fin d→R)
    (c e : R) (neg : c*e<0) :
    ∃ r : R,0<r ∧ (∀ j,c*x j+r*(e*x j)=0) ∧ e≠0 := by
  have en : e≠0 := by
    intro h
    rw [h,AwgnFieldToolkit.mul_zero] at neg
    grind only
  have cp : 0< -(c*e) := by grind only
  have ep : 0<e*e := by
    by_cases h : 0<e
    · exact mul_pos h h
    · have hn : 0< -e := by grind only
      have s := mul_pos hn hn
      grind only
  have E := div_mul_cancel (a:=c) en
  have F := div_mul_cancel (a:=(1:R)) (show e*e≠0 by grind only)
  have P := mul_pos cp (inverse_positive_of_positive _ ep)
  have H : -(c/e)=(-(c*e))*((1:R)/(e*e)) := by
    have C : (-(c/e)*(e*e))= -(c*e) := by grind only
    have D := congrArg (fun z:R=>z*((1:R)/(e*e))) C
    grind only
  refine ⟨-(c/e),H ▸ P,?_,en⟩
  intro j
  grind only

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
