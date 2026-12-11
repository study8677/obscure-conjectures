import AWGNConnectedDependentSimplex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum)
open AwgnFieldToolkit (mul_nonneg mul_pos le_trans)

theorem positive_balance_common_polar_is_orthogonal {d q : Nat}
    (u : Fin q→Fin d→R) (v : Fin d→R) (l : Fin q→R)
    (lp : ∀ i,0<l i) (bal : coordinates u l=fun _=>0)
    (side : ∀ i,dot (u i) v≤0) : ∀ i,dot (u i) v=0 := by
  intro i
  have eq : finSum (fun j=>l j*dot (v) (u j))=0 := by
    rw [←dot_coordinates,bal,AwgnFieldProjection.dot_zero_right]
  have gn : ∀ j,0≤l j * (-(dot v (u j))) := by
    intro j
    rw [dot_comm]
    exact mul_nonneg (AwgnFieldToolkit.le_of_lt (lp j)) (by have H:=side j;grind only)
  have es : finSum (fun j=>l j*(-(dot v (u j))))=0 := by
    have F : (fun j=>l j*(-(dot v (u j))))=(fun j=>(-1:R)*(l j*dot v (u j))) := by
      funext j;grind only
    rw [F,AwgnFieldProjection.finSum_scale,eq,AwgnFieldToolkit.mul_zero]
  have H := finite_sum_entry_le (fun j=>l j*(-(dot v (u j)))) gn i
  rw [es,dot_comm] at H
  by_cases Z : dot (u i) v=0
  · exact Z
  · have K := mul_pos (lp i) (show 0< -(dot (u i) v) by have D:=side i;grind only)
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
