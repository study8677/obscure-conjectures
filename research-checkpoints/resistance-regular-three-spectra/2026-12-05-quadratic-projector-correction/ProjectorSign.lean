import Lean

namespace ProjectorCorrection

theorem ordered_root_denominator (numerator shift gap : Int) (hgap : gap < 0) :
    0 ≤ numerator * shift * gap ↔ numerator * shift ≤ 0 := by
  constructor
  · intro h
    by_cases hneg : numerator * shift ≤ 0
    · exact hneg
    · have hc : 0 < numerator * shift := by omega
      have hp := Int.mul_neg_of_pos_of_neg hc hgap
      omega
  · intro h
    exact Int.mul_nonneg_of_nonpos_of_nonpos h (Int.le_of_lt hgap)

theorem old_test_incompatible (numerator shift gap : Int) (hgap : gap < 0)
    (h : 0 < numerator * shift * gap) :
    numerator * shift < 0 := by
  by_cases hk : numerator * shift < 0
  · exact hk
  · have hn : 0 ≤ numerator * shift := by omega
    have hh := Int.mul_nonpos_of_nonneg_of_nonpos hn (Int.le_of_lt hgap)
    omega

end ProjectorCorrection

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let locals := env.constants.foldStage2
    (fun ns name _ => if env.isImportedConst name then ns else ns.push name) (#[] : Array Name)
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in locals do
    for a in (← collectAxioms n) do
      unless allowed.contains a do
        throwError "Nonstandard proof assumption {a} in {n}"
  logInfo m!"Recursively audited {locals.size} local declarations."
