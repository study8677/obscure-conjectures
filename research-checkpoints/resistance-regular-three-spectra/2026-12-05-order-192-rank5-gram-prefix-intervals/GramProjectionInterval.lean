import Lean

namespace GramProjectionInterval

theorem square_window (z s disc : Int) (hs : 0 ≤ s)
    (lo : s*s ≤ disc) (hi : disc < (s+1)*(s+1)) :
    z*z ≤ disc ↔ -s ≤ z ∧ z ≤ s := by
  constructor
  · intro hz
    constructor
    · by_cases h : -s ≤ z
      · exact h
      · have ha : 0 ≤ -z - (s+1) := by omega
        have hb : 0 ≤ -z + (s+1) := by omega
        have hp := Int.mul_nonneg ha hb
        have hid : (-z-(s+1))*(-z+(s+1))=z*z-(s+1)*(s+1) := by grind
        omega
    · by_cases h : z ≤ s
      · exact h
      · have ha : 0 ≤ z-(s+1) := by omega
        have hb : 0 ≤ z+(s+1) := by omega
        have hp := Int.mul_nonneg ha hb
        have hid : (z-(s+1))*(z+(s+1))=z*z-(s+1)*(s+1) := by grind
        omega
  · intro ⟨a,b⟩
    have ha : 0 ≤ s-z := by omega
    have hb : 0 ≤ s+z := by omega
    have hp := Int.mul_nonneg ha hb
    have hid : (s-z)*(s+z)=s*s-z*z := by grind
    omega

theorem projected_quadratic_window (a b c s x : Int) (ha : 0 < a) (hs : 0 ≤ s)
    (lo : s*s ≤ b*b-a*c) (hi : b*b-a*c < (s+1)*(s+1)) :
    a*x*x + 2*b*x + c ≤ 0 ↔ -s ≤ a*x+b ∧ a*x+b ≤ s := by
  have hId : (a*x+b)*(a*x+b)-(b*b-a*c) = a*(a*x*x+2*b*x+c) := by grind
  rw [← square_window (a*x+b) s (b*b-a*c) hs lo hi]
  constructor
  · intro h
    have hp := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ a) h
    omega
  · intro h
    by_cases hq : a*x*x + 2*b*x+c ≤ 0
    · exact hq
    · have hPos : 0 < a*x*x + 2*b*x+c := by omega
      have hp := Int.mul_pos ha hPos
      omega

end GramProjectionInterval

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
