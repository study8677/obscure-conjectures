import Lean

namespace Order105Congruence

theorem no_integral_population (x y z : Int) (h : 3*x = 6*y - 6*z + 4) : False := by
  omega

end Order105Congruence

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
