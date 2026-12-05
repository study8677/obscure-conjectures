import Lean

namespace Order99MomentCore

theorem no_nonnegative_population
    (l0 l1 h0 h1 h2 h3 h4 : Int)
    (lo : l0+l1=12) (hi : h0+h1+h2+h3+h4=87)
    (hx : l1+4*h1+9*h2+9*h3+16*h4=480)
    (hxy : -6*h1-12*h2-6*h3-12*h4 = -360)
    (hxz : -6*h1-6*h2-12*h3-12*h4 = -360)
    (hy : l0+4*h0+9*h1+16*h2+4*h3+9*h4=480)
    (hl : 0≤l0) (hh : 0≤h2) : False := by
  omega

end Order99MomentCore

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
