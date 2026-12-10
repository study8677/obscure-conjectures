import AWGNPlanarFiveOptimum

namespace AwgnCompletion.PlanarAux
local notation "R" => RatCompletion

structure Lifted where
  plane : Point
  normal : R

def liftScore (a b : Lifted) : R := score a.plane b.plane+a.normal*b.normal

noncomputable def huge (A t sign : R) : Lifted := ⟨⟨sign*A,-A*t*t*(1/2)⟩,A*t⟩
def mid (B t sign : R) : Lifted := ⟨⟨0,sign*B⟩,-B*t⟩
def small (y : R) : Lifted := ⟨⟨0,y⟩,0⟩

theorem relaxation_pair_identities (A B t y p : R) :
    liftScore (huge A t 1) (huge A t (-1)) =
      -(A*A)+(A*t)*(A*t)+(A*t*t*(1/2))*(A*t*t*(1/2)) ∧
    liftScore (mid B t 1) (mid B t (-1)) = -(B*B)+(B*t)*(B*t) ∧
    liftScore (huge A t p) (mid B t 1) = -(3*(1/2):R)*A*B*t*t ∧
    liftScore (huge A t p) (mid B t (-1)) = -(1/2:R)*A*B*t*t ∧
    liftScore (huge A t p) (small y) = -(1/2:R)*A*t*t*y ∧
    liftScore (mid B t p) (small y) = p*B*y := by
  have H : (2:R)≠0 := by grind
  have D : ((1:R)/2)*2=1 := AwgnFieldToolkit.div_mul_cancel H
  simp only [liftScore,score,huge,mid,small]
  grind

end AwgnCompletion.PlanarAux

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
