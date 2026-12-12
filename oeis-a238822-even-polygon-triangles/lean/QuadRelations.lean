import FiniteCore

namespace A238822Even.FiniteRelations

def pairDouble (m shift a b : Nat) : List Nat :=
  [a, (2*m-shift-a)%m, b, (2*m-shift-b)%m]

def quadCheck (l : List Int) (m shift a b : Nat) : Bool :=
  let ts := pairDouble m shift a b
  decide ((ts.map (lookup l)).sum=0) == stepStable m (m/2) ts

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem quad6_class :
    ∀ (shift : Fin 2) (a b : Fin 6), quadCheck table6 6 shift.val a.val b.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem quad30_class :
    ∀ (shift : Fin 2) (a b : Fin 30), quadCheck table30 30 shift.val a.val b.val=true := by
  decide +kernel

end A238822Even.FiniteRelations

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a}"
      count := count + 1
  logInfo m!"audited {count} local declarations"
