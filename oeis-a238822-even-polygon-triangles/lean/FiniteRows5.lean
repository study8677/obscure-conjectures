import FiniteCore

namespace A238822Even.FiniteRelations

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_25 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 25 b.val c.val=true ∧
      selfImp table30 30 1 25 b.val c.val=true ∧
      tripleCheck table30 30 25 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_26 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 26 b.val c.val=true ∧
      selfImp table30 30 1 26 b.val c.val=true ∧
      tripleCheck table30 30 26 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_27 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 27 b.val c.val=true ∧
      selfImp table30 30 1 27 b.val c.val=true ∧
      tripleCheck table30 30 27 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_28 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 28 b.val c.val=true ∧
      selfImp table30 30 1 28 b.val c.val=true ∧
      tripleCheck table30 30 28 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_29 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 29 b.val c.val=true ∧
      selfImp table30 30 1 29 b.val c.val=true ∧
      tripleCheck table30 30 29 b.val c.val=true := by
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
