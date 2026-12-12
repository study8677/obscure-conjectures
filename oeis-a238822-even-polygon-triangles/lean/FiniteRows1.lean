import FiniteCore

namespace A238822Even.FiniteRelations

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_5 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 5 b.val c.val=true ∧
      selfImp table30 30 1 5 b.val c.val=true ∧
      tripleCheck table30 30 5 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_6 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 6 b.val c.val=true ∧
      selfImp table30 30 1 6 b.val c.val=true ∧
      tripleCheck table30 30 6 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_7 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 7 b.val c.val=true ∧
      selfImp table30 30 1 7 b.val c.val=true ∧
      tripleCheck table30 30 7 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_8 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 8 b.val c.val=true ∧
      selfImp table30 30 1 8 b.val c.val=true ∧
      tripleCheck table30 30 8 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_9 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 9 b.val c.val=true ∧
      selfImp table30 30 1 9 b.val c.val=true ∧
      tripleCheck table30 30 9 b.val c.val=true := by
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
