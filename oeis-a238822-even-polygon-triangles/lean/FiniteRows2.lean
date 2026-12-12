import FiniteCore

namespace A238822Even.FiniteRelations

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_10 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 10 b.val c.val=true ∧
      selfImp table30 30 1 10 b.val c.val=true ∧
      tripleCheck table30 30 10 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_11 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 11 b.val c.val=true ∧
      selfImp table30 30 1 11 b.val c.val=true ∧
      tripleCheck table30 30 11 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_12 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 12 b.val c.val=true ∧
      selfImp table30 30 1 12 b.val c.val=true ∧
      tripleCheck table30 30 12 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_13 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 13 b.val c.val=true ∧
      selfImp table30 30 1 13 b.val c.val=true ∧
      tripleCheck table30 30 13 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_14 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 14 b.val c.val=true ∧
      selfImp table30 30 1 14 b.val c.val=true ∧
      tripleCheck table30 30 14 b.val c.val=true := by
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
