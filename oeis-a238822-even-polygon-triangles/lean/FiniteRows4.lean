import FiniteCore

namespace A238822Even.FiniteRelations

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_20 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 20 b.val c.val=true ∧
      selfImp table30 30 1 20 b.val c.val=true ∧
      tripleCheck table30 30 20 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_21 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 21 b.val c.val=true ∧
      selfImp table30 30 1 21 b.val c.val=true ∧
      tripleCheck table30 30 21 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_22 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 22 b.val c.val=true ∧
      selfImp table30 30 1 22 b.val c.val=true ∧
      tripleCheck table30 30 22 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_23 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 23 b.val c.val=true ∧
      selfImp table30 30 1 23 b.val c.val=true ∧
      tripleCheck table30 30 23 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_24 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 24 b.val c.val=true ∧
      selfImp table30 30 1 24 b.val c.val=true ∧
      tripleCheck table30 30 24 b.val c.val=true := by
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
