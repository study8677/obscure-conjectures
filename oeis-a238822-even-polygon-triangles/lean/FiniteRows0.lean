import FiniteCore

namespace A238822Even.FiniteRelations

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_0 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 0 b.val c.val=true ∧
      selfImp table30 30 1 0 b.val c.val=true ∧
      tripleCheck table30 30 0 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_1 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 1 b.val c.val=true ∧
      selfImp table30 30 1 1 b.val c.val=true ∧
      tripleCheck table30 30 1 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_2 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 2 b.val c.val=true ∧
      selfImp table30 30 1 2 b.val c.val=true ∧
      tripleCheck table30 30 2 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_3 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 3 b.val c.val=true ∧
      selfImp table30 30 1 3 b.val c.val=true ∧
      tripleCheck table30 30 3 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_4 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 4 b.val c.val=true ∧
      selfImp table30 30 1 4 b.val c.val=true ∧
      tripleCheck table30 30 4 b.val c.val=true := by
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
