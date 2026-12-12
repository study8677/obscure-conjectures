import FiniteCore

namespace A238822Even.FiniteRelations

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_15 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 15 b.val c.val=true ∧
      selfImp table30 30 1 15 b.val c.val=true ∧
      tripleCheck table30 30 15 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_16 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 16 b.val c.val=true ∧
      selfImp table30 30 1 16 b.val c.val=true ∧
      tripleCheck table30 30 16 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_17 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 17 b.val c.val=true ∧
      selfImp table30 30 1 17 b.val c.val=true ∧
      tripleCheck table30 30 17 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_18 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 18 b.val c.val=true ∧
      selfImp table30 30 1 18 b.val c.val=true ∧
      tripleCheck table30 30 18 b.val c.val=true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row30_19 :
    ∀ (b c : Fin 30),
      selfImp table30 30 0 19 b.val c.val=true ∧
      selfImp table30 30 1 19 b.val c.val=true ∧
      tripleCheck table30 30 19 b.val c.val=true := by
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
