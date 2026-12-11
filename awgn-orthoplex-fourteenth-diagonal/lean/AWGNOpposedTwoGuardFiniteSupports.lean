import AWGNFourteenthOpposedTwoGuardAtMostThree

namespace AwgnCompletion

private def labels2 (x y : Fin 4) : Fin 2→Fin 4 := Fin.cases x (fun _=>y)
private def labels3 (x y z : Fin 4) : Fin 3→Fin 4 := Fin.cases x (Fin.cases y (fun _=>z))

private theorem labels2_exact (J : Fin 2→Fin 4) : labels2 (J 0) (J 1)=J := by
  funext i
  have h : i=0 ∨ i=1 := (by decide : ∀ i : Fin 2,i=0 ∨ i=1) i
  rcases h with rfl|rfl <;> rfl

private theorem labels3_exact (J : Fin 3→Fin 4) : labels3 (J 0) (J 1) (J 2)=J := by
  funext i
  have h : i=0 ∨ i=1 ∨ i=2 := (by decide : ∀ i : Fin 3,i=0 ∨ i=1 ∨ i=2) i
  rcases h with rfl|rfl|rfl <;> rfl

theorem two_guard_both_macros_pair_labels (J : Fin 2→Fin 4) :
    (∃ t,J t=0) → (∃ t,J t=1) → (∀ t,J t=0 ∨ J t=1) := by
  have table : ∀ x y : Fin 4,
      (∃ t,labels2 x y t=0) → (∃ t,labels2 x y t=1) → (∀ t,labels2 x y t=0 ∨ labels2 x y t=1) := by decide
  simpa only [labels2_exact] using table (J 0) (J 1)

theorem two_guard_both_macros_triangle_labels (J : Fin 3→Fin 4) :
    (∀ i j,J i=J j→i=j) → (∃ t,J t=0) → (∃ t,J t=1) →
      ∃ d : Fin 2,∀ t,J t=0 ∨ J t=1 ∨ J t=d.succ.succ := by
  have table : ∀ x y z : Fin 4,
      (∀ i j,labels3 x y z i=labels3 x y z j→i=j) → (∃ t,labels3 x y z t=0) → (∃ t,labels3 x y z t=1) →
        ∃ d : Fin 2,∀ t,labels3 x y z t=0 ∨ labels3 x y z t=1 ∨ labels3 x y z t=d.succ.succ := by decide
  simpa only [labels3_exact] using table (J 0) (J 1) (J 2)

end AwgnCompletion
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
