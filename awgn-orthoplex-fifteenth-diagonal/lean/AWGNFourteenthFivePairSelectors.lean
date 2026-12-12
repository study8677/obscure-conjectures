import AWGNTenthActualFourPairsEnergy

namespace AwgnCompletion

def spare_four_of_fiveSevenResidual (i : Fin 5) (j : Fin 4) : Fin 5 :=
  ⟨if j.val<i.val then j.val else j.val+1, by split <;> omega⟩

theorem spare_four_of_five_injectiveSevenResidual (i : Fin 5) (a b : Fin 4) :
    spare_four_of_fiveSevenResidual i a=spare_four_of_fiveSevenResidual i b→a=b := by
  have h : ∀ i a b,spare_four_of_fiveSevenResidual i a=spare_four_of_fiveSevenResidual i b→a=b := by decide
  exact h i a b

theorem spare_four_of_five_avoidsSevenResidual (i : Fin 5) (j : Fin 4) : spare_four_of_fiveSevenResidual i j≠i := by
  have h : ∀ i j,spare_four_of_fiveSevenResidual i j≠i := by decide
  exact h i j

theorem spare_four_of_five_coversSevenResidual (i j : Fin 5) : j=i ∨ ∃ k,j=spare_four_of_fiveSevenResidual i k := by
  have h : ∀ i j,j=i ∨ ∃ k,j=spare_four_of_fiveSevenResidual i k := by decide
  exact h i j

def spare_three_of_fiveSevenResidual (a b : Fin 5) (i : Fin 3) : Fin 5 :=
  ⟨if i.val<min a.val b.val then i.val else if i.val+1<max a.val b.val then i.val+1 else i.val+2,
    by have h := i.isLt
       split
       · exact Nat.lt_trans h (by decide)
       · split <;> omega⟩

theorem spare_three_of_five_validSevenResidual : ∀ (a b : Fin 5) (i : Fin 3),a≠b→
    spare_three_of_fiveSevenResidual a b i≠a ∧ spare_three_of_fiveSevenResidual a b i≠b := by decide

theorem spare_three_of_five_injectiveSevenResidual : ∀ (a b : Fin 5) (i j : Fin 3),a≠b→
    spare_three_of_fiveSevenResidual a b i=spare_three_of_fiveSevenResidual a b j→i=j := by decide

theorem spare_three_of_five_coversSevenResidual : ∀ (a b i : Fin 5),a≠b→
    i=a ∨ i=b ∨ ∃ j,i=spare_three_of_fiveSevenResidual a b j := by decide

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
