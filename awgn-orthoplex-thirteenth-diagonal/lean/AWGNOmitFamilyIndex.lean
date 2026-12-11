import AWGNSimplexFamilyNegativeRayDichotomyFiveSixResidual

namespace AwgnCompletion

/-- Increasing enumeration of the complement of a single index. -/
def omitFamilyIndex {q : Nat} (i : Fin (q+1)) (j : Fin q) : Fin (q+1) :=
  ⟨if j.val<i.val then j.val else j.val+1,by split <;> omega⟩

theorem omitFamilyIndex_not {q : Nat} (i : Fin (q+1)) (j : Fin q) : omitFamilyIndex i j≠i := by
  intro h
  have hx := congrArg Fin.val h
  change (if j.val<i.val then j.val else j.val+1)=i.val at hx
  split at hx <;> omega

theorem omitFamilyIndex_inj {q : Nat} (i : Fin (q+1)) : Function.Injective (omitFamilyIndex i) := by
  intro j k h
  have hx := congrArg Fin.val h
  change (if j.val<i.val then j.val else j.val+1)=(if k.val<i.val then k.val else k.val+1) at hx
  apply Fin.ext
  split at hx <;> split at hx <;> omega

theorem omitFamilyIndex_covers {q : Nat} (i j : Fin (q+1)) : j=i ∨ ∃ k,j=omitFamilyIndex i k := by
  by_cases eq : j=i
  · exact Or.inl eq
  right
  have ne : j.val≠i.val := fun e=>eq (Fin.ext e)
  by_cases lt : j.val<i.val
  · refine ⟨⟨j.val,by omega⟩,Fin.ext ?_⟩
    change j.val=(if j.val<i.val then j.val else j.val+1)
    rw [ite_eq_left lt]
  · let k : Fin q := ⟨j.val-1,by omega⟩
    refine ⟨k,Fin.ext ?_⟩
    change j.val=(if k.val<i.val then k.val else k.val+1)
    have h : ¬k.val<i.val := by dsimp [k];omega
    rw [ite_eq_right h]
    dsimp [k];omega

end AwgnCompletion
open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
