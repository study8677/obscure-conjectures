import AWGNOmitFamilyIndex

namespace AwgnCompletion

/-- Re-use complement enumeration in the complementary index space. -/
noncomputable def omitTwoFamilyIndices {q : Nat} (i j : Fin (q+2)) (ne : i≠j) (k : Fin q) : Fin (q+2) :=
  let w := Classical.choose ((omitFamilyIndex_covers i j).resolve_left (Ne.symm ne))
  omitFamilyIndex i (omitFamilyIndex w k)

theorem omitTwoFamilyIndices_left {q : Nat} (i j : Fin (q+2)) (ne : i≠j) (k : Fin q) :
    omitTwoFamilyIndices i j ne k≠i := omitFamilyIndex_not _ _

theorem omitTwoFamilyIndices_right {q : Nat} (i j : Fin (q+2)) (ne : i≠j) (k : Fin q) :
    omitTwoFamilyIndices i j ne k≠j := by
  intro h
  let w := Classical.choose ((omitFamilyIndex_covers i j).resolve_left (Ne.symm ne))
  have E : j=omitFamilyIndex i w := Classical.choose_spec ((omitFamilyIndex_covers i j).resolve_left (Ne.symm ne))
  have H : omitFamilyIndex i (omitFamilyIndex w k)=omitFamilyIndex i w := h.trans E
  exact omitFamilyIndex_not w k (omitFamilyIndex_inj i H)

theorem omitTwoFamilyIndices_inj {q : Nat} (i j : Fin (q+2)) (ne : i≠j) :
    Function.Injective (omitTwoFamilyIndices i j ne) := by
  intro a b h
  exact omitFamilyIndex_inj _ (omitFamilyIndex_inj i h)

theorem omitTwoFamilyIndices_covers {q : Nat} (i j k : Fin (q+2)) (ne : i≠j) :
    k=i ∨ k=j ∨ ∃ l,k=omitTwoFamilyIndices i j ne l := by
  rcases omitFamilyIndex_covers i k with h|⟨z,h⟩
  · exact Or.inl h
  · let w := Classical.choose ((omitFamilyIndex_covers i j).resolve_left (Ne.symm ne))
    have E : j=omitFamilyIndex i w := Classical.choose_spec ((omitFamilyIndex_covers i j).resolve_left (Ne.symm ne))
    rcases omitFamilyIndex_covers w z with e|⟨l,e⟩
    · exact Or.inr (Or.inl (by rw [h,e,←E]))
    · exact Or.inr (Or.inr ⟨l,by rw [h,e];rfl⟩)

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
