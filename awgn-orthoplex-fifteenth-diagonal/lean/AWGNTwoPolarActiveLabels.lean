import AWGNNormalMergeFiniteTwoPolarCompletion

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

def other_polar_label (i : Fin 2) : Fin 2 := 1-i

theorem other_polar_label_ne (i : Fin 2) : other_polar_label i≠i :=
  (show ∀ i : Fin 2,other_polar_label i≠i by decide) i

theorem two_polar_label_covers (i j : Fin 2) : j=i ∨ j=other_polar_label i :=
  (show ∀ i j : Fin 2,j=i ∨ j=other_polar_label i by decide) i j

theorem two_polar_disjoint_nonempty_supports_exact
    (a b : Fin 2→R) (a0 : ∀ j,0≤a j)
    (aa : ∃ i,0<a i) (bb : ∃ j,0<b j) (dis : ∀ i,0<a i→b i=0) :
    ∃ i,0<a i ∧ a (other_polar_label i)=0 ∧ b i=0 ∧ 0<b (other_polar_label i) := by
  obtain ⟨i,ip⟩ := aa
  obtain ⟨j,jp⟩ := bb
  have bi := dis i ip
  have ji : j=other_polar_label i := by
    rcases two_polar_label_covers i j with h|h
    · rw [h,bi] at jp
      grind only
    · exact h
  rw [ji] at jp
  refine ⟨i,ip,?_,bi,jp⟩
  have ap := a0 (other_polar_label i)
  by_cases h : 0<a (other_polar_label i)
  · have n := dis _ h
    grind only
  · grind only

theorem two_polar_positive_single_or_double_support
    (a : Fin 2→R) (a0 : ∀ i,0≤a i) (p : ∃ i,0<a i) :
    (∀ i,0<a i) ∨ ∃ i,0<a i ∧ a (other_polar_label i)=0 := by
  obtain ⟨i,ip⟩ := p
  by_cases q : 0<a (other_polar_label i)
  · exact Or.inl (fun j=>by
      rcases two_polar_label_covers i j with h|h
      · rwa [h]
      · rwa [h])
  · exact Or.inr ⟨i,ip,by have H:=a0 (other_polar_label i);grind only⟩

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
