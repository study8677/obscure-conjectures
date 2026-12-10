import AWGNPhysicalTwoPairSingletonRoute
import AWGNNonnegativeCrossGroupEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)

def twoPairGroupIndex {f : Nat} : Fin (2+f)→Option (Option (Fin f)) :=
  Fin.addCases (Fin.cases none (fun _ : Fin 1=>some none)) (fun j=>some (some j))

theorem two_pair_group_index_injective {f : Nat} :
    ∀ (i j : Fin (2+f)),twoPairGroupIndex i=twoPairGroupIndex j→i=j := by
  intro i j
  refine Fin.addCases (fun i=>?_) (fun i=>?_) i
  · refine Fin.addCases (fun j=>?_) (fun j=>?_) j
    · refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
      · intro _;rfl
      · intro h;simp [twoPairGroupIndex] at h
      · intro h;simp [twoPairGroupIndex] at h
      · intro _
        have eq : i=j := Subsingleton.elim _ _
        rw [eq]
    · refine Fin.cases ?_ (fun i=>?_) i
      · intro h;simp [twoPairGroupIndex] at h
      · intro h;simp [twoPairGroupIndex] at h
  · refine Fin.addCases (fun j=>?_) (fun j=>?_) j
    · refine Fin.cases ?_ (fun j=>?_) j
      · intro h;simp [twoPairGroupIndex] at h
      · intro h;simp [twoPairGroupIndex] at h
    · intro h
      have E : i=j := by simpa [twoPairGroupIndex] using h
      rw [E]


theorem nonnegative_score_limit_selection {g : Type} (S : Nat→g→g→R)
    (h : ∀ i j,i≠j→∃ x,0≤x ∧ RealConverges (fun t=>S t i j) x) :
    ∃ x : g→g→R,(∀ i j,i≠j→0≤x i j) ∧
      ∀ i j,i≠j→RealConverges (fun t=>S t i j) (x i j) := by
  classical
  let x i j := if E : i≠j then Classical.choose (h i j E) else 0
  exact ⟨x,fun i j E=>by simpa only [x,dite_eq_left E] using (Classical.choose_spec (h i j E)).1,
     fun i j E=>by simpa only [x,dite_eq_left E] using (Classical.choose_spec (h i j E)).2⟩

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
