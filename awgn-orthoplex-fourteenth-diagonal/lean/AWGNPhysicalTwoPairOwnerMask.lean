import AWGNOneDivergentPairSingletonPhysical

namespace AwgnCompletion

theorem physical_two_pair_owner_mask {m n ra rb rc : Nat}
    (o : Fin n→CentroidBlock m) (A B : Fin 2→CentroidBlock m) (S : CentroidBlock m)
    (p : Fin (ra+rb)→Fin n) (q : Fin rc→Fin n)
    (ca : ∀ i l,o i=A l→∃ j : Fin ra,p (Fin.castAdd rb j)=i)
    (cs : ∀ i,o i=S→∃ j : Fin rb,p (Fin.natAdd ra j)=i)
    (cb : ∀ i l,o i=B l→∃ j,q j=i) :
    let live := fun i=>(∀ j,o i≠A j) ∧ o i≠S ∧ ∀ l,o i≠B l
    ∃ isB : Fin n→Bool,∃ owner : Fin n→Fin 2,
      (∀ i,isB i=true→o i=B (owner i)) ∧
      (∀ i,isB i=true→∃ j,q j=i) ∧
      ∀ i,isB i=false→live i ∨ ∃ j,p j=i := by
  classical
  intro live
  let h := fun i=>∃ j,o i=B j
  let isB := fun i=>decide (h i)
  let own := fun i=>if T : h i then Classical.choose T else 0
  have T i (eq : isB i=true) : h i := of_decide_eq_true eq
  have lab i (eq : isB i=true) : o i=B (own i) := by
    rw [show own i=Classical.choose (T i eq) by simp only [own,dite_eq_left (T i eq)]]
    exact Classical.choose_spec (T i eq)
  refine ⟨isB,own,lab,fun i h=>cb _ _ (lab _ h),fun i eq=>?_⟩
  by_cases AOwn : ∃ j,o i=A j
  · obtain ⟨l,eq⟩ := AOwn
    obtain ⟨j,jp⟩ := ca i l eq
    exact Or.inr ⟨Fin.castAdd rb j,jp⟩
  by_cases SOwn : o i=S
  · obtain ⟨j,jp⟩ := cs i SOwn
    exact Or.inr ⟨Fin.natAdd ra j,jp⟩
  left
  refine ⟨fun j h=>AOwn ⟨j,h⟩,SOwn,fun j no=>?_⟩
  have E : isB i=true := decide_eq_true (show h i from ⟨j,no⟩)
  rw [eq] at E
  contradiction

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
