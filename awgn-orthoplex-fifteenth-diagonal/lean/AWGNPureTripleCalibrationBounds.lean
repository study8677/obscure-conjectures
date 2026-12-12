import AWGNPureTripleCalibrationRows

namespace AwgnCompletion
local notation "R" => RatCompletion

set_option maxHeartbeats 8500000 in
theorem pure_triple_rows_entry_choices {a b c : Nat}
    (u w : Nat→R) (β : Nat→Fin (b+1)→R) (γ : Nat→Fin (c+1)→R)
    (IA : Nat→Fin (a+1)→R) (IB : Nat→Fin (b+1)→R) (IC : Nat→Fin (c+1)→R)
    (t : Nat) (p : Fin ((((a+b)+c)+1)+1)) :
    let Cal := pureTripleCalRows u w β γ IA IB IC t p
    (∀ i : Fin (a+1),Cal (Fin.castAdd (c+1) (Fin.castAdd (b+1) i))=0 ∨
      Cal (Fin.castAdd (c+1) (Fin.castAdd (b+1) i))=IA t i) ∧
    (∀ i : Fin (b+1),Cal (Fin.castAdd (c+1) (Fin.natAdd (a+1) i))=0 ∨
      Cal (Fin.castAdd (c+1) (Fin.natAdd (a+1) i))=u t*β t i ∨
      Cal (Fin.castAdd (c+1) (Fin.natAdd (a+1) i))=IB t i) ∧
    (∀ i : Fin (c+1),Cal (Fin.natAdd ((a+1)+(b+1)) i)=0 ∨
      Cal (Fin.natAdd ((a+1)+(b+1)) i)=w t*γ t i ∨
      Cal (Fin.natAdd ((a+1)+(b+1)) i)=IC t i) := by
  classical
  let Claim (p : Fin ((((a+b)+c)+1)+1)) :=
    let Cal := pureTripleCalRows u w β γ IA IB IC t p
    (∀ i : Fin (a+1),Cal (Fin.castAdd (c+1) (Fin.castAdd (b+1) i))=0 ∨
      Cal (Fin.castAdd (c+1) (Fin.castAdd (b+1) i))=IA t i) ∧
    (∀ i : Fin (b+1),Cal (Fin.castAdd (c+1) (Fin.natAdd (a+1) i))=0 ∨
      Cal (Fin.castAdd (c+1) (Fin.natAdd (a+1) i))=u t*β t i ∨
      Cal (Fin.castAdd (c+1) (Fin.natAdd (a+1) i))=IB t i) ∧
    (∀ i : Fin (c+1),Cal (Fin.natAdd ((a+1)+(b+1)) i)=0 ∨
      Cal (Fin.natAdd ((a+1)+(b+1)) i)=w t*γ t i ∨
      Cal (Fin.natAdd ((a+1)+(b+1)) i)=IC t i)
  change Claim p
  refine Fin.cases (motive:=Claim) ?_ ?_ p
  · exact ⟨fun i=>Or.inl (by simp only [pureTripleCalRows,Fin.cases_zero,entryJoin3_left]),
      fun i=>Or.inr (Or.inl (by simp only [pureTripleCalRows,Fin.cases_zero,entryJoin3_middle])),
      fun i=>Or.inl (by simp only [pureTripleCalRows,Fin.cases_zero,entryJoin3_right])⟩
  · intro p
    refine Fin.cases (motive:=fun p=>Claim p.succ) ?_ ?_ p
    · exact ⟨fun i=>Or.inl (by simp only [pureTripleCalRows,Fin.cases_succ,Fin.cases_zero,entryJoin3_left]),
        fun i=>Or.inl (by simp only [pureTripleCalRows,Fin.cases_succ,Fin.cases_zero,entryJoin3_middle]),
        fun i=>Or.inr (Or.inl (by simp only [pureTripleCalRows,Fin.cases_succ,Fin.cases_zero,entryJoin3_right]))⟩
    · intro p
      refine Fin.addCases (motive:=fun p=>Claim p.succ.succ) ?_ ?_ p
      · intro p
        refine Fin.addCases (motive:=fun p=>Claim (Fin.castAdd c p).succ.succ) ?_ ?_ p
        · intro p
          refine ⟨?_,fun i=>Or.inl (by simp only [pureTripleCalRows,Fin.cases_succ,entryJoin3_left,entryJoin3_middle]),
            fun i=>Or.inl (by simp only [pureTripleCalRows,Fin.cases_succ,entryJoin3_left,entryJoin3_right])⟩
          intro i
          simp only [pureTripleCalRows,Fin.cases_succ,entryJoin3_left]
          by_cases e : i=p.succ
          · subst i;exact Or.inr (by simp only [ite_true])
          · exact Or.inl (by simp only [e,ite_false])
        · intro p
          refine ⟨fun i=>Or.inl (by simp only [pureTripleCalRows,Fin.cases_succ,entryJoin3_middle,entryJoin3_left]),
            ?_,fun i=>Or.inl (by simp only [pureTripleCalRows,Fin.cases_succ,entryJoin3_middle,entryJoin3_right])⟩
          intro i
          simp only [pureTripleCalRows,Fin.cases_succ,entryJoin3_middle]
          by_cases e : i=p.succ
          · subst i;exact Or.inr (Or.inr (by simp only [ite_true]))
          · exact Or.inl (by simp only [e,ite_false])
      · intro p
        refine ⟨fun i=>Or.inl (by simp only [pureTripleCalRows,Fin.cases_succ,entryJoin3_right,entryJoin3_left]),
          fun i=>Or.inl (by simp only [pureTripleCalRows,Fin.cases_succ,entryJoin3_right,entryJoin3_middle]),?_⟩
        intro i
        simp only [pureTripleCalRows,Fin.cases_succ,entryJoin3_right]
        by_cases e : i=p.succ
        · subst i;exact Or.inr (Or.inr (by simp only [ite_true]))
        · exact Or.inl (by simp only [e,ite_false])

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
