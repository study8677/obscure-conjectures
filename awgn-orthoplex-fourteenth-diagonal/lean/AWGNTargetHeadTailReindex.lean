import AWGNEighthTwoPlaneSelector

namespace AwgnCompletion

theorem target_edges_cardinality_cast {d n n' k : Nat} (h : n=n')
    (M : Nat→Fin n'→Fin d→RatCompletion) :
    HasTargetDotEdges k (fun t i=>M t (Fin.cast h i)) ↔ HasTargetDotEdges k M := by
  cases h
  rfl

theorem first_group_then_tail {k f : Nat} {R : Type} (x : R)
    (A : Fin k→R) (B : Fin f→R) (h : ((k+f)+1)=(k+1)+f)
    (i : Fin ((k+f)+1)) :
    Fin.addCases (motive:=fun _ : Fin ((k+1)+f)=>R) (Fin.cases (motive:=fun _ : Fin (k+1)=>R) x A) B (Fin.cast h i)=Fin.cases (motive:=fun _ : Fin ((k+f)+1)=>R) x (Fin.addCases (motive:=fun _ : Fin (k+f)=>R) A B) i := by
  refine Fin.cases (motive:=fun i=>Fin.addCases (motive:=fun _ : Fin ((k+1)+f)=>R) (Fin.cases (motive:=fun _ : Fin (k+1)=>R) x A) B (Fin.cast h i)=
    Fin.cases (motive:=fun _ : Fin ((k+f)+1)=>R) x (Fin.addCases (motive:=fun _ : Fin (k+f)=>R) A B) i) ?_ ?_ i
  · have z : Fin.cast h (0 : Fin ((k+f)+1))=Fin.castAdd f (0 : Fin (k+1)) := Fin.ext rfl
    rw [z,Fin.addCases_left,Fin.cases_zero,Fin.cases_zero]
  · intro i
    refine Fin.addCases (motive:=fun i=>Fin.addCases (motive:=fun _ : Fin ((k+1)+f)=>R) (Fin.cases (motive:=fun _ : Fin (k+1)=>R) x A) B (Fin.cast h i.succ)=
      Fin.cases (motive:=fun _ : Fin ((k+f)+1)=>R) x (Fin.addCases (motive:=fun _ : Fin (k+f)=>R) A B) i.succ) ?_ ?_ i
    · intro j
      have z : Fin.cast h (Fin.castAdd f j).succ=Fin.castAdd f j.succ := Fin.ext rfl
      rw [z,Fin.addCases_left,Fin.cases_succ,Fin.cases_succ,Fin.addCases_left]
    · intro j
      have z : Fin.cast h (Fin.natAdd k j).succ=Fin.natAdd (k+1) j := by
        apply Fin.ext
        change k+j.val+1=k+1+j.val
        omega
      rw [z,Fin.addCases_right,Fin.cases_succ,Fin.addCases_right]

theorem target_edges_first_group_then_tail {d k f goal : Nat}
    (X : Nat→Fin d→RatCompletion) (A : Nat→Fin k→Fin d→RatCompletion)
    (F : Nat→Fin f→Fin d→RatCompletion)
    (ed : HasTargetDotEdges goal (fun t=>Fin.addCases (Fin.cases (X t) (A t)) (F t))) :
    HasTargetDotEdges goal (fun t=>Fin.cases (X t) (Fin.addCases (A t) (F t))) := by
  have e : (k+f)+1=(k+1)+f := by omega
  have H := (target_edges_cardinality_cast e _).mpr ed
  simpa only [first_group_then_tail] using H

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
