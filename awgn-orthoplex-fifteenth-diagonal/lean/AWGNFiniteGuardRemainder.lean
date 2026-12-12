import AWGNSaturatedGuardCircuitCapacity
namespace AwgnCompletion

set_option maxHeartbeats 13000000 in
theorem finite_guard_remainder {a b : Nat} (D : Fin a→Fin b) (Di : Function.Injective D) :
    ∃ (c : Nat) (G : Fin c→Fin b),a+c=b ∧ Function.Injective G ∧
      (∀ d j,D d≠G j) ∧ (∀ j, (∀ d,D d≠j)→∃ k,G k=j) := by
  classical
  let p (j : Fin b) : Bool := decide (∃ d,D d=j)
  let A := (List.finRange b).filter p
  let B := (List.finRange b).filter (fun j=> !(p j))
  have size : b=A.length+B.length := by
    have h := List.length_eq_countP_add_countP p (l:=List.finRange b)
    have k : (fun d=>decide (p d=false))=(fun d=>!(p d)) := by
      funext d
      cases p d <;> rfl
    simpa only [A,B,List.length_finRange,List.countP_eq_length_filter,Bool.not_eq_true,k] using h
  have An : A.Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
  have Bn : B.Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
  have inside (i : Fin a) : ∃ j : Fin A.length,A.get j=D i := List.mem_iff_get.mp
    (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ⟨i,rfl⟩⟩)
  let inA i := Classical.choose (inside i)
  have inEq i : A.get (inA i)=D i := Classical.choose_spec (inside i)
  have inJ : Function.Injective inA := fun i j h=>Di ((inEq i).symm.trans ((congrArg A.get h).trans (inEq j)))
  have surj j : ∃ i,inA i=j := by
    have yes : p (A.get j)=true := (List.mem_filter.mp (List.get_mem A j)).2
    obtain ⟨i,e⟩ := (of_decide_eq_true yes : ∃ i,D i=A.get j)
    exact ⟨i,Fin.ext (An.eq_of_getElem_eq (inA i).isLt j.isLt ((inEq i).trans e))⟩
  have ae : A.length=a := Nat.le_antisymm (fin_surjective_length_le inA surj) (fin_injective_length_le inA inJ)
  let G := B.get
  refine ⟨B.length,G,by omega,fun i j e=>Fin.ext (Bn.eq_of_getElem_eq i.isLt j.isLt e),?_,?_⟩
  · intro d j e
    have no := (List.mem_filter.mp (List.get_mem B j)).2
    have yes : p (G j)=true := decide_eq_true ⟨d,e⟩
    change (!(p (G j)))=true at no
    simp only [yes,Bool.not_true,Bool.false_eq_true] at no
  · intro j out
    have no : p j=false := decide_eq_false (fun ⟨d,e⟩=>out d e)
    apply List.mem_iff_get.mp
    exact List.mem_filter.mpr ⟨List.mem_finRange _,by simp only [no,Bool.not_false]⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
