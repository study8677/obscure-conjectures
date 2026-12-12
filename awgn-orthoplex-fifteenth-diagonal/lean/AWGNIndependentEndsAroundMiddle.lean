import AWGNPhysicalPairSingletonOwnerUnion

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot joinVectors CoordinateIndependent)

theorem independent_ends_around_middle {d a : Nat} (x z : Fin d→R) (T : Fin a→Fin d→R)
    (H : CoordinateIndependent (Fin.cases x (fun _ : Fin 1=>z)))
    (Ti : CoordinateIndependent T) (xt : ∀ i,dot x (T i)=0) (zt : ∀ i,dot z (T i)=0) :
    CoordinateIndependent (joinVectors (Fin.cases x T) (fun _ : Fin 1=>z)) := by
  let L : Fin 2→Fin d→R := Fin.cases x (fun _ : Fin 1=>z)
  let V := joinVectors L T
  have Vi : CoordinateIndependent V := AwgnFieldProjection.independent_orthogonal_join _ _ H Ti
    (fun i j=>Fin.cases (motive:=fun i=>dot (L i) (T j)=0) (xt j) (fun _=>zt j) i)
  let p (i : Fin ((a+1)+1)) : Fin (2+a) :=
    ⟨if i.val=0 then 0 else if i.val=a+1 then 1 else i.val+1,by
      have h:=i.isLt
      by_cases z : i.val=0
      · rw [ite_eq_left z];omega
      · rw [ite_eq_right z]
        by_cases top : i.val=a+1
        · rw [ite_eq_left top];omega
        · rw [ite_eq_right top];omega⟩
  have val0 i (h : i.val=0) : (p i).val=0 := by dsimp only [p];rw [ite_eq_left h]
  have val1 i (h : i.val=a+1) : (p i).val=1 := by
    have n : i.val≠0 := by omega
    dsimp only [p]
    rw [ite_eq_right n,ite_eq_left h]
  have val2 i (h : i.val≠0) (t : i.val≠a+1) : (p i).val=i.val+1 := by
    dsimp only [p]
    rw [ite_eq_right h,ite_eq_right t]
  have pi : Function.Injective p := by
    intro i j h
    have q := congrArg (fun u : Fin (2+a)=>u.val) h
    apply Fin.ext
    by_cases iz : i.val=0
    · rw [val0 i iz] at q
      by_cases jz : j.val=0
      · omega
      · by_cases jt : j.val=a+1
        · rw [val1 j jt] at q;omega
        · rw [val2 j jz jt] at q;omega
    · by_cases it : i.val=a+1
      · rw [val1 i it] at q
        by_cases jz : j.val=0
        · rw [val0 j jz] at q;omega
        · by_cases jt : j.val=a+1
          · omega
          · rw [val2 j jz jt] at q;omega
      · rw [val2 i iz it] at q
        by_cases jz : j.val=0
        · rw [val0 j jz] at q;omega
        · by_cases jt : j.val=a+1
          · rw [val1 j jt] at q;omega
          · rw [val2 j jz jt] at q;omega
  have eq : (fun i=>V (p i))=joinVectors (Fin.cases x T) (fun _ : Fin 1=>z) := by
    funext i
    refine Fin.addCases (motive:=fun i=>V (p i)=joinVectors (Fin.cases x T) (fun _ : Fin 1=>z) i) ?_ ?_ i
    · refine Fin.cases (motive:=fun i=>V (p (Fin.castAdd 1 i))=joinVectors (Fin.cases x T) (fun _ : Fin 1=>z) (Fin.castAdd 1 i)) ?_ ?_
      · have e : p (Fin.castAdd 1 (0:Fin (a+1)))=Fin.castAdd a (0:Fin 2) := by apply Fin.ext; simp [p]
        rw [e]
        simp only [V,L,joinVectors,Fin.addCases_left,Fin.cases_zero]
      · intro j
        have e : p (Fin.castAdd 1 j.succ)=Fin.natAdd 2 j := by
          apply Fin.ext
          change (if j.val+1=0 then 0 else if j.val+1=a+1 then 1 else j.val+1+1)=2+j.val
          have h:=j.isLt
          have p : ¬j.val+1=0 := by omega
          have q : ¬j.val+1=a+1 := by omega
          simp only [p,q,ite_false]
          omega
        rw [e]
        simp only [V,joinVectors,Fin.addCases_right,Fin.addCases_left,Fin.cases_succ]
    · intro j
      have ej : j=0 := Fin.ext (by have h:=j.isLt;omega)
      subst j
      have e : p (Fin.natAdd (a+1) (0:Fin 1))=Fin.castAdd a (1:Fin 2) := by
        apply Fin.ext
        change (if a+1+0=0 then 0 else if a+1+0=a+1 then 1 else a+1+0+1)=1
        have m : ¬a+1+0=0 := by omega
        have n : a+1+0=a+1 := by omega
        simp only [m,n,ite_false,ite_true]
      rw [e]
      simp only [V,L,joinVectors,Fin.addCases_left,Fin.addCases_right]
      rfl
  exact eq ▸ independent_injective_owner_subframe _ Vi p (fun _ _ h=>pi h)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
