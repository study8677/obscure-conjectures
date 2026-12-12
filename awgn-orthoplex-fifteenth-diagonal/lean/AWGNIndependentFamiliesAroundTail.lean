import AWGNIndependentEndsAroundMiddle

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot CoordinateIndependent joinVectors)

theorem independent_families_around_tail {d a b : Nat} (x : Fin d→R) (D : Fin b→Fin d→R)
    (T : Fin a→Fin d→R) (A : CoordinateIndependent (Fin.cases x D))
    (Ti : CoordinateIndependent T) (xt : ∀ i,dot x (T i)=0) (dt : ∀ j i,dot (D j) (T i)=0) :
    CoordinateIndependent (joinVectors (Fin.cases x T) D) := by
  let V := joinVectors (Fin.cases x D) T
  have vi : CoordinateIndependent V := AwgnFieldProjection.independent_orthogonal_join _ _ A Ti
    (fun i j=>Fin.cases (motive:=fun i=>dot (Fin.cases x D i) (T j)=0) (xt j) (fun i=>dt i j) i)
  let f : Fin ((a+1)+b)→Fin ((b+1)+a) :=
    Fin.addCases (Fin.cases (Fin.castAdd a 0) (Fin.natAdd (b+1))) (fun i=>Fin.castAdd a i.succ)
  have fi : Function.Injective f := by
    intro i j eq
    have eqv := congrArg (fun u : Fin ((b+1)+a)=>u.val) eq
    revert eqv
    refine Fin.addCases (motive:=fun i=>(f i).val=(f j).val→i=j) ?_ ?_ i
    · intro i
      refine Fin.cases (motive:=fun i=>(f (Fin.castAdd b i)).val=(f j).val→Fin.castAdd b i=j) ?_ ?_ i
      · refine Fin.addCases (motive:=fun j=>(f (Fin.castAdd b 0)).val=(f j).val→Fin.castAdd b 0=j) ?_ ?_ j
        · intro j
          refine Fin.cases (motive:=fun j=>(f (Fin.castAdd b 0)).val=(f (Fin.castAdd b j)).val→Fin.castAdd b 0=Fin.castAdd b j) (fun _=>rfl) ?_ j
          intro j e
          have ee : 0=b+1+j.val := by simpa only [f,Fin.addCases_left,Fin.cases_zero,Fin.cases_succ,Fin.val_natAdd,Fin.val_castAdd,Fin.val_succ,Fin.val_zero] using e
          omega
        · intro j e
          have ee : 0=j.val+1 := by simpa only [f,Fin.addCases_left,Fin.addCases_right,Fin.cases_zero,Fin.val_natAdd,Fin.val_castAdd,Fin.val_succ,Fin.val_zero] using e
          omega
      · intro i
        refine Fin.addCases (motive:=fun j=>(f (Fin.castAdd b i.succ)).val=(f j).val→Fin.castAdd b i.succ=j) ?_ ?_ j
        · intro j
          refine Fin.cases (motive:=fun j=>(f (Fin.castAdd b i.succ)).val=(f (Fin.castAdd b j)).val→Fin.castAdd b i.succ=Fin.castAdd b j) ?_ ?_ j
          · intro e
            have ee : b+1+i.val=0 := by simpa only [f,Fin.addCases_left,Fin.cases_zero,Fin.cases_succ,Fin.val_natAdd,Fin.val_castAdd,Fin.val_succ,Fin.val_zero] using e
            omega
          · intro j e
            have ee : b+1+i.val=b+1+j.val := by simpa only [f,Fin.addCases_left,Fin.cases_succ,Fin.val_natAdd,Fin.val_castAdd,Fin.val_succ,Fin.val_zero] using e
            exact Fin.ext (by change i.val+1=j.val+1;omega)
        · intro j e
          have ee : b+1+i.val=j.val+1 := by simpa only [f,Fin.addCases_left,Fin.addCases_right,Fin.cases_succ,Fin.val_natAdd,Fin.val_castAdd,Fin.val_succ,Fin.val_zero] using e
          omega
    · intro i
      refine Fin.addCases (motive:=fun j=>(f (Fin.natAdd (a+1) i)).val=(f j).val→Fin.natAdd (a+1) i=j) ?_ ?_ j
      · intro j
        refine Fin.cases (motive:=fun j=>(f (Fin.natAdd (a+1) i)).val=(f (Fin.castAdd b j)).val→Fin.natAdd (a+1) i=Fin.castAdd b j) ?_ ?_ j
        · intro e
          have ee : i.val+1=0 := by simpa only [f,Fin.addCases_right,Fin.addCases_left,Fin.cases_zero,Fin.val_natAdd,Fin.val_castAdd,Fin.val_succ,Fin.val_zero] using e
          omega
        · intro j e
          have ee : i.val+1=b+1+j.val := by simpa only [f,Fin.addCases_right,Fin.addCases_left,Fin.cases_succ,Fin.val_natAdd,Fin.val_castAdd,Fin.val_succ,Fin.val_zero] using e
          omega
      · intro j e
        have ee : i.val+1=j.val+1 := by simpa only [f,Fin.addCases_right,Fin.val_natAdd,Fin.val_castAdd,Fin.val_succ,Fin.val_zero] using e
        exact Fin.ext (by change a+1+i.val=a+1+j.val;omega)
  have eq : (fun i=>V (f i))=joinVectors (Fin.cases x T) D := by
    funext i
    refine Fin.addCases (motive:=fun i=>V (f i)=joinVectors (Fin.cases x T) D i) ?_ ?_ i
    · intro i
      refine Fin.cases (motive:=fun i=>V (f (Fin.castAdd b i))=joinVectors (Fin.cases x T) D (Fin.castAdd b i)) ?_ ?_ i
      · simp only [V,f,joinVectors,Fin.addCases_left,Fin.cases_zero]
      · intro i
        simp only [V,f,joinVectors,Fin.addCases_left,Fin.addCases_right,Fin.cases_succ]
    · intro i
      simp only [V,f,joinVectors,Fin.addCases_right,Fin.addCases_left,Fin.cases_succ]
  rw [←eq]
  exact independent_injective_owner_subframe V vi f (fun _ _ e=>fi e)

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
