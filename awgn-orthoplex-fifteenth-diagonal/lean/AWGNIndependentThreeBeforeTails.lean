import AWGNPositiveNonacuteTripleBasis

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot joinVectors CoordinateIndependent)

theorem independent_three_then_tail {e d : Nat} (x y z : Fin d→R) (T : Fin e→Fin d→R)
    (XY : CoordinateIndependent (Fin.cases x (Fin.cases y (fun _ : Fin 1=>z))))
    (TI : CoordinateIndependent T) (xt : ∀ i,dot x (T i)=0) (yt : ∀ i,dot y (T i)=0) (zt : ∀ i,dot z (T i)=0) :
    CoordinateIndependent (Fin.cases x (Fin.cases y (Fin.cases z T))) := by
  let A : Fin 3→Fin d→R := Fin.cases x (Fin.cases y (fun _ : Fin 1=>z))
  let E := joinVectors A T
  have ei : CoordinateIndependent E := AwgnFieldProjection.independent_orthogonal_join _ _ XY TI (fun i j=>
    Fin.cases (motive:=fun i=>dot (A i) (T j)=0) (xt j) (Fin.cases (motive:=fun i=>dot (A i.succ) (T j)=0) (yt j) (fun _=>zt j)) i)
  have h : e+1+1+1=3+e := by omega
  have H := independent_rows_cast h E ei
  have eq : (fun i=>E (Fin.cast h i))=Fin.cases x (Fin.cases y (Fin.cases z T)) := by
    funext i
    refine Fin.cases (motive:=fun i=>E (Fin.cast h i)=Fin.cases x (Fin.cases y (Fin.cases z T)) i) ?_ ?_ i
    · rw [show Fin.cast h (0:Fin (e+1+1+1))=Fin.castAdd e (0:Fin 3) from Fin.ext rfl]
      exact Fin.addCases_left _
    · intro i
      refine Fin.cases (motive:=fun i=>E (Fin.cast h i.succ)=Fin.cases x (Fin.cases y (Fin.cases z T)) i.succ) ?_ ?_ i
      · rw [show Fin.cast h (0:Fin (e+1+1)).succ=Fin.castAdd e (1:Fin 3) from Fin.ext rfl]
        exact Fin.addCases_left _
      · intro j
        refine Fin.cases (motive:=fun j=>E (Fin.cast h j.succ.succ)=Fin.cases x (Fin.cases y (Fin.cases z T)) j.succ.succ) ?_ ?_ j
        · rw [show Fin.cast h (0:Fin (e+1)).succ.succ=Fin.castAdd e (2:Fin 3) from Fin.ext rfl]
          exact Fin.addCases_left _
        · intro j
          rw [show Fin.cast h j.succ.succ.succ=Fin.natAdd 3 j from Fin.ext (by
            change j.val+1+1+1=3+j.val;omega)]
          exact Fin.addCases_right _
  rwa [←eq]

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
