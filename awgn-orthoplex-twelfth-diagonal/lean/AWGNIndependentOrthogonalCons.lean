import AWGNOpposedLineConvexRatio

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

theorem independent_orthogonal_cons {a d : Nat} (x : Fin d→R) (V : Fin a→Fin d→R)
    (xp : 0<dot x x) (vi : CoordinateIndependent V) (xo : ∀ i,dot x (V i)=0) :
    CoordinateIndependent (Fin.cases x V) := by
  intro w hw j
  let tail := fun i : Fin a=>w i.succ
  have a : (fun l=>w 0*x l+coordinates V tail l)=(fun _=>0) := by
    funext l
    have L := hw l
    change finSum (fun i=>w i*Fin.cases x V i l)=0 at L
    rw [AwgnFieldProjection.finSum_succ] at L
    exact L
  have ort : dot x (coordinates V tail)=0 := by
    rw [AwgnFieldProjection.dot_coordinates]
    simp only [xo,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
  have h := congrArg (dot x) a
  rw [AwgnFieldProjection.dot_add_right,dot_scale_right_real,ort,AwgnFieldToolkit.add_zero,
    AwgnFieldProjection.dot_zero_right] at h
  have C := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show dot x x≠0 by grind only)
  have hp := congrArg (fun z:R=>z*((1:R)/dot x x)) h
  have w0 : w 0=0 := by grind only
  have eq : coordinates V tail=(fun _=>0) := by
    funext l
    have L := congrFun a l
    change w 0*x l+coordinates V tail l=0 at L
    rwa [w0,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] at L
  exact Fin.cases w0 (vi tail (congrFun eq)) j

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
