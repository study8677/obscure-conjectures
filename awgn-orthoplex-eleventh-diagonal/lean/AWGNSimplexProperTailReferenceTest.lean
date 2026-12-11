import AWGNTriangleReferenceGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates dot_coordinates dot_comm finSum CoordinateIndependent
  finSum_succ finSum_zero_size finSum_zero dot_add_right dot_sub)
open AwgnFieldToolkit (mul_pos)

theorem simplex_proper_tail_reference_test {k d : Nat}
    (v : Fin (k+1)→Fin d→R) (l : Fin (k+1)→R) (lp : 0<l 0)
    (lz : coordinates v l=(fun _=>0))
    (aff : ∀ c : Fin (k+1)→R,finSum c=0→coordinates v c=(fun _=>0)→∀ i,c i=0) :
    CoordinateIndependent (fun i : Fin (k+1)=>Fin.cases (1:R) (fun j : Fin k=>dot (v j.succ) (v i))) := by
  intro c cz i
  have c0 : finSum c=0 := by
    have H := cz 0
    simpa only [Fin.cases_zero,Lean.Grind.Semiring.mul_one] using H
  let x := coordinates v c
  have hx (j : Fin k) : dot (v j.succ) x=0 := by
    rw [dot_coordinates]
    exact cz j.succ
  have X0 : dot (v 0) x=0 := by
    have J := congrArg (fun z=>dot x z) lz
    rw [dot_coordinates,AwgnFieldProjection.dot_zero_right,finSum_succ] at J
    have H : (fun j : Fin k=>l j.succ*dot x (v j.succ))=(fun _=>0) := by
      funext j
      rw [dot_comm,hx j,AwgnFieldToolkit.mul_zero]
    rw [H,finSum_zero,AwgnFieldToolkit.add_zero,dot_comm] at J
    by_cases h : dot (v 0) x=0
    · exact h
    · by_cases g : 0<dot (v 0) x
      · have Y := mul_pos lp g
        grind only
      · have Y := mul_pos lp (show 0< -(dot (v 0) x) by grind only)
        grind only
  have all : ∀ i,dot x (v i)=0 := by
    intro i
    rw [dot_comm]
    exact Fin.cases X0 hx i
  have Z : dot x x=0 := by
    conv => lhs; rhs; unfold x
    rw [dot_coordinates]
    simp only [all,AwgnFieldToolkit.mul_zero,finSum_zero]
  exact aff c c0 (funext (AwgnFieldProjection.dot_self_eq_zero x Z)) i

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
