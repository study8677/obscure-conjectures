import AWGNPhysicalDualExactBalance
import AWGNTriangleReferenceGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent basisVec)
open AwgnFieldToolkit (mul_pos)

theorem append_singleton_orthogonal_basis_general {h d : Nat}
    (a : Fin h→Fin d→R) (b : Fin d→R)
    (ai : CoordinateIndependent a) (bp : 0<dot b b) (ba : ∀ i,dot b (a i)=0) :
    CoordinateIndependent (Fin.cases b a) := by
  intro c cz k
  let g := fun i : Fin h=>c i.succ
  have E (j : Fin d) : c 0*b j+coordinates a g j=0 := by
    have H := cz j
    rw [AwgnFieldProjection.finSum_succ] at H
    exact H
  have V : (fun j=>c 0*b j+coordinates a g j)=(fun _=>0) := funext E
  have H : dot b (coordinates a g)=0 := by
    rw [AwgnFieldProjection.dot_coordinates]
    simp only [ba,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
  have B := congrArg (fun v=>dot v b) V
  rw [dot_add_left_real,dot_scale_left_real,dot_comm (coordinates a g),H,dot_comm (fun _=>0),
    AwgnFieldProjection.dot_zero_right] at B
  have c0 : c 0=0 := by
    by_cases P : c 0=0
    · exact P
    · by_cases Q : 0<c 0
      · have J:=mul_pos Q bp;grind only
      · have J:=mul_pos (show 0< -(c 0) by grind only) bp;grind only
  have cS (i : Fin h) : c i.succ=0 := ai g (fun j=>by have H:=E j;rwa [c0,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] at H) i
  exact Fin.cases c0 cS k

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
