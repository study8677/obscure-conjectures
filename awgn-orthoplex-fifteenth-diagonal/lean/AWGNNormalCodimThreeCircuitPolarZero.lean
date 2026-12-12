import AWGNMinimalNonacutePositiveCircuit
import AWGNPositiveNonacuteTripleBasis

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors finSum)

set_option maxHeartbeats 8500000 in
theorem full_normal_codim_three_circuit_polar_zero {n : Nat}
    (W : Fin n→Fin (n+3)→R) (WI : CoordinateIndependent W)
    (V : Fin 4→Fin (n+3)→R)
    (nW : ∀ i j,dot (W j) (V i)=0)
    (c : Fin 4→R) (cp : ∀ i,0<c i) (cz : coordinates V c=(fun _=>0))
    (base : CoordinateIndependent (fun j=>V (omitFamilyIndex (0:Fin 4) j)))
    (x : Fin (n+3)→R) (xw : ∀ i,dot (W i) x=0)
    (pol : ∀ i,dot (V i) x≤0) : x=(fun _=>0) := by
  let U := fun i=>V (omitFamilyIndex (0:Fin 4) i)
  let H := joinVectors W U
  have HI : CoordinateIndependent H := AwgnFieldProjection.independent_orthogonal_join _ _ WI base (fun j i=>nW _ _)
  have vc := positive_dependency_polar_is_orthogonal V c cp cz x pol
  have xh j : dot x (H j)=0 := by
    rw [dot_comm]
    exact Fin.addCases (motive:=fun j=>dot (H j) x=0)
      (fun k=>by simpa only [H,joinVectors,Fin.addCases_left] using xw k)
      (fun k=>by simpa only [H,U,joinVectors,Fin.addCases_right] using vc (omitFamilyIndex (0:Fin 4) k)) j
  obtain ⟨w,eq⟩ := AwgnFieldProjection.basis_spans H HI x
  have G := congrArg (dot x) eq
  rw [AwgnFieldProjection.dot_coordinates] at G
  have Z : (fun j=>w j*dot x (H j))=(fun _=>0) := by
    funext j
    rw [xh,AwgnFieldToolkit.mul_zero]
  rw [Z,AwgnFieldProjection.finSum_zero] at G
  exact funext (AwgnFieldProjection.dot_self_eq_zero _ G.symm)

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
