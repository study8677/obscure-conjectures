import AWGNConvexHullMinimum
import AWGNSingletonDeletionGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

/-- For vectors all on one side of the hyperplane, projection may
decrease individual products, but never increases any of them. -/
theorem halfspace_projection_dot_le {α : Type} {d : Nat}
    (z : α→Fin (d+1)→R) (L : List α) (p : Fin (d+1)→R)
    (pos : 0<dot p p) (half : ∀ i∈L,0≤dot p (z i)) :
    ∃ y : α→Fin d→R, ∀ i∈L,∀ j∈L,dot (y i) (y j)≤dot (z i) (z j) := by
  obtain ⟨u,u0,ue⟩ := nonnegative_real_is_square (dot p p) (AwgnFieldToolkit.le_of_lt pos)
  have up : 0<u := by
    by_cases h : 0<u
    · exact h
    · have e : u=0 := by grind only
      rw [e] at ue
      grind only
  let a := fun i=>p i/u
  have sc : (fun i=>u*a i)=p := by
    funext i
    have E := AwgnFieldToolkit.div_mul_cancel (a:=p i) (show u≠0 by grind only)
    dsimp [a]
    grind only
  have unit : dot a a=1 := by
    have D := congrArg (fun q=>dot q q) sc
    rw [dot_scale_left_real,dot_scale_right_real] at D
    rw [←ue] at D
    have U := AwgnFieldToolkit.mul_pos up up
    by_cases H : dot a a=1
    · exact H
    · have P : (u*u)*(dot a a-1)=0 := by grind only
      by_cases E : 0<dot a a-1
      · have J := AwgnFieldToolkit.mul_pos U E
        grind only
      · have J := AwgnFieldToolkit.mul_pos U (show 0<1-dot a a by grind only)
        grind only
  obtain ⟨Q,eq⟩ := singleton_rotate_to_zero a unit
  let y := fun i (j : Fin d)=>Q.run (z i) j.succ
  have first i (im : i∈L) : 0≤Q.run (z i) 0 := by
    have T := Q.dot_preserve (z i) a
    rw [eq,basis_dot] at T
    have J := half i im
    rw [←sc,dot_scale_left_real,AwgnFieldProjection.dot_comm a] at J
    rw [←T] at J
    by_cases A : 0≤Q.run (z i) 0
    · exact A
    · have P := AwgnFieldToolkit.mul_pos up (show 0< -(Q.run (z i) 0) by grind only)
      grind only
  refine ⟨y,fun i im j jm=>?_⟩
  have H := Q.dot_preserve (z i) (z j)
  rw [singleton_tail_dot] at H
  have C := AwgnFieldToolkit.mul_nonneg (first i im) (first j jm)
  change Q.run (z i) 0*Q.run (z j) 0+dot (y i) (y j)=_ at H
  grind only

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
