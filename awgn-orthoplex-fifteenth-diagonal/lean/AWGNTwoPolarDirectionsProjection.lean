import AWGNGeneralHalfspaceProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm)

/-- Two independent nonacute polar directions permit a two-coordinate
drop while preserving a lower projected dot-product certificate. -/
theorem two_polar_directions_projection_dot_le {α : Type} {d : Nat}
    (z : α→Fin ((d+1)+1)→R) (L : List α) (p q : Fin ((d+1)+1)→R)
    (pos : 0<dot p p) (pq : dot p q≤0)
    (det : 0<dot p p*dot q q-dot p q*dot p q)
    (halfP : ∀ i∈L,0≤dot p (z i)) (halfQ : ∀ i∈L,0≤dot q (z i)) :
    ∃ y : α→Fin d→R,∀ i∈L,∀ j∈L,dot (y i) (y j)≤dot (z i) (z j) := by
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
  obtain ⟨F,eq⟩ := singleton_rotate_to_zero a unit
  have first i (im : i∈L) : 0≤F.run (z i) 0 := by
    have T := F.dot_preserve (z i) a
    rw [eq,basis_dot] at T
    have J := halfP i im
    rw [←sc,dot_scale_left_real,AwgnFieldProjection.dot_comm a] at J
    rw [←T] at J
    by_cases A : 0≤F.run (z i) 0
    · exact A
    · have P := AwgnFieldToolkit.mul_pos up (show 0< -(F.run (z i) 0) by grind only)
      grind only
  let Q := F.run q
  let x := fun i (j : Fin (d+1))=>F.run (z i) j.succ
  let b := fun j : Fin (d+1)=>Q j.succ
  have hc : dot p q=u*Q 0 := by
    rw [←sc,dot_scale_left_real]
    have H := F.dot_preserve q a
    rw [eq,basis_dot,dot_comm q] at H
    exact congrArg (fun x : R=>u*x) H.symm
  have q0 : Q 0≤0 := by
    rw [hc] at pq
    by_cases D : Q 0≤0
    · exact D
    · have J := AwgnFieldToolkit.mul_pos up (show 0<Q 0 by grind only)
      grind only
  have gramQ : dot q q=Q 0*Q 0+dot b b := by
    have H := F.dot_preserve q q
    change dot Q Q=_ at H
    rw [singleton_tail_dot] at H
    exact H.symm
  have bp : 0<dot b b := by
    rw [hc,←ue,gramQ] at det
    have B := AwgnFieldProjection.dot_self_nonneg b
    by_cases h : 0<dot b b
    · exact h
    · have C : dot b b=0 := by grind only
      rw [C] at det
      grind only
  have hh i (im : i∈L) : 0≤dot b (x i) := by
    have Eq := F.dot_preserve q (z i)
    rw [singleton_tail_dot] at Eq
    change Q 0*F.run (z i) 0+dot b (x i)=_ at Eq
    have I := halfQ i im
    have J := AwgnFieldToolkit.mul_nonneg (show 0<=( -Q 0) by grind only) (first i im)
    grind only
  obtain ⟨y,hy⟩ := halfspace_projection_dot_le x L b bp hh
  refine ⟨y,fun i im j jm=>AwgnFieldToolkit.le_trans (hy i im j jm) ?_⟩
  have H := F.dot_preserve (z i) (z j)
  rw [singleton_tail_dot] at H
  change F.run (z i) 0*F.run (z j) 0+dot (x i) (x j)=_ at H
  have C := AwgnFieldToolkit.mul_nonneg (first i im) (first j jm)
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
