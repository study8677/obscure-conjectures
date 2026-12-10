import AWGNGeneralHalfspaceProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

/-- Exact dot-preserving compression on the hyperplane normal to a nonzero
vector. The compression is defined on the whole ambient space. -/
theorem exact_hyperplane_compression {d : Nat} (p : Fin (d+1)→R) (pp : 0<dot p p) :
    ∃ Q : (Fin (d+1)→R)→Fin d→R,
      ∀ x y, dot p x=0 → dot p y=0 → dot (Q x) (Q y)=dot x y := by
  obtain ⟨u,u0,ue⟩ := nonnegative_real_is_square (dot p p) (AwgnFieldToolkit.le_of_lt pp)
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
  have first x (hx : dot p x=0) : Q.run x 0=0 := by
    have T := Q.dot_preserve x a
    rw [eq,basis_dot] at T
    rw [←sc,dot_scale_left_real,AwgnFieldProjection.dot_comm a,←T] at hx
    by_cases h : Q.run x 0=0
    · exact h
    · by_cases z : 0<Q.run x 0
      · have P := AwgnFieldToolkit.mul_pos up z
        grind only
      · have P := AwgnFieldToolkit.mul_pos up (show 0< -(Q.run x 0) by grind only)
        grind only
  refine ⟨fun x j=>Q.run x j.succ,fun x y hx hy=>?_⟩
  have H := Q.dot_preserve x y
  rw [singleton_tail_dot,first x hx,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] at H
  exact H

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
