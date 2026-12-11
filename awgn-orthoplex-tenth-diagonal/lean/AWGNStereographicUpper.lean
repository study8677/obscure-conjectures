import AWGNRankOneRelativeError

namespace AwgnCompletion
open AwgnFieldProjection (dot dot_comm dot_add_right)
local notation "R" => RatCompletion

noncomputable def stereoUnit {d : Nat} (e u : Fin d→R) : Fin d→R :=
  fun i=>((1-dot u u)*e i+2*u i)/(1+dot u u)

theorem dot_add_left_real {d : Nat} (u v x : Fin d→R) :
    dot (fun j=>u j+v j) x=dot u x+dot v x := by
  rw [dot_comm,dot_add_right,dot_comm x u,dot_comm x v]

theorem stereo_denom_pos {d : Nat} (u : Fin d→R) : 0<1+dot u u := by
  have H := AwgnFieldProjection.dot_self_nonneg u
  grind

theorem stereo_denom_mul {d : Nat} (e u : Fin d→R) (i : Fin d) :
    (1+dot u u)*stereoUnit e u i=(1-dot u u)*e i+2*u i := by
  unfold stereoUnit
  rw [AwgnFieldToolkit.mul_comm]
  apply AwgnFieldToolkit.div_mul_cancel
  have H := stereo_denom_pos u
  grind

theorem stereo_dot_scaled {d : Nat} (e f u v : Fin d→R) :
    ((1+dot u u)*(1+dot v v))*dot (stereoUnit e u) (stereoUnit f v) =
      (1-dot u u)*(1-dot v v)*dot e f
        +2*(1-dot u u)*dot e v+2*(1-dot v v)*dot u f+4*dot u v := by
  let A : R := 1+dot u u
  let B : R := 1+dot v v
  have X : (fun i=>A*stereoUnit e u i)=(fun i=>(1-dot u u)*e i+2*u i) :=
    funext (stereo_denom_mul e u)
  have Y : (fun i=>B*stereoUnit f v i)=(fun i=>(1-dot v v)*f i+2*v i) :=
    funext (stereo_denom_mul f v)
  have J : dot (fun i=>A*stereoUnit e u i) (fun i=>B*stereoUnit f v i) =
      (A*B)*dot (stereoUnit e u) (stereoUnit f v) := by
    rw [dot_scale_left_real,dot_scale_right_real]
    grind
  rw [X,Y] at J
  change (A*B)*dot (stereoUnit e u) (stereoUnit f v)=_
  rw [←J]
  rw [dot_add_left_real,dot_add_right,dot_add_right]
  simp only [dot_scale_left_real,dot_scale_right_real]
  grind

theorem stereo_unit_of_orthogonal {d : Nat} (e u : Fin d→R)
    (he : dot e e=1) (ho : dot e u=0) : dot (stereoUnit e u) (stereoUnit e u)=1 := by
  have H := stereo_dot_scaled e e u u
  have J : dot u e=0 := (dot_comm _ _).trans ho
  rw [he,ho,J] at H
  let A : R := (1+dot u u)*(1+dot u u)
  have hA : 0<A := AwgnFieldToolkit.mul_pos (stereo_denom_pos u) (stereo_denom_pos u)
  have E : A*(dot (stereoUnit e u) (stereoUnit e u)-1)=0 := by
    dsimp only [A]
    grind
  have F := congrArg (fun x : R=>x*A⁻¹) E
  have P := mul_inv_cancel (x:=A) (by grind)
  grind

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
