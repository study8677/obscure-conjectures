import AWGNTwoPolarDirectionsProjection
import AWGNOppositeRotationInterface

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent finSum)

set_option maxHeartbeats 1400000 in
/-- Orthogonally drop any family of independent nonacute polar
directions, preserving lower bounds on every finite-site product. -/
theorem independent_polar_projection_dot_le {α : Type} {d h : Nat}
    (z : α→Fin (d+h)→R) (L : List α) (v : Fin h→Fin (d+h)→R)
    (hi : CoordinateIndependent v)
    (cross : ∀ i j,i≠j→dot (v i) (v j)≤0)
    (pol : ∀ i j,j∈L→0≤dot (v i) (z j)) :
    ∃ y : α→Fin d→R,∀ i∈L,∀ j∈L,dot (y i) (y j)≤dot (z i) (z j) := by
  induction h with
  | zero => exact ⟨z,fun i _ j _=>AwgnFieldToolkit.le_refl⟩
  | succ h ih =>
    let p := v 0
    have pn : p≠fun _=>0 := by
      intro e
      let c : Fin (h+1)→R := fun i=>if i=0 then 1 else 0
      have hc j : finSum (fun i=>c i*v i j)=0 := by
        have E : (fun i=>c i*v i j)=(fun i=>if i=0 then v 0 j else 0) := by
          funext i
          by_cases H : i=0
          · subst i; simp [c,Lean.Grind.Semiring.one_mul]
          · simp [c,H,AwgnFieldToolkit.zero_mul]
        rw [E,AwgnFieldProjection.finSum_single]
        exact congrFun e j
      have eq := hi c hc 0
      change (1:R)=0 at eq
      grind only
    have pos : 0<dot p p := by
      have Q := AwgnFieldProjection.dot_self_nonneg p
      by_cases H : dot p p=0
      · exact False.elim (pn (funext (AwgnFieldProjection.dot_self_eq_zero p H)))
      · grind only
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
      have J := pol 0 i im
      change 0≤dot p (z i) at J
      rw [←sc,dot_scale_left_real,AwgnFieldProjection.dot_comm a] at J
      rw [←T] at J
      by_cases A : 0≤F.run (z i) 0
      · exact A
      · have P := AwgnFieldToolkit.mul_pos up (show 0< -(F.run (z i) 0) by grind only)
        grind only
    let x := fun i (j : Fin (d+h))=>F.run (z i) j.succ
    let W := fun i=>F.run (v i)
    let Wt := fun (i : Fin h) (j : Fin (d+h))=>W i.succ j.succ
    have w0 : W 0=(fun j=>u*AwgnFieldProjection.basisVec (F:=R) 0 j) := by
      dsimp [W]
      change F.run p=_
      calc
        F.run p=F.run (fun j=>u*a j) := congrArg F.run sc.symm
        _=(fun j=>u*F.run a j) := fixed_orthogonal_map_scale F a u
        _=_ := by rw [eq];rfl
    have wb : W 0 0≠0 := by rw [w0]; simp [AwgnFieldProjection.basisVec];grind only
    have wk (j : Fin (d+h)) : W 0 j.succ=0 := by
      rw [w0]
      simp [AwgnFieldProjection.basisVec,Fin.succ_ne_zero,AwgnFieldToolkit.mul_zero]
    have hW := fixed_map_preserves_frame_independence F v hi
    have red : AwgnFieldProjection.Reduced W=Wt := by
      funext i j
      unfold AwgnFieldProjection.Reduced
      rw [wk]
      simp only [Wt,AwgnFieldToolkit.mul_zero]
      grind only
    have wind : CoordinateIndependent Wt := by
      have H := AwgnFieldProjection.coordinateInd_reduced W hW wb
      rwa [red] at H
    have wnon (i : Fin h) : W i.succ 0≤0 := by
      have J := F.dot_preserve (v i.succ) (v 0)
      change dot (W i.succ) (W 0)=_ at J
      rw [w0,dot_scale_right_real,basis_dot] at J
      have M := cross i.succ 0 (Fin.succ_ne_zero i)
      by_cases H : W i.succ 0≤0
      · exact H
      · have B := AwgnFieldToolkit.mul_pos up (show 0<W i.succ 0 by grind only)
        grind only
    have wc (i j : Fin h) (ij : i≠j) : dot (Wt i) (Wt j)≤0 := by
      have H := F.dot_preserve (v i.succ) (v j.succ)
      change dot (W i.succ) (W j.succ)=_ at H
      rw [singleton_tail_dot] at H
      change W i.succ 0*W j.succ 0+dot (Wt i) (Wt j)=_ at H
      have A := cross i.succ j.succ (fun C=>ij (Fin.succ_inj.mp C))
      have B := AwgnFieldToolkit.mul_nonneg (show 0<= -W i.succ 0 by have U:=wnon i;grind only)
        (show 0<= -W j.succ 0 by have U:=wnon j;grind only)
      grind only
    have wp (i : Fin h) j (jm : j∈L) : 0≤dot (Wt i) (x j) := by
      have H := F.dot_preserve (v i.succ) (z j)
      change dot (W i.succ) (F.run (z j))=_ at H
      rw [singleton_tail_dot] at H
      change W i.succ 0*F.run (z j) 0+dot (Wt i) (x j)=_ at H
      have A := pol i.succ j jm
      have B := AwgnFieldToolkit.mul_nonneg (show 0<= -W i.succ 0 by have U:=wnon i;grind only) (first j jm)
      grind only
    obtain ⟨y,hy⟩ := ih x Wt wind wc wp
    refine ⟨y,fun i im j jm=>AwgnFieldToolkit.le_trans (hy i im j jm) ?_⟩
    have H := F.dot_preserve (z i) (z j)
    rw [singleton_tail_dot] at H
    change F.run (z i) 0*F.run (z j) 0+dot (x i) (x j)=_ at H
    have B := AwgnFieldToolkit.mul_nonneg (first i im) (first j jm)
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
