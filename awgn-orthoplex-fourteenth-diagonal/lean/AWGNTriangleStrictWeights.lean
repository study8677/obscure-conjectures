import AWGNWeightedSingularEdge

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_add_right coordinates finSum finSum_succ
  finSum_zero_size swapPivot swap_self sum_swap)

theorem triangular_dependency_head_half_strict {d : Nat} (V : Fin 3→Fin d→R)
    (q : Fin 3→R) (pos : ∀ i,0<q i) (half : 2*q 0≤1)
    (mass : finSum q=1) (dep : ∀ j,coordinates V q j=0)
    (unit : ∀ i,dot (V i) (V i)=1)
    (off : dot (V 1) (V 2)≤0) : 2*q 0<1 := by
  by_cases H : 2*q 0<1
  · exact H
  · have E : 2*q 0=1 := by grind
    have e1 : (0:Fin 2).succ=(1:Fin 3) := rfl
    have e2 : (0:Fin 1).succ.succ=(2:Fin 3) := rfl
    have M : q 0+(q 1+(q 2+0))=1 := by
      simpa only [finSum_succ,finSum_zero_size,e1,e2] using mass
    let X := fun j=>q 1*V 1 j
    let Y := fun j=>q 2*V 2 j
    let Z := fun j=> (-q 0)*V 0 j
    have Vsum : (fun j=>X j+Y j)=Z := by
      funext j
      have M := dep j
      unfold coordinates at M
      simp only [finSum_succ,finSum_zero_size,e1,e2] at M
      dsimp [X,Y,Z]
      grind
    have A : dot X X=q 1*q 1 := by
      dsimp [X]
      rw [dot_scale_left_real,dot_scale_right_real,unit]
      grind
    have B : dot Y Y=q 2*q 2 := by
      dsimp [Y]
      rw [dot_scale_left_real,dot_scale_right_real,unit]
      grind
    have C : dot X Y=(q 1*q 2)*dot (V 1) (V 2) := by
      dsimp [X,Y]
      rw [dot_scale_left_real,dot_scale_right_real]
      grind
    have D : dot Z Z=q 0*q 0 := by
      dsimp [Z]
      rw [dot_scale_left_real,dot_scale_right_real,unit]
      grind
    have Q : dot Z Z=dot X X+dot Y Y+2*dot X Y := by
      rw [←Vsum,dot_add_right]
      rw [dot_comm (fun j=>X j+Y j) X,dot_add_right,
        dot_comm (fun j=>X j+Y j) Y,dot_add_right,dot_comm Y X]
      grind
    have P := AwgnFieldToolkit.mul_pos (pos 1) (pos 2)
    have S := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt P)
      (show 0≤ -dot (V 1) (V 2) by grind)
    have eq : q 0=q 1+q 2 := by grind
    have eqsq := congrArg (fun x:R=>x*x) eq
    grind

/-- All three weights in a strictly positive dependence of a nonacute
unit triple lie strictly below one half; the positive margin survives
small perturbations of the weights. -/
theorem triangular_dependency_half_strict {d : Nat} (V : Fin 3→Fin d→R)
    (q : Fin 3→R) (pos : ∀ i,0<q i ∧ 2*q i≤1)
    (mass : finSum q=1) (dep : ∀ j,coordinates V q j=0)
    (unit : ∀ i,dot (V i) (V i)=1) (off : ∀ i j,i≠j→dot (V i) (V j)≤0) :
    ∀ i,2*q i<1 := by
  intro i
  let p := swapPivot 0 i
  let W := fun j=>V (p j)
  let u := fun j=>q (p j)
  have p0 : p 0=i := by simp [p,swapPivot]
  have hm : finSum u=1 := (sum_swap q 0 i).trans mass
  have dp j : coordinates W u j=0 := by
    unfold coordinates
    have E := sum_swap (fun l=>q l*V l j) 0 i
    change finSum (fun l=>q (p l)*V (p l) j)=finSum (fun l=>q l*V l j) at E
    rw [E]
    exact dep j
  have ne : p 1≠p 2 := by
    intro E
    have B := congrArg p E
    dsimp only [p] at B
    rw [swap_self,swap_self] at B
    exact (show (1:Fin 3)≠2 by decide) B
  have J := triangular_dependency_head_half_strict W u (fun j=>(pos (p j)).1)
    (pos (p 0)).2 hm dp (fun j=>unit (p j)) (off _ _ ne)
  simpa [u,p0] using J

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
