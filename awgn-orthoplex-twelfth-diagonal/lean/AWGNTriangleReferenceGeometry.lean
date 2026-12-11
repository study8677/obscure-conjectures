import AWGNConnectedDependentSimplex
import AWGNExactHyperplaneCompression

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates dot_coordinates dot_comm finSum CoordinateIndependent
  finSum_succ finSum_zero_size finSum_zero dot_add_right dot_sub)
open AwgnFieldToolkit (mul_pos)

theorem triangle_two_reference_test {d : Nat}
    (v : Fin 3→Fin d→R) (l : Fin 3→R) (lp : 0<l 0)
    (lz : coordinates v l=(fun _=>0))
    (aff : ∀ c : Fin 3→R,finSum c=0→coordinates v c=(fun _=>0)→∀ i,c i=0) :
    CoordinateIndependent (fun i : Fin 3=>Fin.cases (1:R) (fun j : Fin 2=>dot (v j.succ) (v i))) := by
  intro c cz i
  have c0 : finSum c=0 := by
    have H := cz 0
    simpa only [Fin.cases_zero,Lean.Grind.Semiring.mul_one] using H
  let x := coordinates v c
  have hx (j : Fin 2) : dot (v j.succ) x=0 := by
    rw [dot_coordinates]
    exact cz j.succ
  have X0 : dot (v 0) x=0 := by
    have J := congrArg (fun z=>dot x z) lz
    rw [dot_coordinates,AwgnFieldProjection.dot_zero_right,finSum_succ] at J
    have H : (fun j : Fin 2=>l j.succ*dot x (v j.succ))=(fun _=>0) := by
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

theorem one_row_independent_of_positive {d : Nat} (x : Fin d→R) (xp : 0<dot x x) :
    CoordinateIndependent (fun _ : Fin 1=>x) := by
  intro c cz i
  have E : (fun j=>c 0*x j)=fun _=>0 := by
    funext j
    have H := cz j
    rwa [finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero] at H
  have H := congrArg (fun z=>dot x z) E
  rw [dot_scale_right_real,AwgnFieldProjection.dot_zero_right] at H
  have n : i=0 := Fin.ext (by omega)
  rw [n]
  by_cases Y : c 0=0
  · exact Y
  · by_cases P : 0<c 0
    · have Q := mul_pos P xp
      grind only
    · have Q := mul_pos (show 0< -(c 0) by grind only) xp
      grind only

theorem two_reference_residual_positive {d : Nat} (z : Fin 2→Fin d→R)
    (ind : CoordinateIndependent z) (p0 : 0<dot (z 0) (z 0)) :
    let a := dot (z 0) (z 1)/dot (z 0) (z 0)
    let e := fun j=>z 1 j-a*z 0 j
    dot (z 0) e=0 ∧ 0<dot e e := by
  intro a e
  have eq : a*dot (z 0) (z 0)=dot (z 0) (z 1) := AwgnFieldToolkit.div_mul_cancel (by grind only)
  have ne : e≠(fun _=>0) := by
    intro h
    let c : Fin 2→R := Fin.cases (-a) (fun _=>1)
    have rel j : finSum (fun i=>c i*z i j)=0 := by
      rw [finSum_succ,finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero]
      have J := congrFun h j
      change z 1 j-a*z 0 j=0 at J
      simp only [c,Fin.cases_zero,Fin.cases_succ,Lean.Grind.Semiring.one_mul]
      grind only
    have J := ind c rel 1
    change (1:R)=0 at J
    grind only
  constructor
  · unfold e
    rw [dot_sub,dot_scale_right_real,eq]
    grind only
  · have H := AwgnFieldProjection.dot_self_nonneg e
    by_cases B : dot e e=0
    · exact False.elim (ne (funext (AwgnFieldProjection.dot_self_eq_zero e B)))
    · grind only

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
