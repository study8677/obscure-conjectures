import AWGNNonacutePositiveDependenceSupport
import AWGNActiveSupportHasTwo
import AWGNFixedNormalCompressionGeneral

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 13000000 in
theorem dependent_nonzero_nonacute_pair_opposed {d : Nat} (x y : Fin d→R)
    (xn : ∃ j,x j≠0) (yn : ∃ j,y j≠0) (xy : dot x y≤0)
    (dep : ¬CoordinateIndependent (Fin.cases x (fun _ : Fin 1=>y))) :
    ∃ r : R,0<r ∧ ∀ j,x j+r*y j=0 := by
  let A : Fin 2→Fin d→R := Fin.cases x (fun _=>y)
  have off i j (ne : i≠j) : dot (A i) (A j)≤0 := by
    revert ne
    refine Fin.cases (motive:=fun i=>i≠j→dot (A i) (A j)≤0) ?_ ?_ i
    · exact Fin.cases (motive:=fun j=>(0:Fin 2)≠j→dot (A 0) (A j)≤0)
        (fun h=>False.elim (h rfl)) (fun _ _=>xy) j
    · intro i
      refine Fin.cases (motive:=fun j=>i.succ≠j→dot (A i.succ) (A j)≤0) ?_ ?_ j
      · intro _;change dot y x≤0; rwa [dot_comm]
      · intro j h;exact False.elim (h (congrArg Fin.succ (Subsingleton.elim _ _)))
  obtain ⟨c,c0,cp,cz,ort,pol⟩ := dependent_nonacute_has_positive_support A off dep
  have cn i : 0<c i := by
    have A0 : ∀ i,∃ l,A i l≠0 := Fin.cases (motive:=fun i=>∃ l,A i l≠0) xn (fun _=>yn)
    obtain ⟨b,k,ct,lo,take,_,ti,_,tp,_,_,_,_⟩ :=
      partition_nonzero_dependence_into_at_least_two A A0 c c0 cp cz ort
    have hb : b=2 := by omega
    subst b
    have cover : i=take 0 ∨ i=take 1 := by
      have h : ∀ x : Fin 2,x=take 0 ∨ x=take 1 := by
        let u := take 0
        let v := take 1
        have uv : u≠v := fun e=> (by decide : (0:Fin 2)≠1) (ti e)
        intro x
        by_cases xu : x=u
        · exact Or.inl xu
        · have U := u.isLt
          have V := v.isLt
          have X := x.isLt
          have n : u.val≠v.val := fun h=>uv (Fin.ext h)
          have n' : x.val≠u.val := fun h=>xu (Fin.ext h)
          exact Or.inr (Fin.ext (by omega))
      exact h i
    rcases cover with h|h
    · rw [h];exact tp 0
    · rw [h];exact tp 1
  exact positive_two_support_opposed_ratio A c cn cz

theorem positive_nonacute_triple_independent_pair {d : Nat} (z x y : Fin d→R)
    (zn : ∃ j,z j≠0) (xn : ∃ j,x j≠0) (yn : ∃ j,y j≠0)
    (xy : dot x y≤0) (xz : dot x z≤0) (yz : dot y z≤0)
    (r e : R) (rel : ∀ j,z j+r*x j+e*y j=0) :
    CoordinateIndependent (Fin.cases x (fun _ : Fin 1=>y)) := by
  apply Classical.byContradiction
  intro diff
  obtain ⟨a,ap,opp⟩ := dependent_nonzero_nonacute_pair_opposed x y xn yn xy diff
  have X : x=(fun j=>(-a)*y j) := by
    funext j;have H:=opp j;grind only
  have O := xz
  rw [X,dot_scale_left_real] at O
  have m : a*(-dot y z)≤a*0 := by
    rw [AwgnFieldToolkit.mul_zero,show a*(-dot y z)=(-a)*dot y z from by grind only]
    exact O
  have Q := positive_scale_le_cancel ap m
  have Y : dot y z=0 := by grind only
  have X' : dot x z=0 := by rw [X,dot_scale_left_real,Y,AwgnFieldToolkit.mul_zero]
  have Z : z=(fun j=> -(r*x j)+ -(e*y j)) := by funext j;have H:=rel j;grind only
  have D : dot z z=0 := by
    rw [show dot z z=dot (fun j=> -(r*x j)+ -(e*y j)) z from congrArg (fun u=>dot u z) Z]
    rw [dot_comm (fun j=> -(r*x j)+ -(e*y j)) z,AwgnFieldProjection.dot_add_right]
    have e1 : (fun j=> -(r*x j))=(fun j=>(-r)*x j) := by funext j;grind only
    have e2 : (fun j=> -(e*y j))=(fun j=>(-e)*y j) := by funext j;grind only
    rw [e1,e2,dot_scale_right_real,dot_scale_right_real,dot_comm z x,dot_comm z y,X',Y,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_add]
  obtain ⟨j,h⟩ := zn
  exact h (AwgnFieldProjection.dot_self_eq_zero _ D j)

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
