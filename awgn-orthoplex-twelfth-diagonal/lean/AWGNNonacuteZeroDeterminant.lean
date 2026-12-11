import AWGNCompactHalfplaneTerminalDispatch
import AWGNOpposedLineConvexRatio

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_self_nonneg)
open AwgnFieldToolkit (mul_pos div_mul_cancel le_of_lt)

theorem normal_nonacute_nonzero_det_nonpositive_opposed {d : Nat}
    (p q : Fin d→R) (pp : 0<dot p p) (qn : ∃ j,q j≠0)
    (pq : dot p q≤0) (det : dot p p*dot q q-dot p q*dot p q≤0) :
    ∃ c : R,0<c ∧ ∀ j,q j= -(c*p j) := by
  let z : R := dot p p
  let w : R := dot p q
  let a : R := w/z
  let e := fun j=>q j+(-a)*p j
  have zn : z≠0 := by change 0<z at pp;grind only
  have A : a*z=w := div_mul_cancel zn
  have pq' : dot q p=w := dot_comm _ _
  have s : dot e e=dot q q-2*a*w+a*a*z := by
    unfold e
    rw [dot_add_left_real,AwgnFieldProjection.dot_add_right,AwgnFieldProjection.dot_add_right,
      dot_scale_right_real,dot_scale_left_real,dot_scale_left_real,dot_scale_right_real,pq']
    change _=dot q q-2*a*w+a*a*z
    grind only
  have P : z*dot e e=z*dot q q-w*w := by rw [s];grind only
  have nn := dot_self_nonneg e
  have e0 : dot e e=0 := by
    have det' : z*dot q q-w*w≤0 := det
    by_cases hp : 0<dot e e
    · have h := mul_pos pp hp
      rw [P] at h
      grind only
    · grind only
  have Z := AwgnFieldProjection.dot_self_eq_zero e e0
  have valeq j : q j=a*p j := by have H:=Z j;change q j+(-a)*p j=0 at H;grind only
  have an : a≠0 := by
    obtain ⟨j,h⟩ := qn
    intro az
    exact h (by rw [valeq,az,AwgnFieldToolkit.zero_mul])
  have aa : a<0 := by
    by_cases P : 0<a
    · have h := mul_pos P pp
      change 0<a*z at h
      rw [A] at h
      change w≤0 at pq
      grind only
    · grind only
  exact ⟨-a,by grind only,fun j=>by rw [valeq];grind only⟩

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
