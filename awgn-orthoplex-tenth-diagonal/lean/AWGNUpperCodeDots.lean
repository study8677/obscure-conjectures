import AWGNUpperCodeGeometry

namespace AwgnCompletion
open AwgnFieldProjection (dot dot_comm dot_add_right)
local notation "R" => RatCompletion

theorem common_shift_square {k g : Nat} (a : R) :
    dot (commonShift (k:=k) (g:=g) a) (commonShift a)=(g:R)*a*a := by
  unfold commonShift
  rw [dot_scale_left_real,dot_scale_right_real,extra_mask_square]
  grind

theorem singleton_common_dot {k g : Nat} (a : R) (i : Fin g) :
    dot (singletonAxis (k:=k) i) (commonShift a)= -a := by
  unfold commonShift
  rw [dot_scale_right_real,singleton_mask_dot]
  grind

theorem singleton_axis_shift_dot {k g : Nat} (a : R) (i j : Fin g) :
    dot (singletonAxis (k:=k) i) (singletonShift a j)=
      -a+a*(if j=i then 1 else 0) := by
  unfold singletonShift
  rw [dot_add_right,dot_scale_right_real,singleton_common_dot,singleton_axis_dot]

theorem singleton_shift_square {k g : Nat} (a : R) (i : Fin g) :
    dot (singletonShift (k:=k) a i) (singletonShift a i)=((g:R)-1)*a*a := by
  unfold singletonShift
  rw [dot_add_left_real,dot_add_right,dot_add_right]
  simp only [dot_scale_left_real,dot_scale_right_real,common_shift_square,
    singleton_common_dot,singleton_axis_dot,ite_true]
  rw [dot_comm (commonShift a),singleton_common_dot]
  grind

theorem singleton_shift_cross {k g : Nat} (a : R) (i j : Fin g) (h : i≠j) :
    dot (singletonShift (k:=k) a i) (singletonShift a j)=((g:R)-2)*a*a := by
  unfold singletonShift
  rw [dot_add_left_real,dot_add_right,dot_add_right]
  simp only [dot_scale_left_real,dot_scale_right_real,common_shift_square,
    singleton_common_dot,singleton_axis_dot,Ne.symm h,ite_false]
  rw [dot_comm (commonShift a),singleton_common_dot]
  grind

theorem common_singleton_shift_dot {k g : Nat} (a : R) (i : Fin g) :
    dot (commonShift (k:=k) (g:=g) a) (singletonShift a i)=((g:R)-1)*a*a := by
  unfold singletonShift
  rw [dot_add_right,dot_scale_right_real,common_shift_square,
    dot_comm (commonShift a),singleton_common_dot]
  grind

theorem binary_axis_shifts {k g : Nat} (a : R) (i : Fin (k+k)) :
    dot (binaryAxis g i) (commonShift a)=0 ∧ ∀ j : Fin g,dot (binaryAxis g i) (singletonShift a j)=0 := by
  obtain ⟨H,J⟩ := binary_mask_and_extra (g:=g) i
  have Z : dot (binaryAxis g i) (commonShift a)=0 := by
    unfold commonShift
    rw [dot_scale_right_real,H,AwgnFieldToolkit.mul_zero]
  refine ⟨Z,fun j=>?_⟩
  unfold singletonShift
  rw [dot_add_right,dot_scale_right_real,Z,J,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_add]

theorem square_free_upper_code_unit (k g : Nat) (a : R) (i : Fin ((k+k)+g)) :
    dot (squareFreeUpperCode k g a i) (squareFreeUpperCode k g a i)=1 := by
  refine Fin.addCases (fun b=>?_) (fun c=>?_) i
  · simp only [squareFreeUpperCode,Fin.addCases_left]
    apply stereo_unit_of_orthogonal
    · simp only [binary_axis_dot,ite_true]
    · exact (binary_axis_shifts a b).1
  · simp only [squareFreeUpperCode,Fin.addCases_right]
    apply stereo_unit_of_orthogonal
    · simp only [singleton_axis_dot,ite_true]
    · rw [singleton_axis_shift_dot,ite_eq_left rfl]
      grind

theorem binary_dot_numerator {k g : Nat} (a : R) (i j : Fin (k+k)) :
    let P : R := (g:R)*a*a
    ((1+P)*(1+P))*dot (stereoUnit (binaryAxis g i) (commonShift a))
      (stereoUnit (binaryAxis g j) (commonShift a)) =
      (1-P)*(1-P)*dot (binaryAxis g i) (binaryAxis g j)+4*P := by
  intro P
  have H := stereo_dot_scaled (binaryAxis g i) (binaryAxis g j) (commonShift a) (commonShift a)
  have E := (binary_axis_shifts (g:=g) a i).1
  have J := (dot_comm (commonShift a) (binaryAxis g j)).trans (binary_axis_shifts (g:=g) a j).1
  rw [common_shift_square,E,J] at H
  dsimp [P]
  grind

theorem binary_singleton_dot_numerator {k g : Nat} (a : R) (i : Fin (k+k)) (j : Fin g) :
    let P : R := (g:R)*a*a
    let Q : R := ((g:R)-1)*a*a
    ((1+P)*(1+Q))*dot (stereoUnit (binaryAxis g i) (commonShift a))
      (stereoUnit (singletonAxis j) (singletonShift a j)) = -2*a*(1-Q)+4*Q := by
  intro P Q
  have H := stereo_dot_scaled (binaryAxis g i) (singletonAxis j) (commonShift a) (singletonShift a j)
  have E := (binary_axis_shifts a i).2 j
  have J := (dot_comm (commonShift a) (singletonAxis j)).trans (singleton_common_dot (k:=k) a j)
  rw [common_shift_square,singleton_shift_square,(binary_mask_and_extra i).2 j,E,J,common_singleton_shift_dot] at H
  dsimp [P,Q]
  grind

theorem singleton_pair_dot_numerator {k g : Nat} (a : R) (i j : Fin g) (h : i≠j) :
    let Q : R := ((g:R)-1)*a*a
    ((1+Q)*(1+Q))*dot (stereoUnit (singletonAxis (k:=k) i) (singletonShift a i))
      (stereoUnit (singletonAxis j) (singletonShift a j)) =
      -4*a*(1-Q)+4*((g:R)-2)*a*a := by
  intro Q
  have H := stereo_dot_scaled (singletonAxis (k:=k) i) (singletonAxis j) (singletonShift a i) (singletonShift a j)
  rw [singleton_shift_square,singleton_shift_square,singleton_axis_dot,singleton_axis_shift_dot,
    dot_comm (singletonShift a i) (singletonAxis j),singleton_axis_shift_dot,singleton_shift_cross a i j h] at H
  simp only [h,Ne.symm h,ite_false] at H
  dsimp [Q]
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
