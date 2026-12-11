import AWGNUpperCodeDots

namespace AwgnCompletion
open AwgnFieldProjection (dot dot_comm)
local notation "R" => RatCompletion

theorem divide_comparison_positive (D x y : R) (hp : 0<D) (h : D*x≤D*y) : x≤y := by
  by_cases H : x≤y
  · exact H
  · exfalso
    have L := AwgnFieldToolkit.mul_pos hp (show 0<x-y by grind)
    grind

theorem small_parameter_PQ {g : Nat} (h1 : 1≤g) (h3 : g≤3) (a : R)
    (ha : 0<a) (hsmall : a≤1/64) :
    let P : R := (g:R)*a*a
    let Q : R := ((g:R)-1)*a*a
    0≤P ∧ P≤a/16 ∧ 0≤Q ∧ Q≤a/16 := by
  intro P Q
  have hh1 : (1:R)≤(g:R) := nat_real_le h1
  have hh3 : (g:R)≤(3:R) := nat_real_le h3
  have a0 := AwgnFieldToolkit.le_of_lt ha
  have hsq := AwgnFieldToolkit.mul_nonneg a0 a0
  have hg := AwgnFieldToolkit.mul_nonneg (show 0≤(g:R) by grind) hsq
  have hQ := AwgnFieldToolkit.mul_nonneg (show 0≤(g:R)-1 by grind) hsq
  have hP3 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hh3 hsq
  have hQ3 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (show (g:R)-1≤3 by grind) hsq
  have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hsmall a0
  dsimp only [P,Q]
  grind

theorem small_denominator_box (P Q : R) (hP : 0≤P ∧ P≤1/16) (hQ : 0≤Q ∧ Q≤1/16) :
    1≤(1+P)*(1+Q) ∧ (1+P)*(1+Q)≤2 := by
  have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (show 1≤1+P by grind) (show 0≤1+Q by grind)
  have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (show 1+P≤17/16 by grind) (show 0≤1+Q by grind)
  have K := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (show 1+Q≤17/16 by grind) (show (0:R)≤17/16 by grind)
  grind

theorem binary_different_axes_upper {k g : Nat} (a : R) (i j : Fin (k+k))
    (h : binaryAxisLabel i≠binaryAxisLabel j) :
    let x := dot (stereoUnit (binaryAxis g i) (commonShift a))
      (stereoUnit (binaryAxis g j) (commonShift a))
    0≤x ∧ x≤4*(g:R)*a*a := by
  intro x
  let P : R := (g:R)*a*a
  have P0 : 0≤P := by
    rw [show P=dot (commonShift (k:=k) (g:=g) a) (commonShift a) from (common_shift_square a).symm]
    exact AwgnFieldProjection.dot_self_nonneg _
  have H := binary_dot_numerator (g:=g) a i j
  rw [binary_axis_dot] at H
  simp only [h,ite_false,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_add] at H
  change ((1+P)*(1+P))*x=4*P at H
  let D := (1+P)*(1+P)
  have hp : 0<D := by
    dsimp [D]
    exact AwgnFieldToolkit.mul_pos (by grind) (by grind)
  have D1 : 1≤D := by
    unfold D
    have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (show 1≤1+P by grind) (show 0≤1+P by grind)
    grind
  have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_right D1 (show 0≤4*P by grind)
  have T : D*x≤D*(4*P) := by
    change D*x=4*P at H
    grind
  have U := divide_comparison_positive D x (4*P) hp T
  have Z : 0≤x := by
    apply divide_comparison_positive D 0 x hp
    change D*x=4*P at H
    grind
  exact ⟨Z,by dsimp [P] at U;grind⟩

theorem binary_same_axis_upper {k g : Nat} (a : R) (i j : Fin (k+k))
    (h : binaryAxisLabel i=binaryAxisLabel j) (ne : i≠j)
    (g1 : 1≤g) (g3 : g≤3) (ha : 0<a) (hsmall : a≤1/64) :
    dot (stereoUnit (binaryAxis g i) (commonShift a))
      (stereoUnit (binaryAxis g j) (commonShift a)) ≤ -a/2 := by
  let P := (g:R)*a*a
  obtain ⟨P0,Pa,_,_⟩ := small_parameter_PQ g1 g3 a ha hsmall
  have pbox : 0≤P ∧ P≤1/16 := ⟨P0,by dsimp only [P];grind⟩
  have hd := small_denominator_box P P pbox pbox
  have H := binary_dot_numerator (g:=g) a i j
  rw [binary_axis_dot] at H
  simp only [h,ne,ite_true,ite_false] at H
  change ((1+P)*(1+P))*_=(1-P)*(1-P)*(-1)+4*P at H
  apply divide_comparison_positive ((1+P)*(1+P)) _ _ (by grind)
  rw [H]
  have P2 := AwgnFieldToolkit.mul_nonneg P0 P0
  have T := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hd.2 (show 0≤a/2 by grind)
  grind

theorem binary_singleton_upper {k g : Nat} (a : R) (i : Fin (k+k)) (j : Fin g)
    (g1 : 1≤g) (g3 : g≤3) (ha : 0<a) (hsmall : a≤1/64) :
    dot (stereoUnit (binaryAxis g i) (commonShift a))
      (stereoUnit (singletonAxis j) (singletonShift a j)) ≤ -a/2 := by
  let P := (g:R)*a*a
  let Q := ((g:R)-1)*a*a
  obtain ⟨P0,Pa,Q0,Qa⟩ := small_parameter_PQ g1 g3 a ha hsmall
  have pbox : 0≤P ∧ P≤1/16 := ⟨P0,by dsimp only [P];grind⟩
  have qbox : 0≤Q ∧ Q≤1/16 := ⟨Q0,by dsimp only [Q];grind⟩
  have hd := small_denominator_box P Q pbox qbox
  have H := binary_singleton_dot_numerator a i j
  change ((1+P)*(1+Q))*_ = -2*a*(1-Q)+4*Q at H
  apply divide_comparison_positive ((1+P)*(1+Q)) _ _ (by grind)
  rw [H]
  have T := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hd.2 (show 0≤a/2 by grind)
  have B := AwgnFieldToolkit.mul_le_mul_of_nonneg_left qbox.2 (show 0≤a by grind)
  grind

theorem singleton_pair_upper {k g : Nat} (a : R) (i j : Fin g) (h : i≠j)
    (g1 : 1≤g) (g3 : g≤3) (ha : 0<a) (hsmall : a≤1/64) :
    dot (stereoUnit (singletonAxis (k:=k) i) (singletonShift a i))
      (stereoUnit (singletonAxis j) (singletonShift a j)) ≤ -a/2 := by
  let Q := ((g:R)-1)*a*a
  obtain ⟨P0,Pa,Q0,Qa⟩ := small_parameter_PQ g1 g3 a ha hsmall
  have qbox : 0≤Q ∧ Q≤1/16 := ⟨Q0,by dsimp only [Q];grind⟩
  have hd := small_denominator_box Q Q qbox qbox
  have H := singleton_pair_dot_numerator (k:=k) a i j h
  change ((1+Q)*(1+Q))*_ = -4*a*(1-Q)+4*((g:R)-2)*a*a at H
  apply divide_comparison_positive ((1+Q)*(1+Q)) _ _ (by grind)
  rw [H]
  have T := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hd.2 (show 0≤a/2 by grind)
  have B := AwgnFieldToolkit.mul_le_mul_of_nonneg_left qbox.2 (show 0≤a by grind)
  have S := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt ha) (AwgnFieldToolkit.le_of_lt ha)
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
