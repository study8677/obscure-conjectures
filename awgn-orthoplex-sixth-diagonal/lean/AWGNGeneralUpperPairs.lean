import AWGNUpperPairBounds

namespace AwgnCompletion
open AwgnFieldProjection (dot dot_comm)
local notation "R" => RatCompletion

theorem small_parameter_PQ_general {g : Nat} (h1 : 1≤g) (a : R)
    (ha : 0<a) (hgsmall : (g:R)*a≤1/16) :
    let P : R := (g:R)*a*a
    let Q : R := ((g:R)-1)*a*a
    0≤P ∧ P≤a/16 ∧ 0≤Q ∧ Q≤a/16 := by
  intro P Q
  have hh1 : (1:R)≤(g:R) := nat_real_le h1
  have a0 := AwgnFieldToolkit.le_of_lt ha
  have hsq := AwgnFieldToolkit.mul_nonneg a0 a0
  have hg := AwgnFieldToolkit.mul_nonneg (show 0≤(g:R) by grind) hsq
  have hQ := AwgnFieldToolkit.mul_nonneg (show 0≤(g:R)-1 by grind) hsq
  have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hgsmall a0
  dsimp only [P,Q]
  grind

theorem binary_same_axis_upper_general {k g : Nat} (a : R) (i j : Fin (k+k))
    (h : binaryAxisLabel i=binaryAxisLabel j) (ne : i≠j)
    (g1 : 1≤g) (ha : 0<a) (hsmall : a≤1/64) (hgsmall : (g:R)*a≤1/16) :
    dot (stereoUnit (binaryAxis g i) (commonShift a))
      (stereoUnit (binaryAxis g j) (commonShift a)) ≤ -a/2 := by
  let P := (g:R)*a*a
  obtain ⟨P0,Pa,_,_⟩ := small_parameter_PQ_general g1 a ha hgsmall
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

theorem binary_singleton_upper_general {k g : Nat} (a : R) (i : Fin (k+k)) (j : Fin g)
    (g1 : 1≤g) (ha : 0<a) (hsmall : a≤1/64) (hgsmall : (g:R)*a≤1/16) :
    dot (stereoUnit (binaryAxis g i) (commonShift a))
      (stereoUnit (singletonAxis j) (singletonShift a j)) ≤ -a/2 := by
  let P := (g:R)*a*a
  let Q := ((g:R)-1)*a*a
  obtain ⟨P0,Pa,Q0,Qa⟩ := small_parameter_PQ_general g1 a ha hgsmall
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

theorem singleton_pair_upper_general {k g : Nat} (a : R) (i j : Fin g) (h : i≠j)
    (g1 : 1≤g) (ha : 0<a) (hsmall : a≤1/64) (hgsmall : (g:R)*a≤1/16) :
    dot (stereoUnit (singletonAxis (k:=k) i) (singletonShift a i))
      (stereoUnit (singletonAxis j) (singletonShift a j)) ≤ -a/2 := by
  let Q := ((g:R)-1)*a*a
  obtain ⟨P0,Pa,Q0,Qa⟩ := small_parameter_PQ_general g1 a ha hgsmall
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
