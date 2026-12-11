import AWGNRealPairSelection

namespace AwgnCompletion
open AwgnFieldProjection (dot finSum finSum_scale finSum_sub finSum_le finSum_single)
local notation "R" => RatCompletion

theorem weighted_deficit_bounds {m : Nat} (w a : Fin m→R) (U c : R)
    (hw : finSum w=1) (hc : 0≤c)
    (h : ∀ j,c≤w j ∧ a j≤U) (i : Fin m) :
    c*(U-a i)≤U-finSum (fun j=>w j*a j) := by
  have hz j : 0≤w j*(U-a j) := AwgnFieldToolkit.mul_nonneg
    (by have H := (h j).1;grind) (by have H := (h j).2;grind)
  let f : Fin m→R := fun j=>w j*(U-a j)
  have hl : f i≤finSum f := by
    rw [←finSum_single f i]
    apply finSum_le
    intro j
    split
    · exact AwgnFieldToolkit.le_refl
    · exact hz j
  have hf : finSum f = U-finSum (fun j=>w j*a j) := by
    unfold f
    have E : (fun j=>w j*(U-a j))=(fun j=>U*w j-w j*a j) := by
      funext j
      grind
    rw [E,finSum_sub,finSum_scale,hw]
    grind
  have hl' := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (h i).1
    (show 0≤U-a i by have H := (h i).2;grind)
  change c*(U-a i)≤f i at hl'
  rw [hf] at hl
  exact AwgnFieldToolkit.le_trans hl' hl

theorem weighted_difference_bounds {m : Nat} (w a : Fin m→R) (U c : R)
    (hw : finSum w=1) (hc : 0≤c)
    (h : ∀ j,c≤w j ∧ a j≤U) (i j : Fin m) :
    -(U-finSum (fun j=>w j*a j))≤c*(a i-a j) ∧
      c*(a i-a j)≤U-finSum (fun j=>w j*a j) := by
  have hi := weighted_deficit_bounds w a U c hw hc h i
  have hj := weighted_deficit_bounds w a U c hw hc h j
  have Hi := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (h i).2 hc
  have Hj := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (h j).2 hc
  grind

theorem finite_dot_abs_cap {d : Nat} (p q : Fin d→R) (P Q : R)
    (hp : ∀ j,-P≤p j ∧ p j≤P) (hq : ∀ j,-Q≤q j ∧ q j≤Q) :
    -((d:R)*(P*Q))≤dot p q ∧ dot p q≤(d:R)*(P*Q) := by
  unfold dot
  constructor
  · have E : -((d:R)*(P*Q))=finSum (fun (_ : Fin d)=> -(P*Q)) := by
      rw [AwgnCompletion.finSum_const_real]
      grind
    rw [E]
    exact finSum_le _ _ (fun j=>(real_mul_cap _ _ _ _ (hp j) (hq j)).1)
  · rw [←AwgnCompletion.finSum_const_real]
    exact finSum_le _ _ (fun j=>(real_mul_cap _ _ _ _ (hp j) (hq j)).2)

theorem scaled_transverse_error {d : Nat} (p q : Fin d→R) (s e A B H : R)
    (hs : 0<s)
    (hp : ∀ j,-(e*A+H/s)≤p j ∧ p j≤e*A+H/s)
    (hq : ∀ j,-(e*B+H/s)≤q j ∧ q j≤e*B+H/s) :
    -((d:R)*(e*e*(s*A*B)+e*H*(A+B)+H*H/s))≤s*dot p q ∧
      s*dot p q≤(d:R)*(e*e*(s*A*B)+e*H*(A+B)+H*H/s) := by
  have hS : s≠0 := by grind
  have D : (H/s)*s=H := AwgnFieldToolkit.div_mul_cancel hS
  have E : s*((d:R)*((e*A+H/s)*(e*B+H/s)))=
      (d:R)*(e*e*(s*A*B)+e*H*(A+B)+H*H/s) := by
    have D' : H*H/s=H*(H/s) := by
      have X : (H*H/s)*s=H*H := AwgnFieldToolkit.div_mul_cancel hS
      have X' : (H*(H/s))*s=H*H := by grind
      have Y := congrArg (fun x : R=>x*s⁻¹) (X.trans X'.symm)
      grind
    rw [D']
    grind
  obtain ⟨lo,hi⟩ := finite_dot_abs_cap p q _ _ hp hq
  have L := AwgnFieldToolkit.mul_le_mul_of_nonneg_left lo (AwgnFieldToolkit.le_of_lt hs)
  have U := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hi (AwgnFieldToolkit.le_of_lt hs)
  rw [E] at U
  have Em : s*(-((d:R)*((e*A+H/s)*(e*B+H/s)))) =
      -((d:R)*(e*e*(s*A*B)+e*H*(A+B)+H*H/s)) := by grind
  rw [Em] at L
  exact ⟨L,U⟩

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
