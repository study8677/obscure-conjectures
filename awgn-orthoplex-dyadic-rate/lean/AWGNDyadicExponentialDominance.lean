import AWGNExponentialUpperBounds

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_nonneg mul_pos mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

private theorem cancel_pos_from_right (a b p : R) (hp : 0<p) (h : a*p≤b*p) : a≤b := by
  by_cases h' : a≤b
  · exact h'
  · have H := mul_pos (show 0<a-b by grind) hp
    grind

theorem exp_term_dyadic_lower (m : Nat) (c : R) (hc : 2*(m:R)≤c) :
    ∀ j : Nat,j≤m → ((2^j:Nat):R)≤expTerm c j := by
  intro j
  induction j with
  | zero =>
    intro _
    exact AwgnFieldToolkit.le_refl
  | succ j ih =>
    intro hj
    let p : R := (j:R)+1
    let K : R := ((2^j:Nat):R)
    have jp := nat_real_nonnegative j
    have cm := nat_real_nonnegative m
    have pp : 0<p := by dsimp [p]; grind
    have compare_p : p≤(m:R) := by
      have H := nat_real_le hj
      have J : ((j+1:Nat):R)=(j:R)+1 := natr_add j 1
      dsimp [p]
      grind
    have step : expTerm c (j+1)*p=expTerm c j*c := AwgnFieldToolkit.div_mul_cancel (by grind)
    have kn : 0≤K := nat_real_nonnegative _
    have c0 : 0≤c := by grind
    have order : K≤expTerm c j := ih (by omega)
    have C : 2*p≤c := by
      have P := mul_le_mul_of_nonneg_left compare_p (show (0:R)≤2 by grind)
      exact AwgnFieldToolkit.le_trans P hc
    have lo := mul_le_mul_of_nonneg_left C kn
    have hi := mul_le_mul_of_nonneg_right order c0
    have eq : ((2^(j+1):Nat):R)=K*2 := by
      rw [Nat.pow_succ,natr_mul]
      rfl
    apply cancel_pos_from_right _ _ p pp
    rw [eq, step]
    grind only

theorem positive_exp_dyadic_dominance (m : Nat) (c : R) (hc : 2*(m:R)≤c) :
    ((2^m:Nat):R)≤positiveExp c (by
      have P := nat_real_nonnegative m
      grind) := by
  have c0 : 0≤c := by have P := nat_real_nonnegative m; grind
  have term := exp_term_dyadic_lower m c hc m (Nat.le_refl _)
  have ge : expTerm c m≤expPartial c m := by
    cases m with
    | zero => exact AwgnFieldToolkit.le_refl
    | succ j =>
      have H := exp_partial_monotone c c0 0 j (by omega)
      change 1≤expPartial c j at H
      change expTerm c (j+1)≤expPartial c j+expTerm c (j+1)
      grind
  have eventually := limit_of_nondecreasing_ge_term (expPartial c) (positiveExp c c0)
    (positive_exp_converges c c0) (exp_partial_monotone c c0) m
  exact AwgnFieldToolkit.le_trans term (AwgnFieldToolkit.le_trans ge eventually)

theorem real_exp_dyadic_inactive_bound (m : Nat) (hm : 1≤m) (x : R) (hx : x≤ -2*(m:R)) :
    realExp x≤1/((2^m:Nat):R) := by
  have m1 : (1:R)≤(m:R) := nat_real_le hm
  have xn : ¬0≤x := by grind
  have c0 : 0≤ -x := by grind
  let B := positiveExp (-x) c0
  let P : R := ((2^m:Nat):R)
  have hP : (1:R)≤P := nat_real_le (show 1≤2^m from Nat.pow_pos (by omega))
  have H : P≤B := positive_exp_dyadic_dominance m (-x) (by grind)
  have hp : 0<P := by grind
  have hb : 0<B := by grind
  have invP := inverse_positive_of_positive B hb
  have Q := mul_le_mul_of_nonneg_right H (show 0≤1/B by grind)
  have E : (1/B)*B=1 := AwgnFieldToolkit.div_mul_cancel (by grind)
  unfold realExp
  rw [dite_eq_right xn]
  change 1/B≤1/P
  apply le_div_of_mul_le _ _ _ hp
  grind only

end AwgnCompletion
