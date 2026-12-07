import Init.Omega

namespace IntegralLineArithmetic

theorem half_integer_over_budget (r : Int) (hr : 31 ≤ r) : 4*5 < r := by omega

theorem even_difference (a b x : Int)
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) (hx : a-b=2*x) : a=b ∧ x=0 := by omega

theorem alternating_fixed (x y : Int) (h₁ : x+y=48) (h₂ : x=y) : x=24 := by omega

theorem gap_local (a s b t : Int) (h : a+b-2+s+t=46) : (a+s)+(b+t)=48 := by omega

theorem square_bounds_integer (t : Int) : t ≤ t*t := by
  by_cases h : t ≤ 0
  · have u : 0 ≤ t*t := Int.mul_nonneg_of_nonpos_of_nonpos h h
    omega
  · have e : 0 ≤ t*(t-1) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub, Int.mul_one] at e
    omega

theorem sum_squares_bound (xs : List Int) :
    xs.sum ≤ (xs.map fun x => x*x).sum := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons]
    have hx := square_bounds_integer x
    omega

theorem final_budget (r N low : Int) (hr : 31≤r) (hn : N≤302) (hl : low≤22*5) :
    24*r ≠ 2*N+low := by omega

theorem odd_budget (c z : Int) (h : 2*z=c) : c%2=0 := by omega

#print axioms half_integer_over_budget
#print axioms even_difference
#print axioms alternating_fixed
#print axioms gap_local
#print axioms square_bounds_integer
#print axioms sum_squares_bound
#print axioms final_budget
#print axioms odd_budget
end IntegralLineArithmetic
