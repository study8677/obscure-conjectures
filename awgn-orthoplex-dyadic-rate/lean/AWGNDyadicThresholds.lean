import AWGNDyadicExponentialDominance

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_nonneg mul_pos mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

private theorem cancel_pos_right (a b p : R) (hp : 0<p) (h : a*p≤b*p) : a≤b := by
  by_cases h' : a≤b
  · exact h'
  · have H := mul_pos (show 0<a-b by grind) hp
    grind

private theorem nat_cube_step (n : Nat) (h : 4≤n) :
    (n+1)*(n+1)*(n+1)≤2*(n*n*n) := by
  have A := Nat.mul_le_mul_right n h
  have B : 3*n+1≤n*n := by omega
  have C := Nat.mul_le_mul_right (n*n) h
  calc
    _ = n*n*n+3*(n*n)+(3*n+1) := by grind
    _ ≤ n*n*n+4*(n*n) := by omega
    _ ≤ 2*(n*n*n) := by
      have D : n*(n*n)=n*n*n := by grind
      omega

theorem nat_cube_le_two_power (m : Nat) (h : 10≤m) : m*m*m≤2^m := by
  obtain ⟨j,rfl⟩ : ∃ j, m=10+j := ⟨m-10,by omega⟩
  induction j with
  | zero => decide
  | succ j ih =>
    change (10+j+1)*(10+j+1)*(10+j+1)≤2^(10+j+1)
    rw [Nat.pow_succ]
    have B := nat_cube_step (10+j) (by omega)
    omega

noncomputable def dyadicScale (m : Nat) : R := ((2^m:Nat):R)

private theorem two_power_mono {i j : Nat} (h : i≤j) : 2^i≤2^j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m h ih => rw [Nat.pow_succ]; omega

private theorem nat_index_below_power (m : Nat) : m+1≤2^m := by
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; omega

theorem dyadic_scale_mono {i j : Nat} (h : i≤j) : dyadicScale i≤dyadicScale j :=
  nat_real_le (two_power_mono h)

theorem dyadic_bracket (s : R) (hs : 1≤s) :
    ∃ m : Nat,dyadicScale m≤s ∧ s<dyadicScale (m+1) := by
  obtain ⟨n,hn⟩ := natural_strictly_above_real s
  have M := nat_real_le (Nat.le_trans (Nat.le_succ n) (nat_index_below_power n))
  have H : s<dyadicScale n := by
    change s<((2^n:Nat):R)
    grind
  clear hn M
  induction n with
  | zero =>
    change s<(1:R) at H
    grind
  | succ n ih =>
    by_cases Q : s<dyadicScale n
    · exact ih Q
    · exact ⟨n,by grind,H⟩

theorem dyadic_bracket_index_large {s : R} {N m : Nat}
    (hS : dyadicScale N≤s) (hu : s<dyadicScale (m+1)) : N≤m := by
  by_cases H : N≤m
  · exact H
  · have P := dyadic_scale_mono (show m+1≤N by omega)
    grind

/-- Conservative later-scale domain for the rational parameter a=4m/2^m.
The required exponent is finite and explicit rather than optimal. -/
theorem dyadic_parameter_small {g m : Nat} (hm : 256*g+16≤m)
    (s : R) (sU : s≤2*dyadicScale m) :
    let a : R := 4*(m:R)/dyadicScale m
    a≤1/64 ∧ (g:R)*a≤1/16 ∧ s*(4*(g:R)*a*a)≤1/2 := by
  intro a
  let y : R := (m:R)
  let P := dyadicScale m
  have hP : (1:R)≤P := nat_real_le (Nat.pow_pos (by omega))
  have P0 : 0<P := by grind
  have y16 : (16:R)≤y := nat_real_le (show 16≤m by omega)
  have y0 : 0<y := by grind
  have y100 : 0≤y := by grind
  have aP : a*P=4*y := AwgnFieldToolkit.div_mul_cancel (by grind)
  have a0 : 0≤a := by
    by_cases h : 0≤a
    · exact h
    · have H := mul_pos (show 0< -a by grind) P0
      grind
  have Hg := nat_real_le hm
  rw [natr_add,natr_mul] at Hg
  change (256:R)*(g:R)+16≤y at Hg
  have pc := nat_real_le (nat_cube_le_two_power m (by omega))
  rw [natr_mul,natr_mul] at pc
  change y*y*y≤P at pc
  have cy := mul_le_mul_of_nonneg_right pc a0
  have ap : a*y*y≤4 := by
    apply cancel_pos_right _ _ y y0
    grind
  have ysq :
      256≤y*y := by
    have H := mul_le_mul_of_nonneg_right y16 y100
    have J := mul_le_mul_of_nonneg_left y16 (show (0:R)≤16 by grind)
    grind
  have H1 := mul_le_mul_of_nonneg_right ysq a0
  have ysq2 : (64:R)*(g:R)≤y*y := by
    have H := mul_le_mul_of_nonneg_right (show (1:R)≤y by grind) y100
    have g0 := nat_real_nonnegative g
    grind
  have H2 := mul_le_mul_of_nonneg_right ysq2 a0
  have g0 := nat_real_nonnegative g
  have u0 : 0≤4*(g:R)*a*a := by
    have G := mul_nonneg (mul_nonneg (show 0≤4*(g:R) by grind) a0) a0
    exact G
  have B := mul_le_mul_of_nonneg_right sU u0
  change s*(4*(g:R)*a*a)≤(2*P)*(4*(g:R)*a*a) at B
  have eq : (2*P)*(4*(g:R)*a*a)=32*(g:R)*a*y := by
    calc
      _ = (8*(g:R)*a)*(a*P) := by grind
      _ = _ := by rw [aP]; grind
  rw [eq] at B
  have C := mul_le_mul_of_nonneg_left ap (show 0≤32*(g:R) by grind)
  refine ⟨by grind,by grind,?_⟩
  apply cancel_pos_right _ _ y y0
  have F := mul_le_mul_of_nonneg_right B y100
  grind

end AwgnCompletion
