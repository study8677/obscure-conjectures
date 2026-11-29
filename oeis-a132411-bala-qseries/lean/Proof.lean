/-
Formal Proof of OEIS A132411 (Peter Bala's Sparse q-Series Identity)
====================================================================

Problem Statement (OEIS A132411, Peter Bala, May 10, 2025):
  Consider the formal power series in ℤ[[q]]:

      F(q) = ∑_{n ≥ 0} q^{2n} ∏_{k ≥ 2n+2} (1 - (-q)^k).

  We prove as an exact formal power series identity in ℤ[[q]]:

      F(q) = ∑_{m ≥ 1} q^{m^2 - 1} = 1 + q^3 + q^8 + q^{15} + q^{24} + ⋯.

  Clarification on Bala's OEIS A132411 prose wording:
  OEIS A132411 has valid term a(1) = 1 (alongside a(0) = 0 and a(n) = n^2 - 1 for n ≥ 2).
  Bala's displayed right-hand side `1 + q^3 + q^8 + q^{15} + q^{24} + ...` has
  coefficient 0 at q^1 (not 1), so the nonzero exponents of F(q) are precisely
  {m^2 - 1 : m ≥ 1} = OEIS A005563 = A132411 \ {1}.

Proof Architecture (100% elementary, denominator-free, zero Mathlib, zero `sorry`):
  Working in the ring `FPS := Nat → Int` of formal power series ℤ[[t]] and
  congruences modulo t^{2M+1} (`EqMod (2*M + 1)`):
  1. Finite Euler Identity (`euler_S_congr`):
     Let A_K(z) = ∑_{m=0}^K z^m ∏_{k=m+1}^K (1 - t^k).
     Then A_K(t) = 1 and (1 - z) A_K(z) = A_K(z t) - z^{K+1}, yielding
       P_K^+(t) A_K(-t) ≡ P_K^-(t) (mod t^{K+1}),
     hence for S_M(t) = ∑_{n=0}^{M-1} t^{2n+1} ∏_{k=2n+2}^{2M} (1 - t^k):
       P_{2M}^+(t) · (2 S_M(t)) ≡ P_{2M}^+(t) - P_{2M}^-(t) (mod t^{2M+1}).
  2. Homogeneous q-Binomial Theorem (`q_binom_hom`) & Denominator-Free Product Formula
     (`q_binom_prod`) for Gaussian binomial polynomials G_q(n, r).
  3. Finite Jacobi / Gauss Identity (`gauss_congr`):
     Specializing `q_binom_hom` to q = t^2, n = 2M, u = t^{2M-1}, v = -1 and using
     `q_binom_prod` gives
       ∏_{j=1}^M (1 - t^{2j}) (1 - t^{2j-1})^2 ≡ ∑_{r=0}^{2M} (-1)^{r-M} t^{(r-M)^2} (mod t^{2M+1}).
     Combining with Euler's finite distinct-odd identity
       P_{2M}^+(t) ∏_{j=1}^M (1 - t^{2j-1}) = ∏_{j=M+1}^{2M} (1 - t^{2j}) ≡ 1 (mod t^{2M+1})
     yields
       P_{2M}^+(t) (1 + 2 ∑_{m=1}^M (-1)^m t^{m^2}) ≡ P_{2M}^-(t) (mod t^{2M+1}).
  4. Cancellation & Substitution t = -q (`bala_coeff_square_minus_one`,
     `bala_coeff_non_square_minus_one`, `bala_coeff_one_is_zero`):
     Canceling the unit P_{2M}^+(t) (constant term 1) and the factor 2 gives
       S_M(t) ≡ ∑_{m=1}^M (-1)^{m-1} t^{m^2} (mod t^{2M+1})
     (Nathan Fine's identity). Substituting t = -q and shifting by q yields the exact
     coefficients of Bala's formal power series F(q) for all N ∈ ℕ and all valid
     truncation cutoffs L, U with N ≤ 2L and N ≤ U.
-/

namespace OEISA132411

/-! ### 1. Integer finite sums `sumRange` -/

/-- Sum of `f 0 + f 1 + ... + f (n - 1)`. -/
def sumRange (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k f + f k

theorem sumRange_zero (f : Nat → Int) : sumRange 0 f = 0 := rfl

theorem sumRange_succ (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_congr {n : Nat} {f g : Nat → Int} (h : ∀ i < n, f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_eq_zero {n : Nat} {f : Nat → Int} (h : ∀ i < n, f i = 0) :
    sumRange n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]
    omega

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange_succ, ih]
    omega

theorem sumRange_sub (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i - g i) = sumRange n f - sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange_succ, ih]
    omega

theorem sumRange_neg (n : Nat) (f : Nat → Int) :
    sumRange n (fun i => -f i) = -sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange_succ, ih]
    omega

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange_succ, ih, Int.mul_add]

theorem sumRange_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange_succ, ih, Int.add_mul]

theorem sumRange_succ_front (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [sumRange_succ (k + 1) f, ih, sumRange_succ]
    omega

theorem sumRange_rev (n : Nat) (f : Nat → Int) :
    sumRange n (fun i => f (n - 1 - i)) = sumRange n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumRange_succ_front, sumRange_succ]
    have h0 : k + 1 - 1 - 0 = k := by omega
    rw [h0]
    have hshift :
        sumRange k (fun i => f (k + 1 - 1 - (i + 1))) =
        sumRange k (fun i => f (k - 1 - i)) := by
      apply sumRange_congr
      intro i hi
      congr 1
      omega
    rw [hshift, ih]
    omega

theorem sumRange_single {n k : Nat} (hk : k < n) (c : Int) :
    sumRange n (fun i => if i = k then c else 0) = c := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [sumRange_succ]
    by_cases hkm : m = k
    · subst hkm
      have hzero : sumRange m (fun i => if i = m then c else 0) = 0 := by
        apply sumRange_eq_zero
        intro i hi
        have : i ≠ m := by omega
        simp [this]
      simp [hzero]
    · have hklt : k < m := by omega
      simp [hkm, ih hklt]

theorem sumRange_split (a b : Nat) (f : Nat → Int) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRange]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1, sumRange_succ, sumRange_succ, ih]
    omega

/-- Double sum swap over triangular region `{(i, j) | i + j ≤ n}`:
    `∑_{i=0}^n ∑_{j=0}^{n-i} F i j = ∑_{k=0}^n ∑_{i=0}^k F i (k - i)`. -/
theorem sumRange_triangle_swap (n : Nat) (F : Nat → Nat → Int) :
    sumRange (n + 1) (fun i => sumRange (n + 1 - i) (fun j => F i j)) =
    sumRange (n + 1) (fun k => sumRange (k + 1) (fun i => F i (k - i))) := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    -- LHS: separate last i = m + 1, and in i ≤ m separate last j = m + 1 - i
    rw [sumRange_succ]
    have hlast : m + 1 + 1 - (m + 1) = 1 := by omega
    rw [hlast]
    have h1 :
        sumRange (m + 1) (fun i => sumRange (m + 1 + 1 - i) (fun j => F i j)) =
        sumRange (m + 1) (fun i => sumRange (m + 1 - i) (fun j => F i j) + F i (m + 1 - i)) := by
      apply sumRange_congr
      intro i hi
      have hsub : m + 1 + 1 - i = (m + 1 - i) + 1 := by omega
      rw [hsub, sumRange_succ]
    rw [h1, sumRange_add, ih]
    -- RHS: separate last k = m + 1
    conv => rhs; rw [sumRange_succ]
    have hdiag :
        sumRange (m + 1 + 1) (fun i => F i (m + 1 - i)) =
        sumRange (m + 1) (fun i => F i (m + 1 - i)) + F (m + 1) 0 := by
      rw [sumRange_succ]
      have : m + 1 - (m + 1) = 0 := by omega
      rw [this]
    rw [hdiag]
    simp only [sumRange]
    omega

/-! ### 2. Formal Power Series Ring `FPS := Nat → Int` -/

/-- Formal power series over ℤ, represented by coefficient function `Nat → Int`. -/
abbrev FPS := Nat → Int

def zero : FPS := fun _ => 0
def one : FPS := fun n => if n = 0 then 1 else 0
def add (f g : FPS) : FPS := fun n => f n + g n
def sub (f g : FPS) : FPS := fun n => f n - g n
def neg (f : FPS) : FPS := fun n => -f n
def mono (c : Int) (k : Nat) : FPS := fun n => if n = k then c else 0
def X : FPS := mono 1 1

def mul (f g : FPS) : FPS := fun n =>
  sumRange (n + 1) (fun i => f i * g (n - i))

def pow (f : FPS) : Nat → FPS
  | 0 => one
  | k + 1 => mul (pow f k) f

def sumFPS (n : Nat) (F : Nat → FPS) : FPS :=
  match n with
  | 0 => zero
  | k + 1 => add (sumFPS k F) (F k)

def prodFPS (n : Nat) (F : Nat → FPS) : FPS :=
  match n with
  | 0 => one
  | k + 1 => mul (prodFPS k F) (F k)

/-- Half-open product `∏_{k = lo}^{hi - 1} F k`. -/
def prodRange (lo hi : Nat) (F : Nat → FPS) : FPS :=
  prodFPS (hi - lo) (fun i => F (lo + i))

theorem fps_ext {f g : FPS} (h : ∀ n, f n = g n) : f = g := funext h

-- Ring axioms for `FPS`

theorem add_comm (f g : FPS) : add f g = add g f :=
  fps_ext fun n => Int.add_comm (f n) (g n)

theorem add_assoc (f g h : FPS) : add (add f g) h = add f (add g h) :=
  fps_ext fun n => Int.add_assoc (f n) (g n) (h n)

theorem add_zero (f : FPS) : add f zero = f :=
  fps_ext fun n => Int.add_zero (f n)

theorem zero_add (f : FPS) : add zero f = f :=
  fps_ext fun n => Int.zero_add (f n)

theorem sub_eq_add_neg (f g : FPS) : sub f g = add f (neg g) :=
  fps_ext fun n => by simp [sub, add, neg]; omega

theorem add_neg_cancel (f : FPS) : add f (neg f) = zero :=
  fps_ext fun n => by simp [add, neg, zero]; omega

theorem sub_self (f : FPS) : sub f f = zero :=
  fps_ext fun n => by simp [sub, zero]

theorem neg_neg (f : FPS) : neg (neg f) = f :=
  fps_ext fun n => Int.neg_neg (f n)

theorem neg_add (f g : FPS) : neg (add f g) = add (neg f) (neg g) :=
  fps_ext fun n => by simp [neg, add]; omega

theorem neg_sub (f g : FPS) : neg (sub f g) = sub g f :=
  fps_ext fun n => by simp [neg, sub]; omega

theorem mul_comm (f g : FPS) : mul f g = mul g f := by
  apply fps_ext
  intro n
  simp only [mul]
  rw [← sumRange_rev (n + 1) (fun i => f i * g (n - i))]
  apply sumRange_congr
  intro i hi
  have h1 : n + 1 - 1 - i = n - i := by omega
  have h2 : n - (n - i) = i := by omega
  rw [h1, h2, Int.mul_comm]

theorem mul_assoc (f g h : FPS) : mul (mul f g) h = mul f (mul g h) := by
  apply fps_ext
  intro n
  -- RHS: ∑_{i=0}^n f i * (∑_{j=0}^{n-i} g j * h (n - i - j))
  -- LHS: ∑_{k=0}^n (∑_{i=0}^k f i * g (k - i)) * h (n - k)
  simp only [mul]
  have hL :
      sumRange (n + 1) (fun k => sumRange (k + 1) (fun i => f i * g (k - i)) * h (n - k)) =
      sumRange (n + 1) (fun k => sumRange (k + 1) (fun i => f i * (g (k - i) * h (n - k)))) := by
    apply sumRange_congr
    intro k _
    rw [← sumRange_mul_right]
    apply sumRange_congr
    intro i _
    exact Int.mul_assoc _ _ _
  have hR :
      sumRange (n + 1) (fun i => f i * sumRange (n - i + 1) (fun j => g j * h (n - i - j))) =
      sumRange (n + 1) (fun i => sumRange (n + 1 - i) (fun j => f i * (g j * h (n - (i + j))))) := by
    apply sumRange_congr
    intro i hi
    rw [← sumRange_mul_left]
    have hlen : n - i + 1 = n + 1 - i := by omega
    rw [hlen]
    apply sumRange_congr
    intro j _
    have hsub : n - i - j = n - (i + j) := by omega
    rw [hsub]
  rw [hL, hR]
  rw [sumRange_triangle_swap n (fun i j => f i * (g j * h (n - (i + j))))]
  apply sumRange_congr
  intro k hk
  apply sumRange_congr
  intro i hi
  have : i + (k - i) = k := by omega
  rw [this]

theorem mul_one (f : FPS) : mul f one = f := by
  apply fps_ext
  intro n
  simp only [mul, one]
  have h : sumRange (n + 1) (fun i => f i * (if n - i = 0 then (1 : Int) else 0)) =
           sumRange (n + 1) (fun i => if i = n then f n else 0) := by
    apply sumRange_congr
    intro i hi
    by_cases hin : i = n
    · subst hin; simp
    · have : n - i ≠ 0 := by omega
      simp [hin, this]
  rw [h, sumRange_single (Nat.lt_succ_self n)]

theorem one_mul (f : FPS) : mul one f = f := by
  rw [mul_comm, mul_one]

theorem mul_zero (f : FPS) : mul f zero = zero := by
  apply fps_ext
  intro n
  simp only [mul, zero]
  apply sumRange_eq_zero
  intro i _
  simp

theorem zero_mul (f : FPS) : mul zero f = zero := by
  rw [mul_comm, mul_zero]

theorem mul_add (f g h : FPS) : mul f (add g h) = add (mul f g) (mul f h) := by
  apply fps_ext
  intro n
  simp only [mul, add]
  rw [← sumRange_add]
  apply sumRange_congr
  intro i _
  exact Int.mul_add _ _ _

theorem add_mul (f g h : FPS) : mul (add f g) h = add (mul f h) (mul g h) := by
  rw [mul_comm, mul_add, mul_comm h f, mul_comm h g]

theorem mul_neg (f g : FPS) : mul f (neg g) = neg (mul f g) := by
  apply fps_ext
  intro n
  simp only [mul, neg]
  rw [← sumRange_neg]
  apply sumRange_congr
  intro i _
  exact Int.mul_neg _ _

theorem neg_mul (f g : FPS) : mul (neg f) g = neg (mul f g) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (f g h : FPS) : mul f (sub g h) = sub (mul f g) (mul f h) := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (f g h : FPS) : mul (sub f g) h = sub (mul f h) (mul g h) := by
  rw [mul_comm, mul_sub, mul_comm h f, mul_comm h g]

-- Monomial lemmas

theorem mono_zero_coeff (k : Nat) : mono 0 k = zero := by
  apply fps_ext; intro n; simp [mono, zero]

theorem mono_one_zero : mono 1 0 = one := rfl

theorem mul_mono_apply (c : Int) (k : Nat) (f : FPS) (n : Nat) :
    mul (mono c k) f n = if k ≤ n then c * f (n - k) else 0 := by
  simp only [mul, mono]
  by_cases hkn : k ≤ n
  · simp only [hkn, ↓reduceIte]
    have h : sumRange (n + 1) (fun i => (if i = k then c else 0) * f (n - i)) =
             sumRange (n + 1) (fun i => if i = k then c * f (n - k) else 0) := by
      apply sumRange_congr
      intro i _
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    rw [h, sumRange_single (by omega)]
  · simp only [hkn, ↓reduceIte]
    apply sumRange_eq_zero
    intro i hi
    have hik : i ≠ k := by omega
    simp [hik]

theorem mono_mul_mono (a b : Int) (j k : Nat) :
    mul (mono a j) (mono b k) = mono (a * b) (j + k) := by
  apply fps_ext
  intro n
  rw [mul_mono_apply]
  simp only [mono]
  by_cases hjn : j ≤ n
  · by_cases hEq : n = j + k
    · subst hEq
      have : j + k - j = k := by omega
      simp [hjn, this]
    · have : n - j ≠ k := by omega
      simp [hjn, hEq, this]
  · have hneq : n ≠ j + k := by omega
    simp [hjn, hneq]

theorem mono_add (a b : Int) (k : Nat) :
    add (mono a k) (mono b k) = mono (a + b) k := by
  apply fps_ext; intro n
  by_cases h : n = k <;> simp [add, mono, h]

theorem neg_mono (a : Int) (k : Nat) :
    neg (mono a k) = mono (-a) k := by
  apply fps_ext; intro n
  by_cases h : n = k <;> simp [neg, mono, h]

theorem mul_mono_one_cancel {k : Nat} {f g : FPS}
    (h : mul (mono 1 k) f = mul (mono 1 k) g) : f = g := by
  apply fps_ext
  intro n
  have hn := congrFun h (n + k)
  rw [mul_mono_apply, mul_mono_apply] at hn
  have hk : k ≤ n + k := by omega
  have hsub : n + k - k = n := by omega
  simp [hk, hsub] at hn
  exact hn

theorem mul_neg_one_cancel {f g : FPS} (h : mul (neg one) f = mul (neg one) g) : f = g := by
  rw [neg_mul, neg_mul, one_mul, one_mul] at h
  have := congrArg neg h
  simpa [neg_neg] using this

-- Power lemmas

theorem pow_zero (f : FPS) : pow f 0 = one := rfl
theorem pow_succ (f : FPS) (k : Nat) : pow f (k + 1) = mul (pow f k) f := rfl

theorem pow_one (f : FPS) : pow f 1 = f := by
  simp [pow, one_mul]

theorem pow_add (f : FPS) (a b : Nat) : pow f (a + b) = mul (pow f a) (pow f b) := by
  induction b with
  | zero => simp [pow, mul_one]
  | succ k ih =>
    have h : a + (k + 1) = (a + k) + 1 := by omega
    rw [h, pow_succ, pow_succ, ih, mul_assoc]

theorem pow_mul (f g : FPS) (k : Nat) : pow (mul f g) k = mul (pow f k) (pow g k) := by
  induction k with
  | zero => simp [pow, one_mul]
  | succ m ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    rw [mul_assoc, ← mul_assoc (pow g m) f g, mul_comm (pow g m) f, mul_assoc f (pow g m) g, ← mul_assoc]

def altSign (n : Nat) : Int := if n % 2 = 0 then 1 else -1

theorem altSign_zero : altSign 0 = 1 := rfl
theorem altSign_one : altSign 1 = -1 := rfl

theorem altSign_succ (n : Nat) : altSign (n + 1) = -altSign n := by
  unfold altSign
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1]

theorem altSign_add (a b : Nat) : altSign (a + b) = altSign a * altSign b := by
  induction b with
  | zero => simp [altSign]
  | succ k ih =>
    have h : a + (k + 1) = (a + k) + 1 := by omega
    rw [h, altSign_succ, altSign_succ, ih, Int.mul_neg]

theorem altSign_mul_self (n : Nat) : altSign n * altSign n = 1 := by
  unfold altSign
  split <;> decide

theorem altSign_two_mul (n : Nat) : altSign (2 * n) = 1 := by
  unfold altSign
  have : (2 * n) % 2 = 0 := by omega
  simp [this]

theorem altSign_two_mul_add_one (n : Nat) : altSign (2 * n + 1) = -1 := by
  unfold altSign
  simp

theorem pow_mono_one (k m : Nat) : pow (mono 1 k) m = mono 1 (k * m) := by
  induction m with
  | zero => simp [pow, mono_one_zero]
  | succ r ih =>
    rw [pow_succ, ih, mono_mul_mono]
    have : k * r + k = k * (r + 1) := by
      rw [Nat.mul_succ]
    rw [this]
    simp

theorem pow_mono_neg_one (k m : Nat) : pow (mono (-1) k) m = mono (altSign m) (k * m) := by
  induction m with
  | zero => simp [pow, altSign, mono_one_zero]
  | succ r ih =>
    rw [pow_succ, ih, mono_mul_mono, altSign_succ]
    have h1 : altSign r * (-1) = -altSign r := by omega
    have h2 : k * r + k = k * (r + 1) := by rw [Nat.mul_succ]
    rw [h1, h2]

theorem pow_X (m : Nat) : pow X m = mono 1 m := by
  unfold X
  rw [pow_mono_one, Nat.one_mul]

theorem pow_neg_X (m : Nat) : pow (neg X) m = mono (altSign m) m := by
  have h : neg X = mono (-1) 1 := by simp [X, neg_mono]
  rw [h, pow_mono_neg_one, Nat.one_mul]

-- `sumFPS` and `prodFPS` / `prodRange` helpers

theorem sumFPS_apply (n : Nat) (F : Nat → FPS) (d : Nat) :
    sumFPS n F d = sumRange n (fun i => F i d) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFPS, add, sumRange_succ, ih]

theorem sumFPS_congr {n : Nat} {F G : Nat → FPS} (h : ∀ i < n, F i = G i) :
    sumFPS n F = sumFPS n G := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFPS]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumFPS_add (n : Nat) (F G : Nat → FPS) :
    sumFPS n (fun i => add (F i) (G i)) = add (sumFPS n F) (sumFPS n G) := by
  apply fps_ext; intro d
  simp only [sumFPS_apply, add, sumRange_add]

theorem sumFPS_sub (n : Nat) (F G : Nat → FPS) :
    sumFPS n (fun i => sub (F i) (G i)) = sub (sumFPS n F) (sumFPS n G) := by
  apply fps_ext; intro d
  simp only [sumFPS_apply, sub, sumRange_sub]

theorem sumFPS_neg (n : Nat) (F : Nat → FPS) :
    sumFPS n (fun i => neg (F i)) = neg (sumFPS n F) := by
  apply fps_ext; intro d
  simp only [sumFPS_apply, neg, sumRange_neg]

theorem mul_sumFPS (c : FPS) (n : Nat) (F : Nat → FPS) :
    mul c (sumFPS n F) = sumFPS n (fun i => mul c (F i)) := by
  induction n with
  | zero => simp [sumFPS, mul_zero]
  | succ k ih => simp [sumFPS, mul_add, ih]

theorem sumFPS_mul (n : Nat) (F : Nat → FPS) (c : FPS) :
    mul (sumFPS n F) c = sumFPS n (fun i => mul (F i) c) := by
  rw [mul_comm, mul_sumFPS]
  apply sumFPS_congr
  intro i _; exact mul_comm _ _

theorem sumFPS_succ_front (n : Nat) (F : Nat → FPS) :
    sumFPS (n + 1) F = add (F 0) (sumFPS n (fun i => F (i + 1))) := by
  apply fps_ext; intro d
  simp only [sumFPS_apply, add]
  exact sumRange_succ_front n (fun i => F i d)

theorem sumFPS_split (a b : Nat) (F : Nat → FPS) :
    sumFPS (a + b) F = add (sumFPS a F) (sumFPS b (fun i => F (a + i))) := by
  apply fps_ext; intro d
  simp only [sumFPS_apply, add]
  exact sumRange_split a b (fun i => F i d)

theorem sumFPS_rev (n : Nat) (F : Nat → FPS) :
    sumFPS n (fun i => F (n - 1 - i)) = sumFPS n F := by
  apply fps_ext; intro d
  simp only [sumFPS_apply]
  exact sumRange_rev n (fun i => F i d)

theorem prodFPS_congr {n : Nat} {F G : Nat → FPS} (h : ∀ i < n, F i = G i) :
    prodFPS n F = prodFPS n G := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [prodFPS]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem prodFPS_mul (n : Nat) (F G : Nat → FPS) :
    prodFPS n (fun i => mul (F i) (G i)) = mul (prodFPS n F) (prodFPS n G) := by
  induction n with
  | zero => simp [prodFPS, one_mul]
  | succ k ih =>
    simp only [prodFPS, ih]
    rw [mul_assoc, ← mul_assoc (prodFPS k G) (F k) (G k), mul_comm (prodFPS k G) (F k),
        mul_assoc (F k) (prodFPS k G) (G k), ← mul_assoc]

theorem prodFPS_succ_front (n : Nat) (F : Nat → FPS) :
    prodFPS (n + 1) F = mul (F 0) (prodFPS n (fun i => F (i + 1))) := by
  induction n with
  | zero => simp [prodFPS, one_mul, mul_one]
  | succ k ih =>
    change mul (prodFPS (k + 1) F) (F (k + 1)) = mul (F 0) (mul (prodFPS k (fun i => F (i + 1))) (F (k + 1)))
    rw [ih, mul_assoc]

theorem prodFPS_split (a b : Nat) (F : Nat → FPS) :
    prodFPS (a + b) F = mul (prodFPS a F) (prodFPS b (fun i => F (a + i))) := by
  induction b with
  | zero => simp [prodFPS, mul_one]
  | succ k ih =>
    have h : a + (k + 1) = (a + k) + 1 := by omega
    rw [h, prodFPS, prodFPS, ih, mul_assoc]

theorem prodFPS_rev (n : Nat) (F : Nat → FPS) :
    prodFPS n (fun i => F (n - 1 - i)) = prodFPS n F := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [prodFPS_succ_front, prodFPS]
    have h0 : k + 1 - 1 - 0 = k := by omega
    rw [h0]
    have hshift :
        prodFPS k (fun i => F (k + 1 - 1 - (i + 1))) =
        prodFPS k (fun i => F (k - 1 - i)) := by
      apply prodFPS_congr
      intro i hi; congr 1; omega
    rw [hshift, ih, mul_comm]

theorem prodFPS_const_zero_one {n : Nat} {F : Nat → FPS} (h : ∀ i < n, F i 0 = 1) :
    prodFPS n F 0 = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [prodFPS, mul, sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]
    decide

theorem prodRange_empty {lo hi : Nat} (h : hi ≤ lo) (F : Nat → FPS) :
    prodRange lo hi F = one := by
  unfold prodRange
  have : hi - lo = 0 := by omega
  rw [this]; rfl

theorem prodRange_succ_right {lo hi : Nat} (h : lo ≤ hi) (F : Nat → FPS) :
    prodRange lo (hi + 1) F = mul (prodRange lo hi F) (F hi) := by
  unfold prodRange
  have h1 : hi + 1 - lo = (hi - lo) + 1 := by omega
  have h2 : lo + (hi - lo) = hi := by omega
  rw [h1, prodFPS, h2]

theorem prodRange_split {lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi) (F : Nat → FPS) :
    prodRange lo hi F = mul (prodRange lo mid F) (prodRange mid hi F) := by
  unfold prodRange
  have heq : hi - lo = (mid - lo) + (hi - mid) := by omega
  rw [heq, prodFPS_split]
  congr 1
  apply prodFPS_congr
  intro i _
  congr 1; omega

theorem prodRange_const_zero_one {lo hi : Nat} {F : Nat → FPS}
    (h : ∀ k, lo ≤ k → k < hi → F k 0 = 1) :
    prodRange lo hi F 0 = 1 := by
  unfold prodRange
  apply prodFPS_const_zero_one
  intro i hi'
  exact h (lo + i) (by omega) (by omega)

/-! ### 3. Congruence Modulo `t^D` (`EqMod`) and Unit Cancellation -/

/-- `EqMod D f g` means `f` and `g` agree on all coefficients of degree `< D`. -/
def EqMod (D : Nat) (f g : FPS) : Prop := ∀ n < D, f n = g n

theorem EqMod.refl (D : Nat) (f : FPS) : EqMod D f f := fun _ _ => rfl

theorem EqMod.symm {D : Nat} {f g : FPS} (h : EqMod D f g) : EqMod D g f :=
  fun n hn => (h n hn).symm

theorem EqMod.trans {D : Nat} {f g h : FPS} (h1 : EqMod D f g) (h2 : EqMod D g h) :
    EqMod D f h := fun n hn => (h1 n hn).trans (h2 n hn)

theorem EqMod.of_eq {D : Nat} {f g : FPS} (h : f = g) : EqMod D f g := by
  subst h; exact EqMod.refl D f

theorem EqMod.weaken {D₁ D₂ : Nat} (hD : D₁ ≤ D₂) {f g : FPS} (h : EqMod D₂ f g) :
    EqMod D₁ f g := fun n hn => h n (Nat.lt_of_lt_of_le hn hD)

theorem EqMod.add_congr {D : Nat} {f₁ f₂ g₁ g₂ : FPS}
    (hf : EqMod D f₁ f₂) (hg : EqMod D g₁ g₂) :
    EqMod D (add f₁ g₁) (add f₂ g₂) := fun n hn => by
  simp only [add, hf n hn, hg n hn]

theorem EqMod.sub_congr {D : Nat} {f₁ f₂ g₁ g₂ : FPS}
    (hf : EqMod D f₁ f₂) (hg : EqMod D g₁ g₂) :
    EqMod D (sub f₁ g₁) (sub f₂ g₂) := fun n hn => by
  simp only [sub, hf n hn, hg n hn]

theorem EqMod.neg_congr {D : Nat} {f g : FPS} (h : EqMod D f g) :
    EqMod D (neg f) (neg g) := fun n hn => by
  simp only [neg, h n hn]

theorem EqMod.mul_congr {D : Nat} {f₁ f₂ g₁ g₂ : FPS}
    (hf : EqMod D f₁ f₂) (hg : EqMod D g₁ g₂) :
    EqMod D (mul f₁ g₁) (mul f₂ g₂) := by
  intro n hn
  simp only [mul]
  apply sumRange_congr
  intro i hi
  rw [hf i (by omega), hg (n - i) (by omega)]

theorem EqMod.mono_zero {D k : Nat} (c : Int) (h : D ≤ k) :
    EqMod D (mono c k) zero := by
  intro n hn
  have : n ≠ k := by omega
  simp [mono, zero, this]

theorem EqMod.one_sub_mono {D k : Nat} (c : Int) (h : D ≤ k) :
    EqMod D (sub one (mono c k)) one := by
  intro n hn
  have : n ≠ k := by omega
  simp [sub, one, mono, this]

theorem EqMod.mul_mono_shift {D k : Nat} {f g : FPS} (c : Int) (h : EqMod D f g) :
    EqMod (D + k) (mul (mono c k) f) (mul (mono c k) g) := by
  intro n hn
  rw [mul_mono_apply, mul_mono_apply]
  by_cases hkn : k ≤ n
  · simp only [hkn, ↓reduceIte]
    rw [h (n - k) (by omega)]
  · simp [hkn]

theorem EqMod.sumFPS_congr {D m : Nat} {F G : Nat → FPS}
    (h : ∀ i < m, EqMod D (F i) (G i)) :
    EqMod D (sumFPS m F) (sumFPS m G) := by
  induction m with
  | zero => exact EqMod.refl D zero
  | succ k ih =>
    exact EqMod.add_congr (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem EqMod.prodFPS_one {D m : Nat} {F : Nat → FPS}
    (h : ∀ i < m, EqMod D (F i) one) :
    EqMod D (prodFPS m F) one := by
  induction m with
  | zero => exact EqMod.refl D one
  | succ k ih =>
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    have hmul := EqMod.mul_congr h1 h2
    rw [mul_one] at hmul
    exact hmul

theorem EqMod.prodRange_one {D lo hi : Nat} {F : Nat → FPS}
    (h : ∀ k, lo ≤ k → k < hi → EqMod D (F k) one) :
    EqMod D (prodRange lo hi F) one := by
  unfold prodRange
  apply EqMod.prodFPS_one
  intro i hi'
  exact h (lo + i) (by omega) (by omega)

/-- Cancellation of a unit `u` (with `u 0 = 1`) modulo `t^D`. -/
theorem eqMod_mul_left_cancel {D : Nat} {u f g : FPS}
    (hu : u 0 = 1) (h : EqMod D (mul u f) (mul u g)) : EqMod D f g := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hfg : mul f u n = mul g u n := by
      rw [mul_comm f u, mul_comm g u]
      exact h n hn
    simp only [mul, sumRange_succ] at hfg
    have hsub : n - n = 0 := by omega
    rw [hsub, hu] at hfg
    have hprev :
        sumRange n (fun i => f i * u (n - i)) =
        sumRange n (fun i => g i * u (n - i)) := by
      apply sumRange_congr
      intro i hi
      rw [ih i hi (Nat.lt_trans hi hn)]
    rw [hprev] at hfg
    omega

/-- Exact unit cancellation in `FPS`. -/
theorem eq_of_mul_left_cancel {u f g : FPS}
    (hu : u 0 = 1) (h : mul u f = mul u g) : f = g := by
  apply fps_ext
  intro n
  exact eqMod_mul_left_cancel (D := n + 1) hu (EqMod.of_eq h) n (Nat.lt_succ_self n)

/-- Cancellation of factor 2 modulo `t^D`. -/
theorem eqMod_two_cancel {D : Nat} {f g : FPS}
    (h : EqMod D (add f f) (add g g)) : EqMod D f g := by
  intro n hn
  have h1 := h n hn
  simp only [add] at h1
  omega

/-! ### 4. Substitution `t ↦ -t` (`alt`) -/

/-- The ring endomorphism `f(t) ↦ f(-t)` on `FPS`. -/
def alt (f : FPS) : FPS := fun n => altSign n * f n

theorem alt_zero : alt zero = zero :=
  fps_ext fun n => by simp [alt, zero]

theorem alt_one : alt one = one :=
  fps_ext fun n => by
    by_cases h : n = 0
    · subst h; simp [alt, one, altSign]
    · simp [alt, one, h]

theorem alt_add (f g : FPS) : alt (add f g) = add (alt f) (alt g) :=
  fps_ext fun n => by simp [alt, add, Int.mul_add]

theorem alt_sub (f g : FPS) : alt (sub f g) = sub (alt f) (alt g) :=
  fps_ext fun n => by simp [alt, sub, Int.mul_sub]

theorem alt_mono (c : Int) (k : Nat) : alt (mono c k) = mono (altSign k * c) k := by
  apply fps_ext; intro n
  by_cases h : n = k
  · subst h; simp [alt, mono]
  · simp [alt, mono, h]

theorem alt_mul (f g : FPS) : alt (mul f g) = mul (alt f) (alt g) := by
  apply fps_ext; intro n
  simp only [alt, mul]
  rw [← sumRange_mul_left]
  apply sumRange_congr
  intro i hi
  have hadd : i + (n - i) = n := by omega
  have hsign : altSign n = altSign i * altSign (n - i) := by
    conv => lhs; rw [← hadd]
    exact altSign_add i (n - i)
  rw [hsign]
  have h1 : altSign i * altSign (n - i) * (f i * g (n - i)) =
            (altSign i * f i) * (altSign (n - i) * g (n - i)) := by
    rw [Int.mul_assoc, ← Int.mul_assoc (altSign (n - i)), Int.mul_comm (altSign (n - i)) (f i),
        Int.mul_assoc (f i), ← Int.mul_assoc]
  exact h1

theorem alt_sumFPS (n : Nat) (F : Nat → FPS) :
    alt (sumFPS n F) = sumFPS n (fun i => alt (F i)) := by
  induction n with
  | zero => exact alt_zero
  | succ k ih => simp only [sumFPS, alt_add, ih]

theorem alt_prodFPS (n : Nat) (F : Nat → FPS) :
    alt (prodFPS n F) = prodFPS n (fun i => alt (F i)) := by
  induction n with
  | zero => exact alt_one
  | succ k ih => simp only [prodFPS, alt_mul, ih]

theorem alt_prodRange (lo hi : Nat) (F : Nat → FPS) :
    alt (prodRange lo hi F) = prodRange lo hi (fun k => alt (F k)) :=
  alt_prodFPS (hi - lo) (fun i => F (lo + i))

/-! ### 5. Lemma 1: Finite Euler Telescoping Identity -/

/-- `1 - t^k`. -/
def factorMinus (k : Nat) : FPS := sub one (mono 1 k)

/-- `1 + t^k`. -/
def factorPlus (k : Nat) : FPS := add one (mono 1 k)

theorem factorMinus_zero_coeff {k : Nat} (hk : k ≥ 1) : factorMinus k 0 = 1 := by
  have : (0 : Nat) ≠ k := by omega
  simp [factorMinus, sub, one, mono, this]

theorem factorPlus_zero_coeff {k : Nat} (hk : k ≥ 1) : factorPlus k 0 = 1 := by
  have : (0 : Nat) ≠ k := by omega
  simp [factorPlus, add, one, mono, this]

/-- `P_K^-(t) = ∏_{k=1}^K (1 - t^k)`. -/
def PMinus (K : Nat) : FPS := prodRange 1 (K + 1) factorMinus

/-- `P_K^+(t) = ∏_{k=1}^K (1 + t^k)`. -/
def PPlus (K : Nat) : FPS := prodRange 1 (K + 1) factorPlus

theorem PPlus_zero_coeff (K : Nat) : PPlus K 0 = 1 :=
  prodRange_const_zero_one fun _ hk _ => factorPlus_zero_coeff hk

theorem PMinus_zero_coeff (K : Nat) : PMinus K 0 = 1 :=
  prodRange_const_zero_one fun _ hk _ => factorMinus_zero_coeff hk

/-- `A_K(z) = ∑_{m=0}^K z^m ∏_{k=m+1}^K (1 - t^k)`. -/
def A (K : Nat) (z : FPS) : FPS :=
  sumFPS (K + 1) (fun m => mul (pow z m) (prodRange (m + 1) (K + 1) factorMinus))

theorem A_zero (z : FPS) : A 0 z = one := by
  simp [A, sumFPS, zero_add, pow_zero, prodRange_empty, one_mul]

theorem A_succ (K : Nat) (z : FPS) :
    A (K + 1) z = add (mul (factorMinus (K + 1)) (A K z)) (pow z (K + 1)) := by
  unfold A
  rw [sumFPS]
  congr 1
  · rw [mul_sumFPS]
    apply sumFPS_congr
    intro m hm
    rw [prodRange_succ_right (by omega), mul_comm (factorMinus (K + 1)), mul_assoc]
  · rw [prodRange_empty (by omega), mul_one]

/-- Telescoping identity: `A_K(t) = 1` identically for every `K ≥ 0`. -/
theorem A_at_X (K : Nat) : A K X = one := by
  induction K with
  | zero => exact A_zero X
  | succ k ih =>
    rw [A_succ, ih, mul_one, pow_X]
    unfold factorMinus
    apply fps_ext; intro n
    simp only [add, sub, one, mono]
    omega

/-- Finite q-difference identity: `(1 - z) A_K(z) = A_K(z t) - z^{K+1}`. -/
theorem one_sub_mul_A (K : Nat) (z : FPS) :
    mul (sub one z) (A K z) = sub (A K (mul z X)) (pow z (K + 1)) := by
  induction K with
  | zero =>
    rw [A_zero, A_zero, mul_one, pow_one]
  | succ k ih =>
    rw [A_succ, mul_add, ← mul_assoc, mul_comm (sub one z) (factorMinus (k + 1)), mul_assoc, ih]
    rw [A_succ]
    -- Need: (1 - t^{k+1}) (A_k(zt) - z^{k+1}) + (1 - z) z^{k+1} = (1 - t^{k+1}) A_k(zt) + (zt)^{k+1} - z^{k+2}
    rw [mul_sub, sub_mul, one_mul, pow_mul, pow_X]
    have h1 : mul (factorMinus (k + 1)) (pow z (k + 1)) =
              sub (pow z (k + 1)) (mul (pow z (k + 1)) (mono 1 (k + 1))) := by
      unfold factorMinus
      rw [sub_mul, one_mul, mul_comm (mono 1 (k + 1))]
    rw [h1]
    have h2 : mul z (pow z (k + 1)) = pow z (k + 1 + 1) := by
      rw [mul_comm]; rfl
    rw [h2]
    apply fps_ext; intro n
    simp only [add, sub]
    omega

/-- Iterated congruence: `(∏_{k=1}^r (1 + t^k)) A_K(-t) ≡ A_K(-t^{r+1}) (mod t^{K+1})`. -/
theorem PPlus_prefix_mul_A_negX (K r : Nat) :
    EqMod (K + 1)
      (mul (prodRange 1 (r + 1) factorPlus) (A K (mono (-1) 1)))
      (A K (mono (-1) (r + 1))) := by
  induction r with
  | zero =>
    rw [prodRange_empty (by omega), one_mul]
    exact EqMod.refl _ _
  | succ j ih =>
    rw [prodRange_succ_right (by omega), mul_comm (prodRange 1 (j + 1) factorPlus), mul_assoc]
    have hstep := EqMod.mul_congr (EqMod.refl (K + 1) (factorPlus (j + 1))) ih
    -- Show factorPlus (j + 1) = sub one (mono (-1) (j + 1))
    have hfp : factorPlus (j + 1) = sub one (mono (-1) (j + 1)) := by
      apply fps_ext; intro n
      by_cases h : n = j + 1 <;> simp [factorPlus, sub, add, one, mono, h]
    have hdiff : mul (factorPlus (j + 1)) (A K (mono (-1) (j + 1))) =
        sub (A K (mono (-1) (j + 2))) (pow (mono (-1) (j + 1)) (K + 1)) := by
      rw [hfp, one_sub_mul_A]
      have hmulX : mul (mono (-1) (j + 1)) X = mono (-1) (j + 2) := by
        unfold X; rw [mono_mul_mono]; simp
      rw [hmulX]
    have htail : EqMod (K + 1) (pow (mono (-1) (j + 1)) (K + 1)) zero := by
      rw [pow_mono_neg_one]
      apply EqMod.mono_zero
      have hle : 1 ≤ j + 1 := by omega
      calc K + 1 = 1 * (K + 1) := by omega
           _ ≤ (j + 1) * (K + 1) := Nat.mul_le_mul_right (K + 1) hle
    have hsub : EqMod (K + 1)
        (sub (A K (mono (-1) (j + 2))) (pow (mono (-1) (j + 1)) (K + 1)))
        (A K (mono (-1) (j + 2))) := by
      have h0 := EqMod.sub_congr (EqMod.refl (K + 1) (A K (mono (-1) (j + 2)))) htail
      have hsub0 : sub (A K (mono (-1) (j + 2))) zero = A K (mono (-1) (j + 2)) := by
        apply fps_ext; intro n; simp [sub, zero]
      rw [hsub0] at h0
      exact h0
    exact EqMod.trans hstep (by rw [hdiff]; exact hsub)

/-- Finite Euler congruence: `P_K^+(t) A_K(-t) ≡ P_K^-(t) (mod t^{K+1})`. -/
theorem PPlus_mul_A_negX_eqMod (K : Nat) :
    EqMod (K + 1) (mul (PPlus K) (A K (neg X))) (PMinus K) := by
  have hnegX : neg X = mono (-1) 1 := by simp [X, neg_mono]
  rw [hnegX]
  have h1 := PPlus_prefix_mul_A_negX K K
  -- Show A K (mono (-1) (K + 1)) ≡ PMinus K (mod t^{K+1})
  have h2 : EqMod (K + 1) (A K (mono (-1) (K + 1))) (PMinus K) := by
    unfold A
    rw [sumFPS_succ_front]
    have h0 : mul (pow (mono (-1) (K + 1)) 0) (prodRange (0 + 1) (K + 1) factorMinus) = PMinus K := by
      rw [pow_zero, one_mul]; rfl
    rw [h0]
    have hrest : EqMod (K + 1)
        (sumFPS K (fun i => mul (pow (mono (-1) (K + 1)) (i + 1)) (prodRange (i + 1 + 1) (K + 1) factorMinus)))
        zero := by
      have hzero : zero = sumFPS K (fun _ => zero) := by
        clear h0 h1
        induction K with
        | zero => rfl
        | succ m ih => simp [sumFPS, ← ih, add_zero]
      rw [hzero]
      apply EqMod.sumFPS_congr
      intro i _
      rw [pow_mono_neg_one]
      have hm : EqMod (K + 1) (mono (altSign (i + 1)) ((K + 1) * (i + 1))) zero := by
        apply EqMod.mono_zero
        calc K + 1 = (K + 1) * 1 := by omega
             _ ≤ (K + 1) * (i + 1) := Nat.mul_le_mul_left (K + 1) (by omega)
      have := EqMod.mul_congr hm (EqMod.refl (K + 1) (prodRange (i + 1 + 1) (K + 1) factorMinus))
      simpa [zero_mul] using this
    have := EqMod.add_congr (EqMod.refl (K + 1) (PMinus K)) hrest
    simpa [add_zero] using this
  exact EqMod.trans h1 h2

/-- Odd-index truncated series `S_M(t) = ∑_{n=0}^{M-1} t^{2n+1} ∏_{k=2n+2}^{2M} (1 - t^k)`. -/
def S (M : Nat) : FPS :=
  sumFPS M (fun n => mul (mono 1 (2 * n + 1)) (prodRange (2 * n + 2) (2 * M + 1) factorMinus))

/-- `A_{2M}(t) - A_{2M}(-t) = 2 S_M(t)`. -/
theorem A_X_sub_A_negX (M : Nat) :
    sub (A (2 * M) X) (A (2 * M) (neg X)) = add (S M) (S M) := by
  -- Prove for general K = 2*M by separating even and odd indices
  unfold A S
  rw [← sumFPS_sub, ← sumFPS_add]
  -- Show for any `m` and any `F : Nat → FPS` vanishing at even indices:
  -- `sumFPS (2 * m + 1) F = sumFPS m (fun n => F (2 * n + 1))`
  let F : Nat → FPS := fun m =>
    sub (mul (pow X m) (prodRange (m + 1) (2 * M + 1) factorMinus))
        (mul (pow (neg X) m) (prodRange (m + 1) (2 * M + 1) factorMinus))
  have hF_even : ∀ n, F (2 * n) = zero := by
    intro n
    simp only [F, pow_X, pow_neg_X, altSign_two_mul, sub_self]
  have hF_odd : ∀ n, F (2 * n + 1) =
      add (mul (mono 1 (2 * n + 1)) (prodRange (2 * n + 2) (2 * M + 1) factorMinus))
          (mul (mono 1 (2 * n + 1)) (prodRange (2 * n + 2) (2 * M + 1) factorMinus)) := by
    intro n
    simp only [F, pow_X, pow_neg_X, altSign_two_mul_add_one]
    rw [← sub_mul, ← add_mul]
    congr 1
    apply fps_ext; intro d
    by_cases h : d = 2 * n + 1 <;> simp [sub, add, mono, h]
  change sumFPS (2 * M + 1) F = _
  have hcollapse : ∀ m, sumFPS (2 * m + 1) F = sumFPS m (fun n => F (2 * n + 1)) := by
    intro m
    induction m with
    | zero =>
      simp [sumFPS, zero_add, hF_even 0]
    | succ k ih =>
      have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [h1, sumFPS, sumFPS, ih, sumFPS]
      have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [h2, hF_even (k + 1), add_zero]
  rw [hcollapse M]
  apply sumFPS_congr
  intro n _
  exact hF_odd n

/-- Lemma 1 final form: `P_{2M}^+(t) · (2 S_M(t)) ≡ P_{2M}^+(t) - P_{2M}^-(t) (mod t^{2M+1})`. -/
theorem euler_S_congr (M : Nat) :
    EqMod (2 * M + 1)
      (mul (PPlus (2 * M)) (add (S M) (S M)))
      (sub (PPlus (2 * M)) (PMinus (2 * M))) := by
  rw [← A_X_sub_A_negX M, A_at_X, mul_sub, mul_one]
  exact EqMod.sub_congr (EqMod.refl _ _) (PPlus_mul_A_negX_eqMod (2 * M))

/-! ### 6. Lemma 2: Gaussian Binomial Polynomials and Homogeneous q-Binomial Theorem -/

/-- Triangular number `r * (r - 1) / 2`. -/
def tri (r : Nat) : Nat := r * (r - 1) / 2

theorem tri_zero : tri 0 = 0 := rfl

theorem tri_succ (r : Nat) : tri (r + 1) = tri r + r := by
  unfold tri
  cases r with
  | zero => rfl
  | succ k =>
    have h1 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
      rw [Nat.mul_comm (k + 1 + 1) (k + 1), Nat.mul_comm 2 (k + 1), ← Nat.mul_add]
    simp only [Nat.add_sub_cancel]
    rw [h1, Nat.add_mul_div_left _ _ (by omega)]

/-- Denominator-free Gaussian binomial polynomial `G_q(n, r) ∈ FPS`. -/
def G (q : FPS) : Nat → Nat → FPS
  | _, 0 => one
  | 0, _ + 1 => zero
  | n + 1, r + 1 => add (mul (pow q (r + 1)) (G q n (r + 1))) (G q n r)

theorem G_eq_zero_of_gt (q : FPS) {n r : Nat} (h : n < r) : G q n r = zero := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => omega
    | succ k => rfl
  | succ m ih =>
    cases r with
    | zero => omega
    | succ k =>
      simp only [G]
      rw [ih (by omega), ih (by omega), mul_zero, add_zero]

theorem G_self (q : FPS) (n : Nat) : G q n n = one := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [G]
    rw [G_eq_zero_of_gt q (Nat.lt_succ_self m), mul_zero, zero_add, ih]

/-- Homogeneous finite q-binomial theorem in `FPS`:
    `∏_{j=0}^{n-1} (u + v q^j) = ∑_{r=0}^n G_q(n, r) q^{r(r-1)/2} u^{n-r} v^r`. -/
theorem q_binom_hom (q u v : FPS) (n : Nat) :
    prodFPS n (fun j => add u (mul v (pow q j))) =
    sumFPS (n + 1) (fun r =>
      mul (mul (G q n r) (pow q (tri r))) (mul (pow u (n - r)) (pow v r))) := by
  induction n generalizing v with
  | zero =>
    simp [prodFPS, sumFPS, zero_add, G, tri, pow_zero, one_mul]
  | succ m ih =>
    rw [prodFPS_succ_front]
    simp only [pow_zero, mul_one]
    have hshift :
        prodFPS m (fun i => add u (mul v (pow q (i + 1)))) =
        prodFPS m (fun i => add u (mul (mul v q) (pow q i))) := by
      apply prodFPS_congr
      intro i _
      rw [pow_succ, mul_comm (pow q i) q, ← mul_assoc]
    rw [hshift, ih (mul v q), add_mul]
    -- Expand the two sums: `u * sum` and `v * sum`
    let T1 : Nat → FPS := fun r =>
      mul (mul (mul (pow q r) (G q m r)) (pow q (tri r))) (mul (pow u (m + 1 - r)) (pow v r))
    let T2 : Nat → FPS := fun r =>
      mul (mul (G q m r) (pow q (tri (r + 1)))) (mul (pow u (m - r)) (pow v (r + 1)))
    have hU :
        mul u (sumFPS (m + 1) (fun r =>
          mul (mul (G q m r) (pow q (tri r))) (mul (pow u (m - r)) (pow (mul v q) r)))) =
        sumFPS (m + 1) T1 := by
      rw [mul_sumFPS]
      apply sumFPS_congr
      intro r hr
      simp only [T1]
      rw [pow_mul]
      have hu : mul u (pow u (m - r)) = pow u (m + 1 - r) := by
        have hsub : m + 1 - r = (m - r) + 1 := by omega
        rw [hsub, pow_succ, mul_comm]
      -- Rearrange factors by AC
      have hac :
          mul u (mul (mul (G q m r) (pow q (tri r))) (mul (pow u (m - r)) (mul (pow v r) (pow q r)))) =
          mul (mul (mul (pow q r) (G q m r)) (pow q (tri r))) (mul (mul u (pow u (m - r))) (pow v r)) := by
        have hswap1 :
            mul (pow u (m - r)) (mul (pow v r) (pow q r)) =
            mul (pow q r) (mul (pow u (m - r)) (pow v r)) := by
          rw [mul_comm (pow v r) (pow q r), ← mul_assoc, mul_comm (pow u (m - r)) (pow q r), mul_assoc]
        rw [hswap1]
        have hswap2 :
            mul (mul (G q m r) (pow q (tri r))) (mul (pow q r) (mul (pow u (m - r)) (pow v r))) =
            mul (mul (mul (pow q r) (G q m r)) (pow q (tri r))) (mul (pow u (m - r)) (pow v r)) := by
          rw [← mul_assoc (mul (G q m r) (pow q (tri r))) (pow q r),
              mul_comm (mul (G q m r) (pow q (tri r))) (pow q r),
              ← mul_assoc (pow q r) (G q m r) (pow q (tri r))]
        rw [hswap2]
        rw [mul_comm u, mul_assoc, mul_comm (mul (pow u (m - r)) (pow v r)) u,
            ← mul_assoc u (pow u (m - r)) (pow v r)]
      rw [hac, hu]
    have hV :
        mul v (sumFPS (m + 1) (fun r =>
          mul (mul (G q m r) (pow q (tri r))) (mul (pow u (m - r)) (pow (mul v q) r)))) =
        sumFPS (m + 1) T2 := by
      rw [mul_sumFPS]
      apply sumFPS_congr
      intro r hr
      simp only [T2]
      rw [pow_mul, tri_succ, pow_add]
      have hv : mul v (pow v r) = pow v (r + 1) := by rw [pow_succ, mul_comm]
      calc mul v (mul (mul (G q m r) (pow q (tri r))) (mul (pow u (m - r)) (mul (pow v r) (pow q r))))
          = mul (mul (G q m r) (mul (pow q (tri r)) (pow q r))) (mul (pow u (m - r)) (mul v (pow v r))) := by
              rw [mul_comm v, mul_assoc (mul (G q m r) (pow q (tri r)))]
              rw [mul_assoc (pow u (m - r)) (mul (pow v r) (pow q r)) v]
              rw [mul_comm (mul (pow v r) (pow q r)) v]
              rw [← mul_assoc v (pow v r) (pow q r)]
              rw [mul_comm (mul v (pow v r)) (pow q r)]
              rw [← mul_assoc (pow u (m - r)) (pow q r) (mul v (pow v r))]
              rw [mul_comm (pow u (m - r)) (pow q r)]
              rw [mul_assoc (pow q r) (pow u (m - r)) (mul v (pow v r))]
              rw [← mul_assoc (mul (G q m r) (pow q (tri r))) (pow q r)]
              rw [mul_assoc (G q m r) (pow q (tri r)) (pow q r)]
        _ = mul (mul (G q m r) (mul (pow q (tri r)) (pow q r))) (mul (pow u (m - r)) (pow v (r + 1))) := by
              rw [hv]
    rw [hU, hV]
    -- Combine `sumFPS (m + 1) T1 + sumFPS (m + 1) T2`:
    -- Split `T1` at front (`r = 0`) and `T2` at back (`r = m`)
    rw [sumFPS_succ_front m T1, show sumFPS (m + 1) T2 = add (sumFPS m T2) (T2 m) from rfl]
    -- On RHS, split at front (`r = 0`) and back (`r = m + 1`)
    rw [sumFPS_succ_front (m + 1), show sumFPS (m + 1) (fun i =>
      mul (mul (G q (m + 1) (i + 1)) (pow q (tri (i + 1)))) (mul (pow u (m + 1 - (i + 1))) (pow v (i + 1)))) =
      add (sumFPS m (fun i =>
        mul (mul (G q (m + 1) (i + 1)) (pow q (tri (i + 1)))) (mul (pow u (m + 1 - (i + 1))) (pow v (i + 1)))))
        (mul (mul (G q (m + 1) (m + 1)) (pow q (tri (m + 1)))) (mul (pow u (m + 1 - (m + 1))) (pow v (m + 1)))) from rfl]
    have hfront :
        T1 0 = mul (mul (G q (m + 1) 0) (pow q (tri 0))) (mul (pow u (m + 1 - 0)) (pow v 0)) := by
      simp [T1, G, tri, pow_zero, one_mul]
    have hback :
        T2 m = mul (mul (G q (m + 1) (m + 1)) (pow q (tri (m + 1)))) (mul (pow u (m + 1 - (m + 1))) (pow v (m + 1))) := by
      simp [T2, G_self]
    have hmid :
        add (sumFPS m (fun i => T1 (i + 1))) (sumFPS m T2) =
        sumFPS m (fun i =>
          mul (mul (G q (m + 1) (i + 1)) (pow q (tri (i + 1)))) (mul (pow u (m + 1 - (i + 1))) (pow v (i + 1)))) := by
      rw [← sumFPS_add]
      apply sumFPS_congr
      intro i _
      simp only [T1, T2, G]
      have hsub : m + 1 - (i + 1) = m - i := by omega
      rw [hsub, ← add_mul, ← add_mul]
    rw [hfront, ← hback, ← hmid, add_assoc, add_assoc]

/-- Finite q-Pochhammer symbol `(q; q)_n = ∏_{j=1}^n (1 - q^j)`. -/
def qPoch (q : FPS) (n : Nat) : FPS :=
  prodRange 1 (n + 1) (fun j => sub one (pow q j))

theorem qPoch_zero (q : FPS) : qPoch q 0 = one :=
  prodRange_empty (by omega) _

theorem qPoch_succ (q : FPS) (n : Nat) :
    qPoch q (n + 1) = mul (qPoch q n) (sub one (pow q (n + 1))) :=
  prodRange_succ_right (by omega) _

/-- Denominator-free product formula for Gaussian binomial polynomials:
    `(q; q)_r (q; q)_{n-r} G_q(n, r) = (q; q)_n` for all `r ≤ n`. -/
theorem q_binom_prod (q : FPS) (n r : Nat) (hr : r ≤ n) :
    mul (mul (qPoch q r) (qPoch q (n - r))) (G q n r) = qPoch q n := by
  induction n generalizing r with
  | zero =>
    have : r = 0 := by omega
    subst this
    simp [qPoch_zero, G, one_mul]
  | succ m ih =>
    cases r with
    | zero =>
      simp [qPoch_zero, G, one_mul, mul_one]
    | succ k =>
      by_cases hkm : k = m
      · subst hkm
        simp [G_self, qPoch_zero, mul_one]
      · have hklt : k < m := by omega
        simp only [G]
        rw [mul_add]
        have hsub1 : m + 1 - (k + 1) = m - k := by omega
        have hsub2 : m - k = (m - (k + 1)) + 1 := by omega
        rw [hsub1]
        -- Term 1: (q;q)_{k+1} (q;q)_{m-k} q^{k+1} G(m, k+1) = q^{k+1} (1 - q^{m-k}) (q;q)_m
        have ht1 :
            mul (mul (qPoch q (k + 1)) (qPoch q (m - k))) (mul (pow q (k + 1)) (G q m (k + 1))) =
            mul (mul (pow q (k + 1)) (sub one (pow q (m - k)))) (qPoch q m) := by
          have hqmk : qPoch q (m - k) = mul (qPoch q (m - (k + 1))) (sub one (pow q (m - k))) := by
            conv => lhs; rw [hsub2]
            rw [qPoch_succ]
            have hsub3 : m - (k + 1) + 1 = m - k := by omega
            rw [hsub3]
          rw [hqmk]
          have hih := ih (k + 1) (by omega)
          calc mul (mul (qPoch q (k + 1)) (mul (qPoch q (m - (k + 1))) (sub one (pow q (m - k)))))
                   (mul (pow q (k + 1)) (G q m (k + 1)))
              = mul (mul (pow q (k + 1)) (sub one (pow q (m - k))))
                    (mul (mul (qPoch q (k + 1)) (qPoch q (m - (k + 1)))) (G q m (k + 1))) := by
                  rw [← mul_assoc (qPoch q (k + 1)) (qPoch q (m - (k + 1))) (sub one (pow q (m - k)))]
                  rw [mul_assoc (mul (qPoch q (k + 1)) (qPoch q (m - (k + 1)))) (sub one (pow q (m - k)))]
                  rw [← mul_assoc (sub one (pow q (m - k))) (pow q (k + 1)) (G q m (k + 1))]
                  rw [mul_comm (sub one (pow q (m - k))) (pow q (k + 1))]
                  rw [← mul_assoc (mul (qPoch q (k + 1)) (qPoch q (m - (k + 1)))) (mul (pow q (k + 1)) (sub one (pow q (m - k))))]
                  rw [mul_comm (mul (qPoch q (k + 1)) (qPoch q (m - (k + 1)))) (mul (pow q (k + 1)) (sub one (pow q (m - k))))]
                  rw [mul_assoc]
            _ = mul (mul (pow q (k + 1)) (sub one (pow q (m - k)))) (qPoch q m) := by rw [hih]
        -- Term 2: (q;q)_{k+1} (q;q)_{m-k} G(m, k) = (1 - q^{k+1}) (q;q)_m
        have ht2 :
            mul (mul (qPoch q (k + 1)) (qPoch q (m - k))) (G q m k) =
            mul (sub one (pow q (k + 1))) (qPoch q m) := by
          rw [qPoch_succ]
          have hih := ih k (by omega)
          calc mul (mul (mul (qPoch q k) (sub one (pow q (k + 1)))) (qPoch q (m - k))) (G q m k)
              = mul (sub one (pow q (k + 1))) (mul (mul (qPoch q k) (qPoch q (m - k))) (G q m k)) := by
                  rw [mul_comm (qPoch q k) (sub one (pow q (k + 1)))]
                  rw [mul_assoc (sub one (pow q (k + 1))) (qPoch q k) (qPoch q (m - k))]
                  rw [mul_assoc]
            _ = mul (sub one (pow q (k + 1))) (qPoch q m) := by rw [hih]
        rw [ht1, ht2, ← add_mul, qPoch_succ, mul_comm (qPoch q m)]
        congr 1
        rw [mul_sub, mul_one, ← pow_add]
        have hexp : k + 1 + (m - k) = m + 1 := by omega
        rw [hexp]
        apply fps_ext; intro d
        simp only [add, sub]
        omega

/-! ### 7. Lemma 3: Finite Jacobi / Gauss Identity (Mod `t^{2M+1}`) -/

/-- Absolute difference `|a - b|` in `Nat`. -/
def natDist (a b : Nat) : Nat := if b ≤ a then a - b else b - a

theorem natDist_symm (a b : Nat) : natDist a b = natDist b a := by
  unfold natDist
  by_cases h1 : b ≤ a <;> by_cases h2 : a ≤ b <;> simp [h1, h2] <;> omega

/-- `∏_{k=1}^M (1 - t^{2k-1})`. -/
def prodOdd (M : Nat) : FPS :=
  prodFPS M (fun j => factorMinus (2 * j + 1))

/-- `∏_{j=1}^M (1 - t^{2j}) = (t^2; t^2)_M`. -/
def prodEven (M : Nat) : FPS :=
  prodRange 1 (M + 1) (fun j => factorMinus (2 * j))

theorem prodEven_eq_qPoch (M : Nat) : prodEven M = qPoch (mono 1 2) M := by
  unfold prodEven qPoch prodRange factorMinus
  apply prodFPS_congr
  intro i _
  simp only [pow_mono_one]

theorem prodEven_zero_coeff (M : Nat) : prodEven M 0 = 1 :=
  prodRange_const_zero_one fun _ hk _ => factorMinus_zero_coeff (by omega)

/-- Exact finite Jacobi identity at `z = -1`:
    `(∏_{k=1}^M (1 - t^{2k-1}))^2 = ∑_{r=0}^{2M} (-1)^{|r-M|} t^{(r-M)^2} G_{t^2}(2M, r)`. -/
theorem jacobi_finite_exact (M : Nat) (hM : M ≥ 1) :
    mul (prodOdd M) (prodOdd M) =
    sumFPS (2 * M + 1) (fun r =>
      mul (mono (altSign (natDist r M)) (natDist r M * natDist r M))
          (G (mono 1 2) (2 * M) r)) := by
  -- Apply `q_binom_hom` with q = t^2, u = t^{2M-1}, v = -1, n = 2M
  have hqb := q_binom_hom (mono 1 2) (mono 1 (2 * M - 1)) (mono (-1) 0) (2 * M)
  -- Compute LHS of `hqb`: ∏_{j=0}^{2M-1} (t^{2M-1} - t^{2j})
  have hLHS :
      prodFPS (2 * M) (fun j => add (mono 1 (2 * M - 1)) (mul (mono (-1) 0) (pow (mono 1 2) j))) =
      mul (mono (altSign M) (3 * M * M - 2 * M)) (mul (prodOdd M) (prodOdd M)) := by
    have hsplit : 2 * M = M + M := by omega
    conv => lhs; arg 1; rw [hsplit]
    rw [prodFPS_split]
    -- First half: j = 0..M-1: t^{2M-1} - t^{2j} = (-t^{2j}) * (1 - t^{2(M-j)-1})
    have hfirst :
        prodFPS M (fun j => add (mono 1 (2 * M - 1)) (mul (mono (-1) 0) (pow (mono 1 2) j))) =
        mul (mono (altSign M) (M * (M - 1))) (prodOdd M) := by
      have hfac :
          prodFPS M (fun j => add (mono 1 (2 * M - 1)) (mul (mono (-1) 0) (pow (mono 1 2) j))) =
          prodFPS M (fun j => mul (mono (-1) (2 * j)) (factorMinus (2 * (M - 1 - j) + 1))) := by
        apply prodFPS_congr
        intro j hj
        rw [pow_mono_one, mono_mul_mono]
        unfold factorMinus
        rw [mul_sub, mul_one, mono_mul_mono]
        have h1 : 2 * j + (2 * (M - 1 - j) + 1) = 2 * M - 1 := by omega
        have h2 : (-1 : Int) * 1 = -1 := by decide
        have h3 : (0 : Nat) + 2 * j = 2 * j := by omega
        rw [h1, h2, h3]
        apply fps_ext; intro d
        simp only [add, sub, mono]
        by_cases ha : d = 2 * M - 1 <;> by_cases hb : d = 2 * j <;> simp [ha, hb] <;> omega
      rw [hfac, prodFPS_mul]
      congr 1
      · -- ∏_{j=0}^{M-1} (-t^{2j}) = (-1)^M t^{M(M-1)}
        have hnegpow : ∀ m, prodFPS m (fun j => mono (-1) (2 * j)) = mono (altSign m) (m * (m - 1)) := by
          intro m
          induction m with
          | zero => rfl
          | succ k ih =>
            rw [prodFPS, ih, mono_mul_mono, altSign_succ]
            have hsign : altSign k * (-1) = -altSign k := by omega
            have hexp : k * (k - 1) + 2 * k = (k + 1) * k := by
              cases k with
              | zero => rfl
              | succ p =>
                simp only [Nat.add_sub_cancel]
                rw [Nat.mul_comm (p + 1 + 1) (p + 1), Nat.mul_comm 2 (p + 1), ← Nat.mul_add]
            simp only [Nat.add_sub_cancel]
            rw [hsign, hexp]
        exact hnegpow M
      · exact prodFPS_rev M (fun j => factorMinus (2 * j + 1))
    -- Second half: j = M..2M-1 (index i = 0..M-1): t^{2M-1} - t^{2(M+i)} = t^{2M-1} (1 - t^{2i+1})
    have hsecond :
        prodFPS M (fun i => add (mono 1 (2 * M - 1)) (mul (mono (-1) 0) (pow (mono 1 2) (M + i)))) =
        mul (mono 1 (M * (2 * M - 1))) (prodOdd M) := by
      have hfac :
          prodFPS M (fun i => add (mono 1 (2 * M - 1)) (mul (mono (-1) 0) (pow (mono 1 2) (M + i)))) =
          prodFPS M (fun i => mul (mono 1 (2 * M - 1)) (factorMinus (2 * i + 1))) := by
        apply prodFPS_congr
        intro i _
        rw [pow_mono_one, mono_mul_mono]
        unfold factorMinus
        rw [mul_sub, mul_one, mono_mul_mono]
        have h1 : 2 * M - 1 + (2 * i + 1) = 2 * (M + i) := by omega
        have h2 : (-1 : Int) * 1 = -1 := by decide
        have h3 : (0 : Nat) + 2 * (M + i) = 2 * (M + i) := by omega
        rw [h1, h2, h3]
        apply fps_ext; intro d
        simp only [add, sub, mono]
        by_cases ha : d = 2 * M - 1 <;> by_cases hb : d = 2 * (M + i) <;> simp [ha, hb] <;> omega
      rw [hfac, prodFPS_mul]
      congr 1
      -- ∏_{i=0}^{M-1} t^{2M-1} = t^{M(2M-1)}
      have hconst : ∀ m c, prodFPS m (fun _ => mono 1 c) = mono 1 (m * c) := by
        intro m c
        induction m with
        | zero => simp [prodFPS, mono_one_zero]
        | succ k ih =>
          rw [prodFPS, ih, mono_mul_mono]
          have : k * c + c = (k + 1) * c := by rw [Nat.succ_mul]
          simp [this]
      exact hconst M (2 * M - 1)
    rw [hfirst, hsecond]
    -- Combine monomials: M*(M-1) + M*(2M-1) = 3*M*M - 2*M
    have hdeg : M * (M - 1) + M * (2 * M - 1) = 3 * M * M - 2 * M := by
      cases M with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [h1]
        have h2 : (k + 1) * k + (k + 1) * (2 * k + 1) = (k + 1) * (3 * k + 1) := by
          rw [← Nat.mul_add]; congr 1; omega
        have h3 : 3 * (k + 1) * (k + 1) - 2 * (k + 1) = (k + 1) * (3 * k + 1) := by
          have : 3 * (k + 1) * (k + 1) = (k + 1) * (3 * k + 1) + 2 * (k + 1) := by
            rw [Nat.mul_comm (3 * (k + 1)) (k + 1), Nat.mul_comm 2 (k + 1), ← Nat.mul_add]
            congr 1
          omega
        rw [h2, h3]
    calc mul (mul (mono (altSign M) (M * (M - 1))) (prodOdd M))
             (mul (mono 1 (M * (2 * M - 1))) (prodOdd M))
        = mul (mul (mono (altSign M) (M * (M - 1))) (mono 1 (M * (2 * M - 1))))
              (mul (prodOdd M) (prodOdd M)) := by
            rw [mul_assoc, ← mul_assoc (prodOdd M) (mono 1 (M * (2 * M - 1))) (prodOdd M),
                mul_comm (prodOdd M) (mono 1 (M * (2 * M - 1))),
                mul_assoc (mono 1 (M * (2 * M - 1))) (prodOdd M) (prodOdd M), ← mul_assoc]
      _ = mul (mono (altSign M) (3 * M * M - 2 * M)) (mul (prodOdd M) (prodOdd M)) := by
            rw [mono_mul_mono, Int.mul_one, hdeg]
  -- Compute RHS of `hqb`
  have hRHS :
      sumFPS (2 * M + 1) (fun r =>
        mul (mul (G (mono 1 2) (2 * M) r) (pow (mono 1 2) (tri r)))
            (mul (pow (mono 1 (2 * M - 1)) (2 * M - r)) (pow (mono (-1) 0) r))) =
      mul (mono (altSign M) (3 * M * M - 2 * M))
          (sumFPS (2 * M + 1) (fun r =>
            mul (mono (altSign (natDist r M)) (natDist r M * natDist r M))
                (G (mono 1 2) (2 * M) r))) := by
    rw [mul_sumFPS]
    apply sumFPS_congr
    intro r hr
    rw [pow_mono_one, pow_mono_one, pow_mono_neg_one, Nat.zero_mul]
    rw [mono_mul_mono, Int.one_mul, Nat.add_zero]
    -- Exponent identity: 2 * tri r + (2*M - 1) * (2*M - r) = (3*M*M - 2*M) + natDist r M ^ 2
    have htri2 : 2 * tri r = r * (r - 1) := by
      unfold tri
      have heven : 2 ∣ r * (r - 1) := by
        cases r with
        | zero => exact ⟨0, rfl⟩
        | succ k =>
          simp only [Nat.add_sub_cancel]
          by_cases hk : k % 2 = 0
          · exact ⟨(k + 1) * (k / 2), by
              have h1 : k = 2 * (k / 2) := by omega
              conv => lhs; arg 2; rw [h1]
              rw [Nat.mul_left_comm]⟩
          · exact ⟨((k + 1) / 2) * k, by
              have h1 : k + 1 = 2 * ((k + 1) / 2) := by omega
              conv => lhs; arg 1; rw [h1]
              rw [Nat.mul_assoc]⟩
      exact Nat.mul_div_cancel' heven
    have hexp :
        2 * tri r + (2 * M - 1) * (2 * M - r) =
        (3 * M * M - 2 * M) + natDist r M * natDist r M := by
      rw [htri2]
      have hM2 : 2 * M ≤ 3 * M * M := by
        cases M with
        | zero => omega
        | succ k =>
          have : 3 * (k + 1) * (k + 1) = 3 * (k + 1) * k + 3 * (k + 1) := by rw [Nat.mul_succ]
          omega
      have hrM : r ≤ 2 * M := by omega
      -- Eliminate all subtractions by adding `2 * M` to both sides!
      -- LHS + 2*M = (r*(r-1) + r) + ((2*M - 1)*(2*M - r) + (2*M - r)) = r*r + 2*M*(2*M - r)
      have hLHS_add : r * (r - 1) + (2 * M - 1) * (2 * M - r) + 2 * M =
                      r * r + (2 * M) * (2 * M - r) := by
        have h1 : r * (r - 1) + r = r * r := by
          cases r with
          | zero => rfl
          | succ k => simp only [Nat.add_sub_cancel]; rw [Nat.mul_succ]
        have h2 : (2 * M - 1) * (2 * M - r) + (2 * M - r) = (2 * M) * (2 * M - r) := by
          have hM1 : 2 * M = (2 * M - 1) + 1 := by omega
          conv => rhs; arg 1; rw [hM1]
          rw [Nat.succ_mul (2 * M - 1) (2 * M - r)]
        have h3 : r + (2 * M - r) = 2 * M := by omega
        omega
      have hRHS_add : (3 * M * M - 2 * M) + natDist r M * natDist r M + 2 * M =
                      3 * M * M + natDist r M * natDist r M := by omega
      -- Pure Nat polynomial identity: r*r + 2*M*(2*M - r) = 3*M*M + natDist r M ^ 2
      have hMain : r * r + (2 * M) * (2 * M - r) = 3 * M * M + natDist r M * natDist r M := by
        unfold natDist
        by_cases hle : M ≤ r
        · simp only [hle, ↓reduceIte]
          -- Let d = r - M, e = 2 * M - r; then M = d + e and r = 2*d + e
          let d := r - M
          let e := 2 * M - r
          have hMde : M = d + e := by omega
          have hrde : r = 2 * d + e := by omega
          change r * r + (2 * M) * e = 3 * M * M + d * d
          rw [hMde, hrde]
          -- Expand (2d+e)^2 + 2(d+e)e = 3(d+e)^2 + d^2 in Nat
          have ha : (2 * d + e) * (2 * d + e) = 4 * (d * d) + 4 * (d * e) + e * e := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
            have : (2 * d) * (2 * d) = 4 * (d * d) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm d 2 d, ← Nat.mul_assoc]
            have : (2 * d) * e = 2 * (d * e) := Nat.mul_assoc 2 d e
            have : e * (2 * d) = 2 * (d * e) := by rw [Nat.mul_comm e (2 * d), Nat.mul_assoc]
            omega
          have hb : (2 * (d + e)) * e = 2 * (d * e) + 2 * (e * e) := by
            rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc 2 d e, Nat.mul_assoc 2 e e]
          have hc : 3 * (d + e) * (d + e) = 3 * (d * d) + 6 * (d * e) + 3 * (e * e) := by
            rw [Nat.mul_assoc 3 (d + e) (d + e), Nat.add_mul, Nat.mul_add d d e, Nat.mul_add e d e,
                Nat.mul_comm e d, Nat.mul_add 3, Nat.mul_add 3, Nat.mul_add 3]
            omega
          omega
        · simp only [hle, ↓reduceIte]
          -- Let d = M - r; then M = r + d and 2*M - r = r + 2*d
          let d := M - r
          have hMrd : M = r + d := by omega
          have h2Mr : 2 * M - r = r + 2 * d := by omega
          change r * r + (2 * M) * (2 * M - r) = 3 * M * M + d * d
          rw [h2Mr, hMrd]
          have ha : (2 * (r + d)) * (r + 2 * d) = 2 * (r * r) + 6 * (r * d) + 4 * (d * d) := by
            rw [Nat.mul_add 2 r d, Nat.add_mul, Nat.mul_add, Nat.mul_add]
            have : (2 * r) * r = 2 * (r * r) := Nat.mul_assoc 2 r r
            have : (2 * r) * (2 * d) = 4 * (r * d) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm r 2 d, ← Nat.mul_assoc]
            have : (2 * d) * r = 2 * (r * d) := by rw [Nat.mul_assoc, Nat.mul_comm d r]
            have : (2 * d) * (2 * d) = 4 * (d * d) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm d 2 d, ← Nat.mul_assoc]
            omega
          have hb : 3 * (r + d) * (r + d) = 3 * (r * r) + 6 * (r * d) + 3 * (d * d) := by
            rw [Nat.mul_assoc 3 (r + d) (r + d), Nat.add_mul, Nat.mul_add r r d, Nat.mul_add d r d,
                Nat.mul_comm d r, Nat.mul_add 3, Nat.mul_add 3, Nat.mul_add 3]
            omega
          omega
      omega
    -- Sign identity: altSign M * altSign (natDist r M) = altSign r
    have hsign : altSign M * altSign (natDist r M) = altSign r := by
      unfold natDist
      by_cases hle : M ≤ r
      · simp only [hle, ↓reduceIte]
        rw [← altSign_add]
        have : M + (r - M) = r := by omega
        rw [this]
      · simp only [hle, ↓reduceIte]
        have h1 : r + (M - r) = M := by omega
        have h2 : altSign M = altSign r * altSign (M - r) := by
          conv => lhs; rw [← h1]
          exact altSign_add r (M - r)
        rw [h2, Int.mul_assoc, altSign_mul_self, Int.mul_one]
    -- Rearrange RHS = LHS
    rw [← mul_assoc (mono (altSign M) _), mono_mul_mono, hsign, ← hexp]
    rw [mul_assoc (G (mono 1 2) (2 * M) r), mono_mul_mono, Int.one_mul,
        mul_comm (G (mono 1 2) (2 * M) r)]
  -- Combine `hLHS`, `hqb`, `hRHS` and cancel `mono (altSign M) (3*M*M - 2*M)`
  rw [hLHS, hRHS] at hqb
  -- Cancel `mono (altSign M) k` by multiplying by `mono (altSign M) 0` and canceling `mono 1 k`
  have hqb2 := congrArg (mul (mono (altSign M) 0)) hqb
  conv at hqb2 => lhs; rw [← mul_assoc, mono_mul_mono, altSign_mul_self, Nat.zero_add]
  conv at hqb2 => rhs; rw [← mul_assoc, mono_mul_mono, altSign_mul_self, Nat.zero_add]
  exact mul_mono_one_cancel hqb2

/-- Product factorization of `(t^2; t^2)_M G_{t^2}(2M, r)` without denominators. -/
theorem prodEven_mul_G (M r : Nat) (hr : r ≤ 2 * M) :
    mul (prodEven M) (G (mono 1 2) (2 * M) r) =
    mul (prodRange (M - natDist r M + 1) (M + 1) (fun j => factorMinus (2 * j)))
        (prodRange (M + natDist r M + 1) (2 * M + 1) (fun j => factorMinus (2 * j))) := by
  let q := mono 1 2
  let k := natDist r M
  have hk : k ≤ M := by
    simp only [k, natDist]
    by_cases h : M ≤ r <;> simp [h] <;> omega
  have hprod := q_binom_prod q (2 * M) r hr
  -- Note {r, 2M - r} = {M - k, M + k}
  have hpair : mul (qPoch q r) (qPoch q (2 * M - r)) =
               mul (qPoch q (M - k)) (qPoch q (M + k)) := by
    simp only [k, natDist]
    by_cases h : M ≤ r
    · simp only [h, ↓reduceIte]
      have h1 : M - (r - M) = 2 * M - r := by omega
      have h2 : M + (r - M) = r := by omega
      rw [h1, h2, mul_comm]
    · simp only [h, ↓reduceIte]
      have h1 : M - (M - r) = r := by omega
      have h2 : M + (M - r) = 2 * M - r := by omega
      rw [h1, h2]
  rw [hpair] at hprod
  -- Rewrite qPoch factors using `prodRange_split`
  have hF : (fun j => sub one (pow q j)) = (fun j => factorMinus (2 * j)) := by
    funext j; simp [q, factorMinus, pow_mono_one]
  have hsplit1 :
      qPoch q M = mul (qPoch q (M - k))
        (prodRange (M - k + 1) (M + 1) (fun j => factorMinus (2 * j))) := by
    unfold qPoch; rw [hF]
    exact prodRange_split (by omega) (by omega) _
  have hsplit2 :
      qPoch q (2 * M) = mul (qPoch q (M + k))
        (prodRange (M + k + 1) (2 * M + 1) (fun j => factorMinus (2 * j))) := by
    unfold qPoch; rw [hF]
    exact prodRange_split (by omega) (by omega) _
  -- Multiply both sides of the target by `u = qPoch q (M - k) * qPoch q (M + k)` (constant term 1)
  have hu : mul (qPoch q (M - k)) (qPoch q (M + k)) 0 = 1 := by
    have h1 : qPoch q (M - k) 0 = 1 := by
      unfold qPoch; rw [hF]
      exact prodRange_const_zero_one fun _ hj _ => factorMinus_zero_coeff (by omega)
    have h2 : qPoch q (M + k) 0 = 1 := by
      unfold qPoch; rw [hF]
      exact prodRange_const_zero_one fun _ hj _ => factorMinus_zero_coeff (by omega)
    simp [mul, sumRange, h1, h2]
  apply eq_of_mul_left_cancel hu
  rw [prodEven_eq_qPoch]
  -- LHS = (qPoch (M-k) * qPoch (M+k)) * (qPoch M * G) = qPoch M * (qPoch (M-k) * qPoch (M+k) * G) = qPoch M * qPoch (2M)
  have hL :
      mul (mul (qPoch q (M - k)) (qPoch q (M + k))) (mul (qPoch q M) (G q (2 * M) r)) =
      mul (qPoch q M) (qPoch q (2 * M)) := by
    rw [← mul_assoc, mul_comm (mul (qPoch q (M - k)) (qPoch q (M + k))) (qPoch q M),
        mul_assoc, hprod]
  rw [hL, hsplit1, hsplit2]
  -- Now both sides are product of the same 4 factors
  rw [mul_assoc, ← mul_assoc (prodRange (M - k + 1) (M + 1) _) (qPoch q (M + k)),
      mul_comm (prodRange (M - k + 1) (M + 1) _) (qPoch q (M + k)),
      mul_assoc (qPoch q (M + k)), ← mul_assoc]

/-- `sqSum M = ∑_{m=1}^M (-1)^m t^{m^2}`. -/
def sqSum (M : Nat) : FPS :=
  sumFPS M (fun m => mono (altSign (m + 1)) ((m + 1) * (m + 1)))

/-- `gaussSum M = ∑_{r=0}^{2M} (-1)^{|r-M|} t^{(r-M)^2}`. -/
def gaussSum (M : Nat) : FPS :=
  sumFPS (2 * M + 1) (fun r => mono (altSign (natDist r M)) (natDist r M * natDist r M))

theorem gaussSum_eq (M : Nat) :
    gaussSum M = add one (add (sqSum M) (sqSum M)) := by
  unfold gaussSum sqSum
  have hsp : 2 * M + 1 = M + (M + 1) := by omega
  rw [hsp, sumFPS_split]
  -- First half: r = 0..M-1 has natDist r M = M - r; reverse it to get sqSum M
  have hleft :
      sumFPS M (fun r => mono (altSign (natDist r M)) (natDist r M * natDist r M)) =
      sumFPS M (fun m => mono (altSign (m + 1)) ((m + 1) * (m + 1))) := by
    rw [← sumFPS_rev M (fun m => mono (altSign (m + 1)) ((m + 1) * (m + 1)))]
    apply sumFPS_congr
    intro r hr
    have hd : natDist r M = M - 1 - r + 1 := by
      unfold natDist
      have hlt : ¬ (M ≤ r) := by omega
      simp [hlt]; omega
    rw [hd]
  -- Second half: r = M..2M -> i = 0..M; peel i = 0 (which is `one`)
  rw [sumFPS_succ_front]
  have hmid : mono (altSign (natDist (M + 0) M)) (natDist (M + 0) M * natDist (M + 0) M) = one := by
    have : natDist (M + 0) M = 0 := by unfold natDist; simp
    rw [this]; rfl
  have hright :
      sumFPS M (fun i => mono (altSign (natDist (M + (i + 1)) M))
                              (natDist (M + (i + 1)) M * natDist (M + (i + 1)) M)) =
      sumFPS M (fun m => mono (altSign (m + 1)) ((m + 1) * (m + 1))) := by
    apply sumFPS_congr
    intro i _
    have hd : natDist (M + (i + 1)) M = i + 1 := by
      unfold natDist
      have hle : M ≤ M + (i + 1) := by omega
      simp [hle]
    rw [hd]
  rw [hleft, hmid, hright, ← add_assoc, add_comm _ one, add_assoc]

/-- Finite Jacobi congruence:
    `∏_{j=1}^M (1 - t^{2j}) (1 - t^{2j-1})^2 ≡ gaussSum M (mod t^{2M+1})`. -/
theorem jacobi_congr (M : Nat) (hM : M ≥ 1) :
    EqMod (2 * M + 1)
      (mul (prodEven M) (mul (prodOdd M) (prodOdd M)))
      (gaussSum M) := by
  rw [jacobi_finite_exact M hM, mul_sumFPS]
  unfold gaussSum
  apply EqMod.sumFPS_congr
  intro r hr
  have hrle : r ≤ 2 * M := by omega
  let k := natDist r M
  have hk : k ≤ M := by
    simp only [k, natDist]
    by_cases h : M ≤ r <;> simp [h] <;> omega
  -- Swap `prodEven M` past the monomial
  rw [← mul_assoc, mul_comm (prodEven M) (mono (altSign k) (k * k)), mul_assoc]
  rw [prodEven_mul_G M r hrle]
  -- Both tail products are ≡ 1 (mod t^{2(M - k + 1)})
  have h1 : EqMod (2 * (M - k + 1))
      (prodRange (M - k + 1) (M + 1) (fun j => factorMinus (2 * j))) one := by
    apply EqMod.prodRange_one
    intro j hj _
    exact EqMod.one_sub_mono 1 (by omega)
  have h2 : EqMod (2 * (M - k + 1))
      (prodRange (M + k + 1) (2 * M + 1) (fun j => factorMinus (2 * j))) one := by
    apply EqMod.prodRange_one
    intro j hj _
    exact EqMod.one_sub_mono 1 (by omega)
  have h12 : EqMod (2 * (M - k + 1))
      (mul (prodRange (M - k + 1) (M + 1) (fun j => factorMinus (2 * j)))
           (prodRange (M + k + 1) (2 * M + 1) (fun j => factorMinus (2 * j)))) one := by
    have := EqMod.mul_congr h1 h2
    simpa [mul_one] using this
  have hshift := EqMod.mul_mono_shift (altSign k) (k := k * k) h12
  rw [mul_one] at hshift
  -- Key degree inequality: `2 * (M - k + 1) + k * k ≥ 2 * M + 1`
  have hdeg : 2 * M + 1 ≤ 2 * (M - k + 1) + k * k := by
    cases k with
    | zero => omega
    | succ p =>
      have hp : (p + 1) * (p + 1) = p * p + 2 * p + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      have hge : p * p ≥ 0 := Nat.zero_le _
      omega
  exact EqMod.weaken hdeg hshift

/-! ### 8. Lemma 4: Euler Distinct-Odd Finite Identity & Gauss Congruence -/

/-- `P_{2M}^-(t) = (∏_{j=1}^M (1 - t^{2j-1})) · (∏_{j=1}^M (1 - t^{2j}))`. -/
theorem PMinus_two_mul_eq (M : Nat) :
    PMinus (2 * M) = mul (prodOdd M) (prodEven M) := by
  induction M with
  | zero => simp [PMinus, prodOdd, prodEven, prodRange_empty, prodFPS, one_mul]
  | succ k ih =>
    unfold PMinus
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h1, prodRange_succ_right (by omega), prodRange_succ_right (by omega)]
    change mul (mul (PMinus (2 * k)) (factorMinus (2 * k + 1))) (factorMinus (2 * k + 2)) = _
    rw [ih]
    conv => rhs; unfold prodOdd prodEven; rw [prodFPS, prodRange_succ_right (by omega)]
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2]
    unfold prodOdd prodEven
    -- Reassociate 4 factors
    rw [mul_assoc (prodFPS k _) (prodRange 1 (k + 1) _) (factorMinus (2 * k + 1)),
        mul_comm (prodRange 1 (k + 1) _) (factorMinus (2 * k + 1)),
        ← mul_assoc (prodFPS k _) (factorMinus (2 * k + 1)) (prodRange 1 (k + 1) _),
        mul_assoc]

/-- `(1 + t^k)(1 - t^k) = 1 - t^{2k}`. -/
theorem factorPlus_mul_factorMinus (k : Nat) :
    mul (factorPlus k) (factorMinus k) = factorMinus (2 * k) := by
  unfold factorPlus factorMinus
  rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, mono_mul_mono, Int.one_mul]
  have h2k : k + k = 2 * k := by omega
  rw [h2k]
  apply fps_ext; intro n
  simp only [add, sub]
  omega

/-- `P_K^+(t) · P_K^-(t) = ∏_{k=1}^K (1 - t^{2k})`. -/
theorem PPlus_mul_PMinus (K : Nat) :
    mul (PPlus K) (PMinus K) = prodEven K := by
  unfold PPlus PMinus prodEven prodRange
  rw [← prodFPS_mul]
  apply prodFPS_congr
  intro i _
  exact factorPlus_mul_factorMinus (1 + i)

/-- Euler's finite distinct-odd identity:
    `P_{2M}^+(t) · ∏_{j=1}^M (1 - t^{2j-1}) = ∏_{j=M+1}^{2M} (1 - t^{2j})`. -/
theorem euler_distinct_odd_finite (M : Nat) :
    mul (PPlus (2 * M)) (prodOdd M) =
    prodRange (M + 1) (2 * M + 1) (fun j => factorMinus (2 * j)) := by
  apply eq_of_mul_left_cancel (prodEven_zero_coeff M)
  have hL :
      mul (prodEven M) (mul (PPlus (2 * M)) (prodOdd M)) =
      mul (PPlus (2 * M)) (PMinus (2 * M)) := by
    rw [PMinus_two_mul_eq, ← mul_assoc, mul_comm (prodEven M) (PPlus (2 * M)),
        mul_assoc, mul_comm (prodEven M) (prodOdd M)]
  rw [hL, PPlus_mul_PMinus]
  unfold prodEven
  exact prodRange_split (by omega) (by omega) _

/-- Finite Gauss congruence:
    `P_{2M}^+(t) · gaussSum M ≡ P_{2M}^-(t) (mod t^{2M+1})`. -/
theorem gauss_congr (M : Nat) (hM : M ≥ 1) :
    EqMod (2 * M + 1)
      (mul (PPlus (2 * M)) (gaussSum M))
      (PMinus (2 * M)) := by
  have h1 := EqMod.mul_congr (EqMod.refl (2 * M + 1) (PPlus (2 * M))) (jacobi_congr M hM)
  have h2 :
      mul (PPlus (2 * M)) (mul (prodEven M) (mul (prodOdd M) (prodOdd M))) =
      mul (mul (PPlus (2 * M)) (prodOdd M)) (PMinus (2 * M)) := by
    rw [PMinus_two_mul_eq, mul_comm (prodEven M) (mul (prodOdd M) (prodOdd M)),
        mul_assoc (prodOdd M) (prodOdd M) (prodEven M), ← mul_assoc]
  rw [h2, euler_distinct_odd_finite] at h1
  have htail : EqMod (2 * M + 1)
      (prodRange (M + 1) (2 * M + 1) (fun j => factorMinus (2 * j))) one := by
    apply EqMod.prodRange_one
    intro j hj _
    exact EqMod.one_sub_mono 1 (by omega)
  have h3 := EqMod.mul_congr htail (EqMod.refl (2 * M + 1) (PMinus (2 * M)))
  rw [one_mul] at h3
  exact EqMod.trans (EqMod.symm h1) h3

/-! ### 9. Nathan Fine's Theorem in `FPS` (`fine_congr`) -/

/-- Fine's identity modulo `t^{2M+1}`:
    `S_M(t) ≡ ∑_{m=1}^M (-1)^{m-1} t^{m^2} (mod t^{2M+1})`. -/
theorem fine_congr (M : Nat) (hM : M ≥ 1) :
    EqMod (2 * M + 1) (S M) (neg (sqSum M)) := by
  have h1 := euler_S_congr M
  have h2 := gauss_congr M hM
  -- P^+ - P^- ≡ P^+ - P^+ · (1 + 2 sqSum) = P^+ · (-(sqSum) + -(sqSum))
  have h3 : EqMod (2 * M + 1)
      (sub (PPlus (2 * M)) (PMinus (2 * M)))
      (sub (PPlus (2 * M)) (mul (PPlus (2 * M)) (gaussSum M))) :=
    EqMod.sub_congr (EqMod.refl _ _) (EqMod.symm h2)
  have h4 :
      sub (PPlus (2 * M)) (mul (PPlus (2 * M)) (gaussSum M)) =
      mul (PPlus (2 * M)) (add (neg (sqSum M)) (neg (sqSum M))) := by
    rw [gaussSum_eq, mul_add, mul_one, mul_add, mul_add, mul_neg]
    apply fps_ext; intro n
    simp only [sub, add, neg]
    omega
  rw [h4] at h3
  have h5 := EqMod.trans h1 h3
  have h6 := eqMod_mul_left_cancel (PPlus_zero_coeff (2 * M)) h5
  exact eqMod_two_cancel h6

/-- Evaluating `neg (sqSum M)` at a positive perfect square `m^2` (with `m ≤ M`). -/
theorem neg_sqSum_square {M m : Nat} (hm1 : m ≥ 1) (hmM : m ≤ M) :
    neg (sqSum M) (m * m) = altSign (m - 1) := by
  unfold sqSum neg
  rw [sumFPS_apply]
  have h :
      sumRange M (fun i => mono (altSign (i + 1)) ((i + 1) * (i + 1)) (m * m)) =
      sumRange M (fun i => if i = m - 1 then altSign m else 0) := by
    apply sumRange_congr
    intro i _
    simp only [mono]
    by_cases him : i = m - 1
    · subst him
      have h1 : m - 1 + 1 = m := by omega
      simp [h1]
    · have hneq : m * m ≠ (i + 1) * (i + 1) := by
        intro heq
        have hlt : i + 1 < m ∨ m < i + 1 := by omega
        rcases hlt with h1 | h1
        · have : (i + 1) * (i + 1) < m * m := Nat.mul_lt_mul'' h1 h1
          omega
        · have : m * m < (i + 1) * (i + 1) := Nat.mul_lt_mul'' h1 h1
          omega
      simp [him, hneq]
  rw [h, sumRange_single (by omega)]
  have hm : m = (m - 1) + 1 := by omega
  conv => lhs; rw [hm]
  rw [altSign_succ, Int.neg_neg]

/-- Evaluating `neg (sqSum M)` at any `N` that is not a positive perfect square. -/
theorem neg_sqSum_non_square {M N : Nat} (hN : ∀ m : Nat, m ≥ 1 → N ≠ m * m) :
    neg (sqSum M) N = 0 := by
  unfold sqSum neg
  rw [sumFPS_apply]
  have h : sumRange M (fun i => mono (altSign (i + 1)) ((i + 1) * (i + 1)) N) = 0 := by
    apply sumRange_eq_zero
    intro i _
    have hneq : N ≠ (i + 1) * (i + 1) := hN (i + 1) (by omega)
    simp [mono, hneq]
  rw [h]; rfl

/-! ### 10. Main Theorem: Peter Bala's OEIS A132411 Sparse q-Series Identity -/

/-- Factor `1 - (-q)^k` in `ℤ[[q]]`. -/
def balaFactor (k : Nat) : FPS := sub one (mono (altSign k) k)

theorem alt_factorMinus (k : Nat) : alt (factorMinus k) = balaFactor k := by
  unfold factorMinus balaFactor
  rw [alt_sub, alt_one, alt_mono, Int.mul_one]

/-- Truncated Bala q-series:
    `F_{L, U}(q) = ∑_{n=0}^{L} q^{2n} ∏_{k=2n+2}^{U} (1 - (-q)^k)`. -/
def balaSeries (L U : Nat) : FPS :=
  sumFPS (L + 1) (fun n => mul (mono 1 (2 * n)) (prodRange (2 * n + 2) (U + 1) balaFactor))

/-- Truncation stabilization: for any `N`, the coefficient `[q^N] F_{L, U}(q)` is
    independent of the cutoffs `L, U` once `N ≤ 2 * L` and `N ≤ U`. -/
theorem balaSeries_eq_of_cutoffs {N L U : Nat} (hL : N ≤ 2 * L) (hU : N ≤ U) :
    balaSeries L U N = balaSeries N (2 * (N + 1)) N := by
  -- Step 1: Extend/shrink U to `2 * (N + 1)` at degree `N`
  have hU_step : ∀ L' U', N ≤ U' → balaSeries L' U' N = balaSeries L' (2 * (N + 1)) N := by
    intro L' U' hU'
    have hEq : EqMod (N + 1) (balaSeries L' U') (balaSeries L' (2 * (N + 1))) := by
      unfold balaSeries
      apply EqMod.sumFPS_congr
      intro n _
      apply EqMod.mul_congr (EqMod.refl _ _)
      -- Compare `prodRange (2n+2) (U'+1)` and `prodRange (2n+2) (2*(N+1)+1)` mod `q^{N+1}`
      have htail : ∀ A, N + 1 ≤ A →
          EqMod (N + 1) (prodRange (2 * n + 2) A balaFactor)
                        (prodRange (2 * n + 2) (N + 1) balaFactor) := by
        intro A hA
        by_cases hle : 2 * n + 2 ≤ N + 1
        · rw [prodRange_split hle hA]
          have htr : EqMod (N + 1) (prodRange (N + 1) A balaFactor) one := by
            apply EqMod.prodRange_one
            intro k hk _
            exact EqMod.one_sub_mono (altSign k) hk
          have := EqMod.mul_congr (EqMod.refl (N + 1) (prodRange (2 * n + 2) (N + 1) balaFactor)) htr
          simpa [mul_one] using this
        · conv => rhs; rw [prodRange_empty (by omega)]
          apply EqMod.prodRange_one
          intro k hk _
          exact EqMod.one_sub_mono (altSign k) (by omega)
      exact EqMod.trans (htail (U' + 1) (by omega)) (EqMod.symm (htail (2 * (N + 1) + 1) (by omega)))
    exact hEq N (Nat.lt_succ_self N)
  rw [hU_step L U hU]
  -- Step 2: Any outer term with `2 * n > N` vanishes at degree `N`
  have hL_step : ∀ A B, N ≤ 2 * A → A ≤ B →
      balaSeries A (2 * (N + 1)) N = balaSeries B (2 * (N + 1)) N := by
    intro A B hA hAB
    have hsplit : B + 1 = (A + 1) + (B - A) := by omega
    unfold balaSeries
    conv => rhs; rw [hsplit, sumFPS_split]
    simp only [add]
    have hrest :
        sumFPS (B - A) (fun i =>
          mul (mono 1 (2 * (A + 1 + i))) (prodRange (2 * (A + 1 + i) + 2) (2 * (N + 1) + 1) balaFactor)) N = 0 := by
      rw [sumFPS_apply]
      apply sumRange_eq_zero
      intro i _
      rw [mul_mono_apply]
      have hgt : ¬ (2 * (A + 1 + i) ≤ N) := by omega
      simp [hgt]
    rw [hrest, Int.add_zero]
  by_cases hLN : L ≤ N
  · exact hL_step L N hL hLN
  · exact (hL_step N L (by omega) (by omega)).symm

/-- Bridge between Bala's series in `q` and Fine's series `S_M(t)` under `t = -q`:
    `balaSeries N (2 * (N + 1)) N = altSign N * S (N + 1) (N + 1)`. -/
theorem balaSeries_eq_alt_S (N : Nat) :
    balaSeries N (2 * (N + 1)) N = altSign N * S (N + 1) (N + 1) := by
  let M := N + 1
  -- Show `balaSeries N (2*M) = alt (sumFPS M (fun n => mono 1 (2*n) * prodRange (2*n+2) (2*M+1) factorMinus))`
  let B : FPS := sumFPS M (fun n => mul (mono 1 (2 * n)) (prodRange (2 * n + 2) (2 * M + 1) factorMinus))
  have hB : balaSeries N (2 * M) = alt B := by
    unfold balaSeries B
    rw [alt_sumFPS]
    apply sumFPS_congr
    intro n _
    rw [alt_mul, alt_mono, altSign_two_mul, Int.one_mul, alt_prodRange]
    congr 1
    unfold prodRange
    apply prodFPS_congr
    intro i _
    exact (alt_factorMinus _).symm
  have hXB : mul X B = S M := by
    unfold B S X
    rw [mul_sumFPS]
    apply sumFPS_congr
    intro n _
    rw [← mul_assoc, mono_mul_mono, Int.one_mul]
    have : 1 + 2 * n = 2 * n + 1 := by omega
    rw [this]
  rw [hB]
  simp only [alt]
  have hshift : S M (N + 1) = B N := by
    rw [← hXB, X, mul_mono_apply]
    simp
  rw [hshift]

/-- **Main Theorem (Part 1 — Positive Squares Minus One):**
    For every `m ≥ 1` and all valid truncation cutoffs `L, U` (`m^2 - 1 ≤ 2L`, `m^2 - 1 ≤ U`),
    the coefficient of `q^{m^2 - 1}` in Bala's q-series `F(q)` is `1`. -/
theorem bala_coeff_square_minus_one (m : Nat) (hm : m ≥ 1) (L U : Nat)
    (hL : m * m - 1 ≤ 2 * L) (hU : m * m - 1 ≤ U) :
    balaSeries L U (m * m - 1) = 1 := by
  let N := m * m - 1
  have hN1 : N + 1 = m * m := by
    have : 1 ≤ m * m := Nat.mul_le_mul hm hm
    omega
  rw [balaSeries_eq_of_cutoffs hL hU, balaSeries_eq_alt_S]
  have hfine := fine_congr (N + 1) (by omega) (N + 1) (by omega)
  rw [hfine, hN1]
  rw [neg_sqSum_square hm (Nat.le_mul_self m)]
  -- Check sign: altSign (m^2 - 1) * altSign (m - 1) = 1
  -- Because (m^2 - 1) + (m - 1) = m*(m+1) - 2 is always even!
  rw [← altSign_add]
  unfold altSign
  have heven : (m * m - 1 + (m - 1)) % 2 = 0 := by
    have h2 : m * m - 1 + (m - 1) + 2 = m * m + m := by omega
    have hmm : (m * m + m) % 2 = 0 := by
      have : m * m + m = m * (m + 1) := by rw [Nat.mul_succ]
      rw [this]
      by_cases hp : m % 2 = 0
      · have hmul : m = 2 * (m / 2) := by omega
        conv => lhs; rw [hmul]
        rw [Nat.mul_assoc]; omega
      · have hmul : m + 1 = 2 * ((m + 1) / 2) := by omega
        conv => lhs; rw [hmul]
        rw [Nat.mul_left_comm]; omega
    omega
  simp [heven]

/-- **Main Theorem (Part 2 — All Other Exponents Vanish):**
    For every `N ∈ ℕ` that is NOT of the form `m^2 - 1` (`m ≥ 1`), and all valid
    truncation cutoffs `L, U` (`N ≤ 2L`, `N ≤ U`),
    the coefficient of `q^N` in Bala's q-series `F(q)` is `0`. -/
theorem bala_coeff_non_square_minus_one (N : Nat)
    (hN : ∀ m : Nat, m ≥ 1 → N ≠ m * m - 1)
    (L U : Nat) (hL : N ≤ 2 * L) (hU : N ≤ U) :
    balaSeries L U N = 0 := by
  rw [balaSeries_eq_of_cutoffs hL hU, balaSeries_eq_alt_S]
  have hfine := fine_congr (N + 1) (by omega) (N + 1) (by omega)
  rw [hfine]
  have hns : ∀ m : Nat, m ≥ 1 → N + 1 ≠ m * m := by
    intro m hm heq
    have h1 : 1 ≤ m * m := Nat.mul_le_mul hm hm
    exact hN m hm (by omega)
  rw [neg_sqSum_non_square hns, Int.mul_zero]

/-- **Explicit Clarification on OEIS A132411's `a(1) = 1`:**
    The coefficient of `q^1` in Bala's q-series `F(q)` is `0` (not `1`). -/
theorem bala_coeff_one_is_zero (L U : Nat) (hL : 1 ≤ 2 * L) (hU : 1 ≤ U) :
    balaSeries L U 1 = 0 := by
  apply bala_coeff_non_square_minus_one 1 _ L U hL hU
  intro m hm
  rcases Nat.lt_trichotomy m 2 with hlt | rfl | hgt
  · have : m = 1 := by omega
    subst this; decide
  · decide
  · have : 2 * 2 < m * m := Nat.mul_lt_mul'' hgt hgt
    omega

/-- **Complete Characterization (Iff Form):**
    For all `N ∈ ℕ` and all valid cutoffs `N ≤ 2L`, `N ≤ U`:
    - `[q^N] F(q) = 1` iff `∃ m ≥ 1, N = m^2 - 1`
    - `[q^N] F(q) = 0` iff `∀ m ≥ 1, N ≠ m^2 - 1`. -/
theorem bala_a132411_characterization (N L U : Nat) (hL : N ≤ 2 * L) (hU : N ≤ U) :
    (balaSeries L U N = 1 ↔ ∃ m : Nat, m ≥ 1 ∧ N = m * m - 1) ∧
    (balaSeries L U N = 0 ↔ ∀ m : Nat, m ≥ 1 → N ≠ m * m - 1) := by
  -- Decidable bounded check for `∃ m ∈ [1, N+1], N = m * m - 1`
  have hdec : (∃ m : Nat, m ≥ 1 ∧ N = m * m - 1) ∨ (∀ m : Nat, m ≥ 1 → N ≠ m * m - 1) := by
    suffices ∀ B : Nat, (∃ m : Nat, m ≥ 1 ∧ m ≤ B ∧ N = m * m - 1) ∨
                        (∀ m : Nat, m ≥ 1 → m ≤ B → N ≠ m * m - 1) by
      rcases this (N + 1) with ⟨m, hm1, _, hEq⟩ | hnone
      · exact Or.inl ⟨m, hm1, hEq⟩
      · right
        intro m hm1
        by_cases hmB : m ≤ N + 1
        · exact hnone m hm1 hmB
        · have hge : N + 2 ≤ m := by omega
          have hsq : (N + 2) * (N + 2) ≤ m * m := Nat.mul_le_mul hge hge
          have h2 : (N + 2) * (N + 2) = N * N + 4 * N + 4 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          omega
    intro B
    induction B with
    | zero =>
      right; intro m hm1 hm0; omega
    | succ k ih =>
      rcases ih with ⟨m, hm1, hmk, hEq⟩ | hnone
      · exact Or.inl ⟨m, hm1, by omega, hEq⟩
      · by_cases hEq : N = (k + 1) * (k + 1) - 1
        · exact Or.inl ⟨k + 1, by omega, Nat.le_refl _, hEq⟩
        · right
          intro m hm1 hmk
          by_cases hmk' : m ≤ k
          · exact hnone m hm1 hmk'
          · have : m = k + 1 := by omega
            subst this; exact hEq
  constructor
  · constructor
    · intro h1
      rcases hdec with hex | hnone
      · exact hex
      · have h0 := bala_coeff_non_square_minus_one N hnone L U hL hU
        omega
    · rintro ⟨m, hm1, rfl⟩
      exact bala_coeff_square_minus_one m hm1 L U hL hU
  · constructor
    · intro h0 m hm1 heq
      subst heq
      have h1 := bala_coeff_square_minus_one m hm1 L U hL hU
      omega
    · intro hnone
      exact bala_coeff_non_square_minus_one N hnone L U hL hU

/-- **Formal Power Series Stabilization:**
    For any `N`, the coefficient `[q^N] F_{L, U}(q)` is completely independent of
    the truncation cutoffs `L, U` once `N ≤ 2L` and `N ≤ U`. -/
theorem balaSeries_stabilizes {N L₁ L₂ U₁ U₂ : Nat}
    (hL₁ : N ≤ 2 * L₁) (hL₂ : N ≤ 2 * L₂) (hU₁ : N ≤ U₁) (hU₂ : N ≤ U₂) :
    balaSeries L₁ U₁ N = balaSeries L₂ U₂ N := by
  rw [balaSeries_eq_of_cutoffs hL₁ hU₁, balaSeries_eq_of_cutoffs hL₂ hU₂]

/-- **Signed Auxiliary q-Series Identity (whose mod-2 reduction implies Fine's 1948 parity theorem):**
    For all `N ≥ 1` and any truncation `M` with `N ≤ 2M`:
    - `[t^{m^2}] S_M(t) = (-1)^{m-1}` for every `m ≥ 1` with `m^2 ≤ 2M`
    - `[t^N] S_M(t) = 0` whenever `N` is not a positive perfect square. -/
theorem fine_coeff_square {m M : Nat} (hm : m ≥ 1) (hM : m * m ≤ 2 * M) :
    S M (m * m) = altSign (m - 1) := by
  have hM1 : M ≥ 1 := by
    have : 1 ≤ m * m := Nat.mul_le_mul hm hm
    omega
  rw [fine_congr M hM1 (m * m) (by omega)]
  have hmM : m ≤ M := by
    by_cases h1 : m = 1
    · omega
    · have : 2 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
      omega
  exact neg_sqSum_square hm hmM

theorem fine_coeff_non_square {N M : Nat} (hM : M ≥ 1) (hN_le : N ≤ 2 * M)
    (hN : ∀ m : Nat, m ≥ 1 → N ≠ m * m) :
    S M N = 0 := by
  rw [fine_congr M hM N (by omega)]
  exact neg_sqSum_non_square hN

end OEISA132411

#print axioms OEISA132411.balaSeries_stabilizes
#print axioms OEISA132411.bala_coeff_square_minus_one
#print axioms OEISA132411.bala_coeff_non_square_minus_one
#print axioms OEISA132411.bala_coeff_one_is_zero
#print axioms OEISA132411.bala_a132411_characterization
#print axioms OEISA132411.fine_coeff_square
#print axioms OEISA132411.fine_coeff_non_square
