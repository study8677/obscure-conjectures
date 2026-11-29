/-
Formal Disproof of the OEIS A393794 Uniqueness Conjecture
=========================================================

Conjecture (Remco Havenaar, OEIS A393794, Feb 27, 2026):
  Let T(x) = |x - rev(x)| + rev(|x - rev(x)|) be the base-10 1089-trick map,
  where rev(x) denotes the decimal digit reversal of x (with leading zeros dropped).
  Define a(n) = 110 * (10^(n+1) - 1) for n >= 1.
  Conjectured: For all n >= 1, a(n) is the UNIQUE fixed point of T among all (n+4)-digit numbers.

Results proved in this file (zero `sorry`, zero `native_decide`, standard Lean 4 kernel axioms only):
  1. `fixed_of_nine_reverse_multiple`: For EVERY k : Nat with rev10 k = 9 * k
     (i.e. k ∈ OEIS A001232), T(10 * k) = 10 * k.
  2. `disproof_for_all_ge_5`: For EVERY n ≥ 5, the explicit number
     b(n) = 10890 * (10^(n - 1) + 1) has (n + 4) digits, satisfies b(n) ≠ a(n),
     and is a fixed point of T (T(b(n)) = b(n)).
     Thus the uniqueness conjecture fails for EVERY n ≥ 5.
  3. `counterexample_n5`: At n = 5 (9-digit numbers), x = 108910890 satisfies
     HasDigits 9 108910890, T(108910890) = 108910890, and 108910890 ≠ a(5) = 109999890.
  4. `a_is_fixed`: For EVERY n ≥ 1, a(n) = 110 * (10^(n+1) - 1) has (n + 4) digits
     and satisfies T(a(n)) = a(n).
  5. `a393794_uniqueness_conjecture_false`: Direct negation of the conjectured uniqueness.
-/

namespace OEISA393794

/-- Auxiliary accumulator-based decimal digit reversal. -/
def revAux (n acc : Nat) : Nat :=
  if h : n = 0 then
    acc
  else
    revAux (n / 10) (acc * 10 + n % 10)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- Base-10 digit reversal (leading zeros dropped, rev10 0 = 0). -/
def rev10 (n : Nat) : Nat := revAux n 0

/-- Absolute difference of two natural numbers. -/
def absDiff (x y : Nat) : Nat :=
  if x ≥ y then x - y else y - x

/-- The 1089-trick map T(x) = |x - rev(x)| + rev(|x - rev(x)|). -/
def T (x : Nat) : Nat :=
  let d := absDiff x (rev10 x)
  d + rev10 d

/-- The OEIS A393794 sequence: a(n) = 110 * (10^(n+1) - 1) for n >= 1. -/
def a (n : Nat) : Nat := 110 * (10 ^ (n + 1) - 1)

/-- Predicate: x is a d-digit positive decimal integer (for d >= 1). -/
def HasDigits (d x : Nat) : Prop :=
  10 ^ (d - 1) ≤ x ∧ x < 10 ^ d

/-- Explicit infinite family of counterexamples for all n >= 5:
    b(n) = 10890 * (10^(n - 1) + 1) = 10 * (1089 * 10^(n - 1) + 1089). -/
def b (n : Nat) : Nat := 10890 * (10 ^ (n - 1) + 1)

/-! ### Core helper lemmas for `revAux` and `rev10` -/

theorem revAux_zero (acc : Nat) : revAux 0 acc = acc := by
  unfold revAux
  simp

theorem revAux_step {n : Nat} (hn : n ≠ 0) (acc : Nat) :
    revAux n acc = revAux (n / 10) (acc * 10 + n % 10) := by
  conv => lhs; unfold revAux
  simp [hn]

/-- Peeling a single decimal digit `d < 10` from `q * 10 + d` (when nonzero). -/
theorem revAux_digit (q d acc : Nat) (hd : d < 10) (hnz : q * 10 + d ≠ 0) :
    revAux (q * 10 + d) acc = revAux q (acc * 10 + d) := by
  rw [revAux_step hnz acc]
  have hdiv : (q * 10 + d) / 10 = q := by omega
  have hmod : (q * 10 + d) % 10 = d := by omega
  rw [hdiv, hmod]

/-- Multiplying by 10 appends a trailing zero, which becomes a leading zero upon reversal
    and is therefore dropped. -/
theorem rev10_mul_ten (k : Nat) : rev10 (10 * k) = rev10 k := by
  unfold rev10
  by_cases hk : k = 0
  · subst hk; rfl
  · have h10k : 10 * k ≠ 0 := by omega
    rw [revAux_step h10k 0]
    have hdiv : 10 * k / 10 = k := by omega
    have hmod : 10 * k % 10 = 0 := by omega
    rw [hdiv, hmod]

/-- General theorem: Every 9-reverse-multiple k (rev10 k = 9 * k, i.e., OEIS A001232)
    yields a fixed point 10 * k of the 1089-trick map T. -/
theorem fixed_of_nine_reverse_multiple (k : Nat) (h : rev10 k = 9 * k) :
    T (10 * k) = 10 * k := by
  unfold T absDiff
  rw [rev10_mul_ten k, h]
  have hge : 10 * k ≥ 9 * k := by omega
  simp only [hge, ↓reduceIte]
  have hsub : 10 * k - 9 * k = k := by omega
  rw [hsub, h]
  omega

/-- Peeling `m` trailing zeros multiplies the accumulator by `10^m`. -/
theorem revAux_mul_pow_ten (n : Nat) (hn : n ≠ 0) :
    ∀ m acc, revAux (n * 10 ^ m) acc = revAux n (acc * 10 ^ m)
  | 0, acc => by simp
  | m + 1, acc => by
    have hpow : 10 ^ (m + 1) = 10 ^ m * 10 := Nat.pow_succ 10 m
    have hmul : n * 10 ^ (m + 1) = (n * 10 ^ m) * 10 + 0 := by
      rw [hpow, Nat.mul_assoc, Nat.add_zero]
    have hnz : (n * 10 ^ m) * 10 + 0 ≠ 0 := by
      have hpos : 0 < 10 ^ m := Nat.pow_pos (by decide)
      have hprod : 0 < n * 10 ^ m := Nat.mul_pos (Nat.pos_of_ne_zero hn) hpos
      omega
    rw [hmul, revAux_digit (n * 10 ^ m) 0 acc (by decide) hnz]
    simp only [Nat.add_zero]
    rw [revAux_mul_pow_ten n hn m (acc * 10)]
    have hacc : acc * 10 * 10 ^ m = acc * 10 ^ (m + 1) := by
      rw [Nat.pow_succ', Nat.mul_assoc]
    rw [hacc]

/-- Peeling `m` trailing nines from `n * 10^m + (10^m - 1)` appends `m` nines to `acc`. -/
theorem revAux_append_nines (n : Nat) (hn : n ≠ 0) :
    ∀ m acc, revAux (n * 10 ^ m + (10 ^ m - 1)) acc =
             revAux n (acc * 10 ^ m + (10 ^ m - 1))
  | 0, acc => by simp
  | m + 1, acc => by
    have hpow_ge : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by decide)
    have hpow_succ : 10 ^ (m + 1) = 10 ^ m * 10 := Nat.pow_succ 10 m
    have hdecomp : n * 10 ^ (m + 1) + (10 ^ (m + 1) - 1) =
        (n * 10 ^ m + (10 ^ m - 1)) * 10 + 9 := by
      rw [hpow_succ, ← Nat.mul_assoc, Nat.add_mul]
      omega
    have hnz : (n * 10 ^ m + (10 ^ m - 1)) * 10 + 9 ≠ 0 := by omega
    rw [hdecomp, revAux_digit _ 9 acc (by decide) hnz]
    rw [revAux_append_nines n hn m (acc * 10 + 9)]
    have hacc : (acc * 10 + 9) * 10 ^ m + (10 ^ m - 1) =
        acc * 10 ^ (m + 1) + (10 ^ (m + 1) - 1) := by
      rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ', Nat.pow_succ]
      omega
    rw [hacc]

/-- Direct evaluation of `revAux 1089 acc = acc * 10000 + 9801`. -/
theorem revAux_1089 (acc : Nat) : revAux 1089 acc = acc * 10000 + 9801 := by
  rw [revAux_digit 108 9 acc (by decide) (by decide)]
  rw [revAux_digit 10 8 _ (by decide) (by decide)]
  rw [revAux_digit 1 0 _ (by decide) (by decide)]
  rw [revAux_digit 0 1 _ (by decide) (by decide)]
  rw [revAux_zero]
  omega

/-- Peeling the four trailing digits `1, 0, 8, 9` from `q * 10000 + 1089`. -/
theorem revAux_tail_1089 (q : Nat) :
    revAux (q * 10000 + 1089) 0 = revAux q 9801 := by
  have hs1 : q * 10000 + 1089 = (q * 1000 + 108) * 10 + 9 := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have hs2 : q * 1000 + 108 = (q * 100 + 10) * 10 + 8 := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have hs3 : q * 100 + 10 = (q * 10 + 1) * 10 + 0 := by
    rw [Nat.add_mul, Nat.mul_assoc]
  rw [hs1, revAux_digit _ 9 0 (by decide) (by omega)]
  rw [hs2, revAux_digit _ 8 _ (by decide) (by omega)]
  rw [hs3, revAux_digit _ 0 _ (by decide) (by omega)]
  rw [revAux_digit q 1 _ (by decide) (by omega)]

/-- Peeling the two trailing digits `8, 9` from `q * 100 + 89`. -/
theorem revAux_tail_89 (q : Nat) :
    revAux (q * 100 + 89) 0 = revAux q 98 := by
  have hs1 : q * 100 + 89 = (q * 10 + 8) * 10 + 9 := by
    rw [Nat.add_mul, Nat.mul_assoc]
  rw [hs1, revAux_digit _ 9 0 (by decide) (by omega)]
  rw [revAux_digit q 8 _ (by decide) (by omega)]

/-- Reversing `1089 * 10^(m + 4) + 1089` yields `9 * (1089 * 10^(m + 4) + 1089)`. -/
theorem rev10_double_1089 (m : Nat) :
    rev10 (1089 * 10 ^ (m + 4) + 1089) = 9 * (1089 * 10 ^ (m + 4) + 1089) := by
  unfold rev10
  have h10 : 10 ^ (m + 4) = 10 ^ m * 10000 := by
    rw [Nat.pow_add]
  have hbase : 1089 * 10 ^ (m + 4) + 1089 = (1089 * 10 ^ m) * 10000 + 1089 := by
    rw [h10, Nat.mul_assoc]
  rw [hbase, revAux_tail_1089, revAux_mul_pow_ten 1089 (by decide) m 9801, revAux_1089]
  omega

/-- Reversing `11 * (10^(n+1) - 1)` yields `99 * (10^(n+1) - 1)` for all `n >= 1`. -/
theorem rev10_primitive_a001232 (n : Nat) (hn : n ≥ 1) :
    rev10 (11 * (10 ^ (n + 1) - 1)) = 9 * (11 * (10 ^ (n + 1) - 1)) := by
  unfold rev10
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpow_ge : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by decide)
  have hpow2 : 10 ^ (m + 1 + 1) = 10 ^ m * 100 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
  have hexpr : 11 * (10 ^ (m + 1 + 1) - 1) =
      (10 * 10 ^ m + (10 ^ m - 1)) * 100 + 89 := by
    rw [hpow2]; omega
  rw [hexpr, revAux_tail_89, revAux_append_nines 10 (by decide) m 98]
  rw [revAux_digit 1 0 _ (by decide) (by decide)]
  rw [revAux_digit 0 1 _ (by decide) (by decide)]
  rw [revAux_zero]
  omega

/-- Every term `a(n)` of OEIS A393794 (n >= 1) has (n + 4) digits and is a fixed point of T. -/
theorem a_is_fixed (n : Nat) (hn : n ≥ 1) :
    HasDigits (n + 4) (a n) ∧ T (a n) = a n := by
  constructor
  · unfold HasDigits a
    have hpow1 : 10 ^ (n + 4 - 1) = 10 ^ (n + 1) * 100 := by
      have h1 : n + 4 - 1 = (n + 1) + 2 := by omega
      rw [h1, Nat.pow_add]
    have hpow2 : 10 ^ (n + 4) = 10 ^ (n + 1) * 1000 := by
      have h2 : n + 4 = (n + 1) + 3 := by omega
      rw [h2, Nat.pow_add]
    rw [hpow1, hpow2]
    have hge : 10 ^ (n + 1) ≥ 100 := by
      have : 10 ^ 2 ≤ 10 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    omega
  · have ha : a n = 10 * (11 * (10 ^ (n + 1) - 1)) := by
      unfold a; omega
    rw [ha]
    exact fixed_of_nine_reverse_multiple _ (rev10_primitive_a001232 n hn)

/-! ### Main Theorems: Concrete and Universal Disproof of OEIS A393794 Uniqueness -/

/-- Universal disproof: For EVERY n ≥ 5, b(n) = 10890 * (10^(n-1) + 1) is an (n+4)-digit
    fixed point of T strictly different from a(n) = 110 * (10^(n+1) - 1). -/
theorem disproof_for_all_ge_5 (n : Nat) (hn : n ≥ 5) :
    HasDigits (n + 4) (b n) ∧
    b n ≠ a n ∧
    T (b n) = b n := by
  have hm : n - 1 = (n - 5) + 4 := by omega
  have hbn_eq : b n = 10 * (1089 * 10 ^ ((n - 5) + 4) + 1089) := by
    unfold b
    rw [hm]
    omega
  refine ⟨?digits, ?neq, ?fixed⟩
  · unfold HasDigits b
    have hpow1 : 10 ^ (n + 4 - 1) = 10 ^ (n - 1) * 10000 := by
      have h1 : n + 4 - 1 = (n - 1) + 4 := by omega
      rw [h1, Nat.pow_add]
    have hpow2 : 10 ^ (n + 4) = 10 ^ (n - 1) * 100000 := by
      have h2 : n + 4 = (n - 1) + 5 := by omega
      rw [h2, Nat.pow_add]
    rw [hpow1, hpow2]
    have hpos : 1 ≤ 10 ^ (n - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  · unfold b a
    have hpow1 : 10 ^ (n + 1) = 10 ^ (n - 1) * 100 := by
      have h1 : n + 1 = (n - 1) + 2 := by omega
      rw [h1, Nat.pow_add]
    rw [hpow1]
    have hge : 10 ^ (n - 1) ≥ 10000 := by
      have : 10 ^ 4 ≤ 10 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    omega
  · rw [hbn_eq]
    exact fixed_of_nine_reverse_multiple _ (rev10_double_1089 (n - 5))

/-- Concrete counterexample witness at n = 5 (9 digits): x = 108910890.
    (Minimality of n = 5 among all positive integers is verified computationally by
    `scripts/exhaustive_search.cpp`, not formalized in this file.) -/
theorem counterexample_n5 :
    HasDigits 9 108910890 ∧
    T 108910890 = 108910890 ∧
    108910890 ≠ a 5 ∧
    HasDigits 9 (a 5) ∧
    T (a 5) = a 5 := by
  have h5 := disproof_for_all_ge_5 5 (by decide)
  have ha5 := a_is_fixed 5 (by decide)
  have hb5 : b 5 = 108910890 := by decide
  rw [hb5] at h5
  exact ⟨h5.1, h5.2.2, h5.2.1, ha5.1, ha5.2⟩

/-- Negation of the OEIS A393794 uniqueness conjecture. -/
theorem a393794_uniqueness_conjecture_false :
    ¬ (∀ n ≥ 1, ∀ x, HasDigits (n + 4) x → T x = x → x = a n) := by
  intro hconj
  have ⟨hd, hfix, hne, _, _⟩ := counterexample_n5
  exact hne (hconj 5 (by decide) 108910890 hd hfix)

end OEISA393794

#print axioms OEISA393794.counterexample_n5
#print axioms OEISA393794.fixed_of_nine_reverse_multiple
#print axioms OEISA393794.a_is_fixed
#print axioms OEISA393794.disproof_for_all_ge_5
#print axioms OEISA393794.a393794_uniqueness_conjecture_false
