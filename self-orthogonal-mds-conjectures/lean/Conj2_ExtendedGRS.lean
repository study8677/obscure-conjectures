/-!
# Nonexistence of Euclidean Self-Orthogonal Extended GRS `[q+1, (q-1)/2]_q` Codes (Odd `q`)

Pure standalone Lean 4 (`v4.36.0`), zero Mathlib, zero `sorry`, zero `native_decide`.

This file formally proves Theorem 2.1 toward Conjecture 2 of Shu Liu,
*"On Self-orthogonal MDS Codes"* (`arXiv:2611.30048v1`):

> **Theorem (`no_self_orthogonal_extended_grs_matrix`):**
> Let `F` be any finite field of odd order `q ≥ 3`. There do not exist nonzero
> multipliers `v : F → F` and `v_inf : F` such that the `[q+1, (q-1)/2]`
> extended GRS generator matrix `G` over `F` satisfies `G G^T = 0`.

Combined (in `PROOF.md`) with Ball (2012, *J. Eur. Math. Soc.* 14(3), Theorem 1.8 /
Corollary 10.2) for all odd primes `q = p`, Segre (1955, *Ann. Mat. Pura Appl.* (4) 39)
for 10-arcs in `PG(3, 9)` (`q = 9`, `[10, 4]_9`), and a direct argument at `q = 3`,
this unconditionally resolves Conjecture 2 for every odd prime `q = p` and for `q = 9`.

We also instantiate `OddFiniteField` concretely for `F_3` (regression test for the
vacuous low-moment range at `q = 3`), `F_7`, and `F_9`.
-/

namespace SelfOrthogonalMDS

/-! ## 1. Abstract Finite Field of Odd Order `q ≥ 3` -/

class OddFiniteField (F : Type) [DecidableEq F] where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  add_comm : ∀ a b : F, add a b = add b a
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  zero_add : ∀ a : F, add zero a = a
  add_neg : ∀ a : F, add a (neg a) = zero
  mul_comm : ∀ a b : F, mul a b = mul b a
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv : ∀ a : F, a ≠ zero → mul a (inv a) = one
  two_ne_zero : add one one ≠ zero
  elems : List F
  elems_nodup : elems.Nodup
  elems_complete : ∀ x : F, x ∈ elems
  order_odd : elems.length % 2 = 1
  order_ge_three : elems.length ≥ 3
  frobenius_id : ∀ x : F, (Nat.rec one (fun _ acc => mul acc x) elems.length) = x
  char_div_order : (Nat.rec zero (fun _ acc => add acc one) elems.length) = zero

section FieldAlgebra

open OddFiniteField

variable {F : Type} [DecidableEq F] [OddFiniteField F]

def sub (a b : F) : F := add a (neg b)

def fPow (a : F) : Nat → F
  | 0 => one
  | n + 1 => mul (fPow a n) a

def fNatCast : Nat → F
  | 0 => zero
  | n + 1 => add (fNatCast n) one

def qOrder (F : Type) [DecidableEq F] [OddFiniteField F] : Nat :=
  (elems (F := F)).length

def fSum (l : List F) : F :=
  l.foldr add zero

def fSumOver (g : F → F) : F :=
  fSum ((elems (F := F)).map g)

def fSumRange (n : Nat) (g : Nat → F) : F :=
  match n with
  | 0 => zero
  | m + 1 => add (fSumRange m g) (g m)

/-! ### Basic ring and field lemmas -/

theorem add_zero (a : F) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add (a : F) : add (neg a) a = zero := by
  rw [add_comm, add_neg]

theorem mul_one (a : F) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : F) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : F} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : F} (h : add a c = add b c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : F} (h : add a b = zero) : b = neg a := by
  apply add_left_cancel (a := a)
  rw [h, add_neg]

theorem neg_zero : neg (zero : F) = zero := by
  symm
  exact neg_eq_of_add_eq_zero (zero_add zero)

theorem neg_neg (a : F) : neg (neg a) = a := by
  symm
  exact neg_eq_of_add_eq_zero (neg_add a)

theorem neg_add_distrib (a b : F) : neg (add a b) = add (neg a) (neg b) := by
  symm
  apply neg_eq_of_add_eq_zero
  calc
    add (add a b) (add (neg a) (neg b))
      = add a (add b (add (neg a) (neg b))) := add_assoc _ _ _
    _ = add a (add (neg a) (add b (neg b))) := by
        rw [← add_assoc b, add_comm b (neg a), add_assoc]
    _ = add a (add (neg a) zero) := by rw [add_neg]
    _ = add a (neg a) := by rw [add_zero]
    _ = zero := add_neg a

theorem sub_self (a : F) : sub a a = zero :=
  add_neg a

theorem sub_eq_zero_iff (a b : F) : sub a b = zero ↔ a = b := by
  constructor
  · intro h
    have h1 : add (sub a b) b = add zero b := congrArg (fun t => add t b) h
    unfold sub at h1
    rw [add_assoc, neg_add, add_zero, zero_add] at h1
    exact h1
  · intro h
    subst h
    exact sub_self a

theorem mul_zero (a : F) : mul a zero = zero := by
  have h : add (mul a zero) zero = add (mul a zero) (mul a zero) := by
    rw [add_zero, ← left_distrib, add_zero]
  exact (add_left_cancel h).symm

theorem zero_mul (a : F) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : F) : mul a (neg b) = neg (mul a b) := by
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg, mul_zero]

theorem neg_mul (a b : F) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (a b c : F) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  unfold sub
  rw [left_distrib, mul_neg]

theorem sub_mul (a b c : F) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  unfold sub
  rw [right_distrib, neg_mul]

theorem inv_mul {a : F} (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm]
  exact mul_inv a ha

theorem mul_left_cancel {a b c : F} (ha : a ≠ zero) (h : mul a b = mul a c) : b = c := by
  have h1 : mul (inv a) (mul a b) = mul (inv a) (mul a c) := congrArg (mul (inv a)) h
  rw [← mul_assoc, ← mul_assoc, inv_mul ha, one_mul, one_mul] at h1
  exact h1

theorem mul_eq_zero_iff {a b : F} : mul a b = zero ↔ a = zero ∨ b = zero := by
  constructor
  · intro h
    by_cases ha : a = zero
    · exact Or.inl ha
    · right
      apply mul_left_cancel ha
      rw [h, mul_zero]
  · intro h
    rcases h with rfl | rfl
    · exact zero_mul b
    · exact mul_zero a

theorem mul_ne_zero {a b : F} (ha : a ≠ zero) (hb : b ≠ zero) : mul a b ≠ zero := by
  intro h
  rcases mul_eq_zero_iff.mp h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem inv_ne_zero {a : F} (ha : a ≠ zero) : inv a ≠ zero := by
  intro h
  have h1 := mul_inv a ha
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

/-! ### Powers and finite sums -/

theorem fPow_zero (a : F) : fPow a 0 = one := rfl

theorem fPow_succ (a : F) (n : Nat) : fPow a (n + 1) = mul (fPow a n) a := rfl

theorem fPow_one (a : F) : fPow a 1 = a := one_mul a

theorem fPow_two (a : F) : fPow a 2 = mul a a := by
  simp [fPow, one_mul]

theorem zero_fPow {n : Nat} (hn : n > 0) : fPow (zero : F) n = zero := by
  cases n with
  | zero => cases hn
  | succ m => exact mul_zero _

theorem fPow_frobenius (x : F) : fPow x (qOrder F) = x := by
  have h := frobenius_id x
  have heq : ∀ n : Nat, (Nat.rec (motive := fun _ => F) one (fun _ acc => mul acc x) n) = fPow x n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      show mul (Nat.rec (motive := fun _ => F) one (fun _ acc => mul acc x) k) x = mul (fPow x k) x
      rw [ih]
  rw [← heq (qOrder F)]
  exact h

theorem fNatCast_order : fNatCast (qOrder F) = (zero : F) := by
  have h := char_div_order (F := F)
  have heq : ∀ n : Nat, (Nat.rec (motive := fun _ => F) zero (fun _ acc => add acc one) n) = fNatCast n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      show add (Nat.rec (motive := fun _ => F) zero (fun _ acc => add acc one) k) one = add (fNatCast k) one
      rw [ih]
  rw [← heq (qOrder F)]
  exact h

theorem fSum_cons (a : F) (l : List F) : fSum (a :: l) = add a (fSum l) := rfl

theorem fSum_map_add {α : Type} (l : List α) (g h : α → F) :
    fSum (l.map (fun x => add (g x) (h x))) = add (fSum (l.map g)) (fSum (l.map h)) := by
  induction l with
  | nil =>
    simp [fSum, zero_add]
  | cons a t ih =>
    simp only [List.map_cons, fSum_cons, ih]
    calc
      add (add (g a) (h a)) (add (fSum (t.map g)) (fSum (t.map h)))
        = add (g a) (add (h a) (add (fSum (t.map g)) (fSum (t.map h)))) := add_assoc _ _ _
      _ = add (g a) (add (fSum (t.map g)) (add (h a) (fSum (t.map h)))) := by
            rw [← add_assoc (h a), add_comm (h a), add_assoc]
      _ = add (add (g a) (fSum (t.map g))) (add (h a) (fSum (t.map h))) := (add_assoc _ _ _).symm

theorem fSum_map_neg {α : Type} (l : List α) (g : α → F) :
    fSum (l.map (fun x => neg (g x))) = neg (fSum (l.map g)) := by
  induction l with
  | nil => simp [fSum, neg_zero]
  | cons a t ih =>
    simp only [List.map_cons, fSum_cons, ih, neg_add_distrib]

theorem fSum_map_sub {α : Type} (l : List α) (g h : α → F) :
    fSum (l.map (fun x => sub (g x) (h x))) = sub (fSum (l.map g)) (fSum (l.map h)) := by
  unfold sub
  rw [fSum_map_add, fSum_map_neg]

theorem fSum_map_mul_left {α : Type} (l : List α) (c : F) (g : α → F) :
    fSum (l.map (fun x => mul c (g x))) = mul c (fSum (l.map g)) := by
  induction l with
  | nil => simp [fSum, mul_zero]
  | cons a t ih =>
    simp only [List.map_cons, fSum_cons, ih, left_distrib]

theorem fSum_map_zero {α : Type} (l : List α) :
    fSum (l.map (fun _ => (zero : F))) = zero := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [fSum_cons, ih, zero_add]

theorem fSum_map_congr {α : Type} (l : List α) (g h : α → F) (heq : ∀ x ∈ l, g x = h x) :
    fSum (l.map g) = fSum (l.map h) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, fSum_cons]
    rw [heq a (List.mem_cons_self ..), ih (fun x hx => heq x (List.mem_cons_of_mem a hx))]

theorem fSum_map_ite_eq {α : Type} [DecidableEq α] (l : List α) (hnodup : l.Nodup)
    (x : α) (hx : x ∈ l) (g : α → F) :
    fSum (l.map (fun a => if x = a then g a else zero)) = g x := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.map_cons, fSum_cons]
    have ⟨ha_not_mem, ht_nodup⟩ := List.nodup_cons.mp hnodup
    by_cases hxa : x = a
    · subst hxa
      have hzero : fSum (t.map (fun b => if x = b then g b else zero)) = zero := by
        rw [fSum_map_congr t _ (fun _ => zero)]
        · exact fSum_map_zero t
        · intro b hb
          have hne : x ≠ b := fun he => ha_not_mem (he ▸ hb)
          simp [hne]
      simp [hzero, add_zero]
    · simp only [hxa, ↓reduceIte, zero_add]
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact absurd rfl hxa
      · exact ih ht_nodup hxt

theorem fSumRange_const (n : Nat) (c : F) :
    fSumRange n (fun _ => c) = mul (fNatCast n) c := by
  induction n with
  | zero => simp [fSumRange, fNatCast, zero_mul]
  | succ k ih =>
    simp only [fSumRange, fNatCast, ih, right_distrib, one_mul]

theorem fSumRange_zero (n : Nat) : fSumRange n (fun _ => (zero : F)) = zero := by
  rw [fSumRange_const, mul_zero]

theorem fSumRange_congr (n : Nat) (g h : Nat → F) (heq : ∀ j, j < n → g j = h j) :
    fSumRange n g = fSumRange n h := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [fSumRange]
    rw [ih (fun j hj => heq j (Nat.lt_succ_of_lt hj)), heq k (Nat.lt_succ_self k)]

theorem fSumRange_mul_left (n : Nat) (c : F) (g : Nat → F) :
    fSumRange n (fun j => mul c (g j)) = mul c (fSumRange n g) := by
  induction n with
  | zero => simp [fSumRange, mul_zero]
  | succ k ih =>
    simp only [fSumRange, ih, left_distrib]

theorem fSum_swap_range {α : Type} (l : List α) (n : Nat) (g : α → Nat → F) :
    fSum (l.map (fun a => fSumRange n (g a))) =
    fSumRange n (fun j => fSum (l.map (fun a => g a j))) := by
  induction n with
  | zero =>
    simp [fSumRange, fSum_map_zero]
  | succ k ih =>
    simp only [fSumRange]
    rw [fSum_map_add, ih]

theorem fSumRange_succ (n : Nat) (g : Nat → F) :
    fSumRange (n + 1) g = add (fSumRange n g) (g n) := rfl

/-! ## 2. The One-Line Telescoping Delta Identity -/

/-- Geometric telescoping identity:
`(x - a) * ∑_{j=0}^{n-1} x^{n-1-j} a^j = x^n - a^n`. -/
theorem telescoping_pow_sum (x a : F) (n : Nat) :
    mul (sub x a) (fSumRange n (fun j => mul (fPow x (n - 1 - j)) (fPow a j))) =
    sub (fPow x n) (fPow a n) := by
  induction n with
  | zero =>
    simp [fSumRange, fPow, mul_zero, sub_self]
  | succ m ih =>
    cases m with
    | zero =>
      simp [fSumRange, fPow, zero_add, one_mul, mul_one]
    | succ k =>
      have hnorm : ∀ j, k + 1 + 1 - 1 - j = k + 1 - j := fun j => by omega
      have hnorm_ih : ∀ j, k + 1 - 1 - j = k - j := fun j => by omega
      rw [fSumRange_congr (k + 2) _ (fun j => mul (fPow x (k + 1 - j)) (fPow a j)) (fun j _ => by rw [hnorm j])]
      rw [fSumRange_congr (k + 1) _ (fun j => mul (fPow x (k - j)) (fPow a j)) (fun j _ => by rw [hnorm_ih j])] at ih
      have hsplit :
          fSumRange (k + 2) (fun j => mul (fPow x (k + 1 - j)) (fPow a j)) =
          add (mul x (fSumRange (k + 1) (fun j => mul (fPow x (k - j)) (fPow a j))))
              (fPow a (k + 1)) := by
        rw [fSumRange_succ (k + 1)]
        have hlast : mul (fPow x (k + 1 - (k + 1))) (fPow a (k + 1)) = fPow a (k + 1) := by
          simp [Nat.sub_self, fPow, one_mul]
        rw [hlast]
        congr 1
        rw [← fSumRange_mul_left]
        apply fSumRange_congr
        intro j hj
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        rw [hsub, fPow_succ, mul_comm (fPow x (k - j)) x, mul_assoc]
      rw [hsplit, left_distrib]
      have hmid :
          mul (sub x a) (mul x (fSumRange (k + 1) (fun j => mul (fPow x (k - j)) (fPow a j)))) =
          mul x (sub (fPow x (k + 1)) (fPow a (k + 1))) := by
        rw [← mul_assoc, mul_comm (sub x a) x, mul_assoc, ih]
      rw [hmid, mul_sub, sub_mul]
      have hxp : mul x (fPow x (k + 1)) = fPow x (k + 2) := mul_comm x (fPow x (k + 1))
      have hap : mul a (fPow a (k + 1)) = fPow a (k + 2) := mul_comm a (fPow a (k + 1))
      rw [hxp, hap]
      unfold sub
      calc
        add (add (fPow x (k + 2)) (neg (mul x (fPow a (k + 1)))))
            (add (mul x (fPow a (k + 1))) (neg (fPow a (k + 2))))
          = add (fPow x (k + 2))
              (add (add (neg (mul x (fPow a (k + 1)))) (mul x (fPow a (k + 1))))
                   (neg (fPow a (k + 2)))) := by
              rw [add_assoc, ← add_assoc (neg (mul x (fPow a (k + 1))))]
        _ = add (fPow x (k + 2)) (add zero (neg (fPow a (k + 2)))) := by rw [neg_add]
        _ = add (fPow x (k + 2)) (neg (fPow a (k + 2))) := by rw [zero_add]

/-- Core Kronecker delta identity over ANY finite field `F` of order `q`:
`1 - ∑_{j=0}^{q-1} x^{q-1-j} a^j = (if x = a then 1 else 0)`. -/
theorem kronecker_delta_identity (x a : F) :
    sub one (fSumRange (qOrder F) (fun j => mul (fPow x (qOrder F - 1 - j)) (fPow a j))) =
    if x = a then one else zero := by
  by_cases hxa : x = a
  · subst hxa
    have hsum0 : fSumRange (qOrder F) (fun j => mul (fPow x (qOrder F - 1 - j)) (fPow x j)) = zero := by
      have hq3 : qOrder F ≥ 3 := order_ge_three
      by_cases hx0 : x = zero
      · subst hx0
        rw [fSumRange_congr (qOrder F) _ (fun _ => zero)]
        · exact fSumRange_zero _
        · intro j hj
          by_cases hj0 : j = 0
          · subst hj0
            have hpos : qOrder F - 1 - 0 > 0 := by omega
            rw [zero_fPow hpos, zero_mul]
          · have hjpos : j > 0 := Nat.pos_of_ne_zero hj0
            rw [zero_fPow hjpos, mul_zero]
      · have hpow_add : ∀ m n : Nat, mul (fPow x m) (fPow x n) = fPow x (m + n) := by
          intro m n
          induction n with
          | zero => simp [fPow, mul_one]
          | succ r ihr =>
            rw [fPow_succ, ← mul_assoc, ihr, ← Nat.add_assoc, fPow_succ]
        rw [fSumRange_congr (qOrder F) _ (fun _ => fPow x (qOrder F - 1))]
        · rw [fSumRange_const, fNatCast_order, zero_mul]
        · intro j hj
          rw [hpow_add]
          have hadd : qOrder F - 1 - j + j = qOrder F - 1 := by omega
          rw [hadd]
    rw [hsum0]
    unfold sub
    simp [neg_zero, add_zero]
  · simp only [hxa, ↓reduceIte]
    have hne : sub x a ≠ zero := fun h => hxa ((sub_eq_zero_iff x a).mp h)
    have ht := telescoping_pow_sum x a (qOrder F)
    rw [fPow_frobenius x, fPow_frobenius a] at ht
    have h1 : mul (sub x a) (fSumRange (qOrder F) (fun j => mul (fPow x (qOrder F - 1 - j)) (fPow a j)))
              = mul (sub x a) one := by
      rw [ht, mul_one]
    have hsum1 : fSumRange (qOrder F) (fun j => mul (fPow x (qOrder F - 1 - j)) (fPow a j)) = one :=
      mul_left_cancel hne h1
    rw [hsum1, sub_self]

/-! ## 3. Matrix-to-Moment Bridge and Collapse to a Quadratic Polynomial -/

theorem fPow_add (a : F) (m n : Nat) : fPow a (m + n) = mul (fPow a m) (fPow a n) := by
  induction n with
  | zero => simp [fPow, mul_one]
  | succ k ih =>
    rw [← Nat.add_assoc]
    show mul (fPow a (m + k)) a = mul (fPow a m) (mul (fPow a k) a)
    rw [ih, mul_assoc]

/-- Dimension `k = (q - 1) / 2` for Conjecture 2. -/
def conj2Dim (F : Type) [DecidableEq F] [OddFiniteField F] : Nat :=
  (qOrder F - 1) / 2

/-- Entry `(row, col)` of the `[q+1, (q-1)/2]_q` extended GRS generator matrix `G`
with evaluation points `F ∪ {∞}` (`Option F`) and multipliers `(v, v_inf)`:
- at `some a`: `v(a) * a^row`,
- at `none` (`∞`): `v_inf` if `row = k - 1`, else `0`. -/
def extGRSEntry (v : F → F) (v_inf : F) (row : Fin (conj2Dim F)) (col : Option F) : F :=
  match col with
  | some a => mul (v a) (fPow a row.val)
  | none => if row.val = conj2Dim F - 1 then v_inf else zero

/-- `(i, j)`-entry of the Euclidean Gram matrix `G G^T` for the `[q+1, (q-1)/2]_q`
extended GRS generator matrix `G`. -/
def extGRSGram (v : F → F) (v_inf : F) (i j : Fin (conj2Dim F)) : F :=
  add (fSumOver (fun a => mul (extGRSEntry v v_inf i (some a)) (extGRSEntry v v_inf j (some a))))
      (mul (extGRSEntry v v_inf i none) (extGRSEntry v v_inf j none))

/-- Direct matrix-level predicate: a `[q+1, (q-1)/2]_q` extended GRS code over `F`
with nonzero multipliers `(v, v_inf)` and Euclidean Gram matrix `G G^T = 0`. -/
structure ExtendedGRSMatrixSO (F : Type) [DecidableEq F] [OddFiniteField F] where
  v : F → F
  v_inf : F
  v_ne_zero : ∀ a : F, v a ≠ zero
  v_inf_ne_zero : v_inf ≠ zero
  gram_zero : ∀ i j : Fin (conj2Dim F), extGRSGram v v_inf i j = zero

/-- Extended GRS `[q+1, (q-1)/2]_q` moment equations:
- `∑_{α ∈ F} v(α)^2 α^s = 0` for all `s < q - 3` (vacuous when `q = 3`!),
- `∑_{α ∈ F} v(α)^2 α^{q-3} + v_inf^2 = 0`. -/
structure ExtendedGRSSelfOrthogonal (F : Type) [DecidableEq F] [OddFiniteField F] where
  v : F → F
  v_inf : F
  v_ne_zero : ∀ a : F, v a ≠ zero
  v_inf_ne_zero : v_inf ≠ zero
  orth_low : ∀ s : Nat, s < qOrder F - 3 →
    fSumOver (fun a => mul (mul (v a) (v a)) (fPow a s)) = zero
  orth_top :
    add (fSumOver (fun a => mul (mul (v a) (v a)) (fPow a (qOrder F - 3))))
        (mul v_inf v_inf) = zero

/-- **Matrix-to-Moment Bridge:**
The Euclidean Gram condition `G G^T = 0` for the `[q+1, (q-1)/2]_q` extended GRS
generator matrix implies the moment equations `orth_low` (`s < q - 3`, vacuous at `q = 3`)
and `orth_top` (`S_{q-3} + v_inf^2 = 0`). -/
def extendedGRSMatrixSO_to_moments (M : ExtendedGRSMatrixSO F) :
    ExtendedGRSSelfOrthogonal F := by
  have hq3 : qOrder F ≥ 3 := order_ge_three
  have hqodd : qOrder F % 2 = 1 := order_odd
  have hk_ge1 : conj2Dim F ≥ 1 := by unfold conj2Dim; omega
  have h2k : 2 * conj2Dim F = qOrder F - 1 := by unfold conj2Dim; omega
  have htop_exp : (conj2Dim F - 1) + (conj2Dim F - 1) = qOrder F - 3 := by omega
  have hterm : ∀ (i j : Fin (conj2Dim F)) (a : F),
      mul (extGRSEntry M.v M.v_inf i (some a)) (extGRSEntry M.v M.v_inf j (some a)) =
      mul (mul (M.v a) (M.v a)) (fPow a (i.val + j.val)) := by
    intro i j a
    unfold extGRSEntry
    rw [fPow_add]
    calc
      mul (mul (M.v a) (fPow a i.val)) (mul (M.v a) (fPow a j.val))
        = mul (M.v a) (mul (fPow a i.val) (mul (M.v a) (fPow a j.val))) := mul_assoc _ _ _
      _ = mul (M.v a) (mul (M.v a) (mul (fPow a i.val) (fPow a j.val))) := by
            congr 1; rw [← mul_assoc (fPow a i.val), mul_comm (fPow a i.val) (M.v a), mul_assoc]
      _ = mul (mul (M.v a) (M.v a)) (mul (fPow a i.val) (fPow a j.val)) := (mul_assoc _ _ _).symm
  refine
    { v := M.v
      v_inf := M.v_inf
      v_ne_zero := M.v_ne_zero
      v_inf_ne_zero := M.v_inf_ne_zero
      orth_low := ?_
      orth_top := ?_ }
  · intro s hs
    have hk_ge2 : conj2Dim F ≥ 2 := by omega
    by_cases hsk : s < conj2Dim F
    · let i : Fin (conj2Dim F) := ⟨s, hsk⟩
      let j : Fin (conj2Dim F) := ⟨0, by omega⟩
      have hgram := M.gram_zero i j
      unfold extGRSGram at hgram
      have hinf0 : extGRSEntry M.v M.v_inf j none = zero := by
        unfold extGRSEntry
        have hne : (0 : Nat) ≠ conj2Dim F - 1 := by omega
        simp [j, hne]
      rw [hinf0, mul_zero, add_zero] at hgram
      have heq_sum :
          fSumOver (fun a => mul (extGRSEntry M.v M.v_inf i (some a)) (extGRSEntry M.v M.v_inf j (some a))) =
          fSumOver (fun a => mul (mul (M.v a) (M.v a)) (fPow a s)) := by
        unfold fSumOver
        apply fSum_map_congr
        intro a _
        rw [hterm i j a]
        have hadd : i.val + j.val = s := by simp [i, j]
        rw [hadd]
      rw [← heq_sum]
      exact hgram
    · let i : Fin (conj2Dim F) := ⟨conj2Dim F - 1, by omega⟩
      let j : Fin (conj2Dim F) := ⟨s - (conj2Dim F - 1), by omega⟩
      have hgram := M.gram_zero i j
      unfold extGRSGram at hgram
      have hinf0 : extGRSEntry M.v M.v_inf j none = zero := by
        unfold extGRSEntry
        have hne : s - (conj2Dim F - 1) ≠ conj2Dim F - 1 := by omega
        simp [j, hne]
      rw [hinf0, mul_zero, add_zero] at hgram
      have heq_sum :
          fSumOver (fun a => mul (extGRSEntry M.v M.v_inf i (some a)) (extGRSEntry M.v M.v_inf j (some a))) =
          fSumOver (fun a => mul (mul (M.v a) (M.v a)) (fPow a s)) := by
        unfold fSumOver
        apply fSum_map_congr
        intro a _
        rw [hterm i j a]
        have hadd : i.val + j.val = s := by dsimp only [i, j]; omega
        rw [hadd]
      rw [← heq_sum]
      exact hgram
  · let i : Fin (conj2Dim F) := ⟨conj2Dim F - 1, by omega⟩
    have hgram := M.gram_zero i i
    unfold extGRSGram at hgram
    have hinf : extGRSEntry M.v M.v_inf i none = M.v_inf := by
      unfold extGRSEntry
      simp [i]
    rw [hinf] at hgram
    have heq_sum :
        fSumOver (fun a => mul (extGRSEntry M.v M.v_inf i (some a)) (extGRSEntry M.v M.v_inf i (some a))) =
        fSumOver (fun a => mul (mul (M.v a) (M.v a)) (fPow a (qOrder F - 3))) := by
      unfold fSumOver
      apply fSum_map_congr
      intro a _
      rw [hterm i i a, show i.val + i.val = qOrder F - 3 from htop_exp]
    rw [← heq_sum]
    exact hgram

/-- Any self-orthogonal `[q+1, (q-1)/2]_q` extended GRS code forces `v(x)^2` to be
a quadratic polynomial `v_inf^2 * x^2 + c1 * x + c0` on all of `F`. -/
theorem weights_are_quadratic (C : ExtendedGRSSelfOrthogonal F) :
    ∃ c1 c0 : F, ∀ x : F,
      mul (C.v x) (C.v x) =
      add (add (mul (mul C.v_inf C.v_inf) (mul x x)) (mul c1 x)) c0 := by
  let w : F → F := fun a => mul (C.v a) (C.v a)
  let S : Nat → F := fun j => fSumOver (fun a => mul (w a) (fPow a j))
  let c1 : F := neg (S (qOrder F - 2))
  let c0 : F := sub (fSumOver w) (S (qOrder F - 1))
  refine ⟨c1, c0, ?_⟩
  intro x
  have hw_delta :
      w x = fSumOver (fun a => mul (w a)
        (sub one (fSumRange (qOrder F) (fun j => mul (fPow x (qOrder F - 1 - j)) (fPow a j))))) := by
    have h1 :
        fSumOver (fun a => mul (w a) (if x = a then one else zero)) = w x := by
      unfold fSumOver
      rw [fSum_map_congr elems _ (fun a => if x = a then w a else zero)]
      · exact fSum_map_ite_eq elems elems_nodup x (elems_complete x) w
      · intro a _
        by_cases hxa : x = a
        · simp [hxa, mul_one]
        · simp [hxa, mul_zero]
    rw [← h1]
    unfold fSumOver
    apply fSum_map_congr
    intro a _
    rw [kronecker_delta_identity x a]
  have hq3 : qOrder F ≥ 3 := order_ge_three
  have hexpand :
      w x = sub (fSumOver w)
                (fSumRange (qOrder F) (fun j => mul (fPow x (qOrder F - 1 - j)) (S j))) := by
    rw [hw_delta]
    unfold fSumOver
    rw [fSum_map_congr elems _
          (fun a => sub (w a) (fSumRange (qOrder F)
            (fun j => mul (fPow x (qOrder F - 1 - j)) (mul (w a) (fPow a j)))))]
    · rw [fSum_map_sub]
      congr 1
      rw [fSum_swap_range]
      apply fSumRange_congr
      intro j _
      rw [fSum_map_mul_left]
      rfl
    · intro a _
      rw [mul_sub, mul_one]
      congr 1
      rw [← fSumRange_mul_left]
      apply fSumRange_congr
      intro j _
      rw [← mul_assoc, mul_comm (w a) (fPow x (qOrder F - 1 - j)), mul_assoc]
  have hq_eq : qOrder F = (qOrder F - 3) + 3 := by omega
  have hsum_split :
      fSumRange (qOrder F) (fun j => mul (fPow x (qOrder F - 1 - j)) (S j)) =
      add (add (add (fSumRange (qOrder F - 3) (fun j => mul (fPow x (qOrder F - 1 - j)) (S j)))
                    (mul (fPow x 2) (S (qOrder F - 3))))
               (mul (fPow x 1) (S (qOrder F - 2))))
          (mul (fPow x 0) (S (qOrder F - 1))) := by
    let g : Nat → F := fun j => mul (fPow x (qOrder F - 1 - j)) (S j)
    have hsplit3 : fSumRange (qOrder F) g =
        add (add (add (fSumRange (qOrder F - 3) g) (g (qOrder F - 3)))
                 (g (qOrder F - 3 + 1)))
            (g (qOrder F - 3 + 2)) := by
      conv => lhs; rw [hq_eq]
      rfl
    rw [hsplit3]
    dsimp only [g]
    have e1 : qOrder F - 1 - (qOrder F - 3) = 2 := by omega
    have e2 : qOrder F - 1 - (qOrder F - 3 + 1) = 1 := by omega
    have e3 : qOrder F - 1 - (qOrder F - 3 + 2) = 0 := by omega
    have i2 : qOrder F - 3 + 1 = qOrder F - 2 := by omega
    have i3 : qOrder F - 3 + 2 = qOrder F - 1 := by omega
    rw [e1, e2, e3, i2, i3]
  have hprefix_zero :
      fSumRange (qOrder F - 3) (fun j => mul (fPow x (qOrder F - 1 - j)) (S j)) = zero := by
    rw [fSumRange_congr (qOrder F - 3) _ (fun _ => zero)]
    · exact fSumRange_zero _
    · intro j hj
      have hSj : S j = zero := C.orth_low j hj
      rw [hSj, mul_zero]
  have hStop : S (qOrder F - 3) = neg (mul C.v_inf C.v_inf) := by
    have h := C.orth_top
    rw [add_comm] at h
    exact neg_eq_of_add_eq_zero h
  show w x = _
  rw [hexpand, hsum_split, hprefix_zero, zero_add, hStop,
      fPow_two, fPow_one, fPow_zero, one_mul]
  dsimp only [c1, c0]
  unfold sub
  rw [neg_add_distrib, neg_add_distrib, mul_neg, neg_neg,
      mul_comm (mul x x) (mul C.v_inf C.v_inf),
      ← mul_neg, mul_comm x (neg (S (qOrder F - 2)))]
  calc
    add (fSumOver w)
        (add (add (mul (mul C.v_inf C.v_inf) (mul x x)) (mul (neg (S (qOrder F - 2))) x))
             (neg (S (qOrder F - 1))))
      = add (add (mul (mul C.v_inf C.v_inf) (mul x x)) (mul (neg (S (qOrder F - 2))) x))
            (add (fSumOver w) (neg (S (qOrder F - 1)))) := by
        rw [← add_assoc (fSumOver w),
            add_comm (fSumOver w)
              (add (mul (mul C.v_inf C.v_inf) (mul x x)) (mul (neg (S (qOrder F - 2))) x)),
            add_assoc]

/-! ## 4. Completing the Square and Cardinality Contradiction -/

/-- Completing the square gives a shift `d : F` such that `y^2 + d` is a nonzero
square for EVERY `y : F`. -/
theorem shifted_squares_all_nonzero_squares (C : ExtendedGRSSelfOrthogonal F) :
    ∃ d : F, ∀ y : F, ∃ z : F, z ≠ zero ∧ add (mul y y) d = mul z z := by
  obtain ⟨c1, c0, hquad⟩ := weights_are_quadratic C
  let two : F := add one one
  have htwo : two ≠ zero := two_ne_zero
  let a : F := mul C.v_inf C.v_inf
  have ha : a ≠ zero := mul_ne_zero C.v_inf_ne_zero C.v_inf_ne_zero
  let h : F := mul c1 (inv (mul two a))
  let d : F := sub (mul c0 (inv a)) (mul h h)
  refine ⟨d, ?_⟩
  intro y
  let x : F := sub y h
  refine ⟨mul (C.v x) (inv C.v_inf), mul_ne_zero (C.v_ne_zero x) (inv_ne_zero C.v_inf_ne_zero), ?_⟩
  have h2ah : mul (mul two a) h = c1 := by
    show mul (mul two a) (mul c1 (inv (mul two a))) = c1
    rw [mul_comm c1, ← mul_assoc, mul_inv (mul two a) (mul_ne_zero htwo ha), one_mul]
  have hy_eq : y = add x h := by
    show y = add (sub y h) h
    unfold sub
    rw [add_assoc, neg_add, add_zero]
  have hmul_a : mul a (add (mul y y) d) = mul (C.v x) (C.v x) := by
    rw [hquad x]
    have ha_d : mul a d = sub c0 (mul a (mul h h)) := by
      show mul a (sub (mul c0 (inv a)) (mul h h)) = sub c0 (mul a (mul h h))
      rw [mul_sub]
      congr 1
      rw [mul_comm c0 (inv a), ← mul_assoc, mul_inv a ha, one_mul]
    have hy2 : mul y y = add (add (mul x x) (mul two (mul h x))) (mul h h) := by
      conv => lhs; rw [hy_eq]
      rw [right_distrib, left_distrib, left_distrib]
      have h2hx : mul two (mul h x) = add (mul x h) (mul h x) := by
        show mul (add one one) (mul h x) = add (mul x h) (mul h x)
        rw [right_distrib, one_mul, mul_comm x h]
      rw [h2hx]
      calc
        add (add (mul x x) (mul x h)) (add (mul h x) (mul h h))
          = add (mul x x) (add (mul x h) (add (mul h x) (mul h h))) := add_assoc _ _ _
        _ = add (mul x x) (add (add (mul x h) (mul h x)) (mul h h)) := by
              rw [← add_assoc (mul x h)]
        _ = add (add (mul x x) (add (mul x h) (mul h x))) (mul h h) := (add_assoc _ _ _).symm
    have ha_2hx : mul a (mul two (mul h x)) = mul c1 x := by
      calc
        mul a (mul two (mul h x))
          = mul (mul a two) (mul h x) := (mul_assoc _ _ _).symm
        _ = mul (mul two a) (mul h x) := by rw [mul_comm a two]
        _ = mul (mul (mul two a) h) x := (mul_assoc _ _ _).symm
        _ = mul c1 x := by rw [h2ah]
    rw [left_distrib, ha_d, hy2, left_distrib, left_distrib, ha_2hx]
    unfold sub
    calc
      add (add (add (mul a (mul x x)) (mul c1 x)) (mul a (mul h h)))
          (add c0 (neg (mul a (mul h h))))
        = add (add (mul a (mul x x)) (mul c1 x))
              (add (mul a (mul h h)) (add c0 (neg (mul a (mul h h))))) := add_assoc _ _ _
      _ = add (add (mul a (mul x x)) (mul c1 x))
              (add c0 (add (mul a (mul h h)) (neg (mul a (mul h h))))) := by
            congr 1
            rw [← add_assoc (mul a (mul h h)), add_comm (mul a (mul h h)) c0, add_assoc]
      _ = add (add (mul a (mul x x)) (mul c1 x)) (add c0 zero) := by rw [add_neg]
      _ = add (add (mul a (mul x x)) (mul c1 x)) c0 := by rw [add_zero]
  apply mul_left_cancel ha
  rw [hmul_a]
  show mul (C.v x) (C.v x) = mul (mul C.v_inf C.v_inf) (mul (mul (C.v x) (inv C.v_inf)) (mul (C.v x) (inv C.v_inf)))
  calc
    mul (C.v x) (C.v x)
      = mul (mul (C.v x) one) (mul (C.v x) one) := by rw [mul_one]
    _ = mul (mul (C.v x) (mul C.v_inf (inv C.v_inf)))
            (mul (C.v x) (mul C.v_inf (inv C.v_inf))) := by
          rw [mul_inv C.v_inf C.v_inf_ne_zero]
    _ = mul (mul C.v_inf (mul (C.v x) (inv C.v_inf)))
            (mul C.v_inf (mul (C.v x) (inv C.v_inf))) := by
          have hre : mul (C.v x) (mul C.v_inf (inv C.v_inf)) =
                     mul C.v_inf (mul (C.v x) (inv C.v_inf)) := by
            rw [← mul_assoc, mul_comm (C.v x) C.v_inf, mul_assoc]
          rw [hre]
    _ = mul (mul C.v_inf C.v_inf)
            (mul (mul (C.v x) (inv C.v_inf)) (mul (C.v x) (inv C.v_inf))) := by
          rw [mul_assoc,
              ← mul_assoc (mul (C.v x) (inv C.v_inf)) C.v_inf,
              mul_comm (mul (C.v x) (inv C.v_inf)) C.v_inf,
              mul_assoc C.v_inf, ← mul_assoc C.v_inf]

/-! ### Self-contained list deduplication and pigeonhole lemmas -/

def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: t => if a ∈ t then dedup t else a :: dedup t

theorem mem_dedup {α : Type} [DecidableEq α] (l : List α) (x : α) :
    x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a t ih =>
    unfold dedup
    by_cases hat : a ∈ t
    · simp only [hat, ↓reduceIte, ih, List.mem_cons]
      constructor
      · intro h; exact Or.inr h
      · intro h; rcases h with rfl | ht; exact hat; exact ht
    · simp only [hat, ↓reduceIte, List.mem_cons, ih]

theorem nodup_dedup {α : Type} [DecidableEq α] (l : List α) : (dedup l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    unfold dedup
    by_cases hat : a ∈ t
    · simp only [hat, ↓reduceIte]; exact ih
    · simp only [hat, ↓reduceIte]
      exact List.nodup_cons.mpr ⟨fun h => hat ((mem_dedup t a).mp h), ih⟩

theorem not_mem_erase_of_nodup {α : Type} [DecidableEq α] (l : List α) (a : α) (h : l.Nodup) :
    a ∉ l.erase a := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have ⟨hx, ht⟩ := List.nodup_cons.mp h
    by_cases hxa : x = a
    · subst hxa
      simp [List.erase_cons_head, hx]
    · have hbeq : (x == a) = false := beq_false_of_ne hxa
      have hne_ax : a ≠ x := fun h => hxa h.symm
      have herase : (x :: t).erase a = x :: t.erase a := by
        simp [hbeq]
      rw [herase, List.mem_cons]
      intro hmem
      rcases hmem with h1 | h2
      · exact hne_ax h1
      · exact ih ht h2

theorem nodup_sublist_length_le {α : Type} [DecidableEq α] (l1 l2 : List α)
    (h1 : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have ⟨ha_not_mem, ht_nodup⟩ := List.nodup_cons.mp h1
    have ha_in_l2 : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hlen_erase : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha_in_l2]
      have hpos : l2.length ≥ 1 := List.length_pos_of_mem ha_in_l2
      omega
    have hsub_t : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun he => ha_not_mem (he ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih (l2.erase a) ht_nodup hsub_t
    simp only [List.length_cons]
    omega

/-- **Main Theorem (Theorem 2.1 — Conjecture 2 for Extended GRS Codes):**
For ANY finite field `F` of odd characteristic and order `q ≥ 3`, there does NOT
exist a Euclidean self-orthogonal `[q+1, (q-1)/2]` extended GRS code over `F`.

Proof: Let `S_nz` be the set of nonzero squares in `F`. Since `0 ∉ S_nz`,
`S_all = {0} ∪ S_nz` has cardinality `|S_nz| + 1`. By `shifted_squares_all_nonzero_squares`,
the bijection `t ↦ t + d` maps `S_all` into `S_nz`, forcing `|S_nz| + 1 ≤ |S_nz|`,
contradiction. -/
theorem no_self_orthogonal_extended_grs (F : Type) [DecidableEq F] [OddFiniteField F] :
    ExtendedGRSSelfOrthogonal F → False := by
  intro C
  obtain ⟨d, hd⟩ := shifted_squares_all_nonzero_squares C
  let nz := (elems (F := F)).erase zero
  have hnz_ne0 : ∀ x ∈ nz, x ≠ zero := by
    intro x hx h0
    subst h0
    exact not_mem_erase_of_nodup elems zero elems_nodup hx
  let sq : F → F := fun x => mul x x
  let S_nz := dedup (nz.map sq)
  have hzero_not_in_Snz : zero ∉ S_nz := by
    intro hmem
    have hmap := (mem_dedup _ zero).mp hmem
    obtain ⟨x, hx_nz, hx_sq⟩ := List.mem_map.mp hmap
    rcases mul_eq_zero_iff.mp hx_sq with h0 | h0
    · exact hnz_ne0 x hx_nz h0
    · exact hnz_ne0 x hx_nz h0
  let S_all := zero :: S_nz
  have hSall_nd : S_all.Nodup := List.nodup_cons.mpr ⟨hzero_not_in_Snz, nodup_dedup _⟩
  let shift : F → F := fun t => add t d
  have hshift_inj : ∀ a b : F, shift a = shift b → a = b := fun _ _ h => add_right_cancel h
  have hshift_nd : (S_all.map shift).Nodup := by
    have hgen : ∀ l : List F, l.Nodup → (l.map shift).Nodup := by
      intro l hnd
      induction l with
      | nil => exact List.nodup_nil
      | cons u rest ih =>
        have ⟨hu, hrest⟩ := List.nodup_cons.mp hnd
        apply List.nodup_cons.mpr
        refine ⟨?_, ih hrest⟩
        intro hmem
        obtain ⟨v, hv, heq⟩ := List.mem_map.mp hmem
        exact hu (hshift_inj v u heq ▸ hv)
    exact hgen S_all hSall_nd
  have hshift_sub : ∀ w ∈ S_all.map shift, w ∈ S_nz := by
    intro w hw
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
    have ht_sq : ∃ y : F, t = mul y y := by
      rcases List.mem_cons.mp ht with rfl | ht_nz
      · exact ⟨zero, (mul_zero zero).symm⟩
      · obtain ⟨y, _, hy_eq⟩ := List.mem_map.mp ((mem_dedup _ t).mp ht_nz)
        exact ⟨y, hy_eq.symm⟩
    obtain ⟨y, rfl⟩ := ht_sq
    obtain ⟨z, hz0, hzd⟩ := hd y
    show add (mul y y) d ∈ S_nz
    rw [hzd]
    exact (mem_dedup _ _).mpr (List.mem_map.mpr
      ⟨z, (List.mem_erase_of_ne hz0).mpr (elems_complete z), rfl⟩)
  have hle : (S_all.map shift).length ≤ S_nz.length :=
    nodup_sublist_length_le _ _ hshift_nd hshift_sub
  have hlen_eq : (S_all.map shift).length = S_nz.length + 1 := by
    simp [S_all]
  omega

/-- **Main Theorem (Matrix Form, Theorem 2.1 — Conjecture 2 for Extended GRS Codes):**
For ANY finite field `F` of odd order `q ≥ 3`, there do not exist nonzero multipliers
`(v, v_inf)` such that the `[q+1, (q-1)/2]_q` extended GRS generator matrix satisfies
`G G^T = 0`. -/
theorem no_self_orthogonal_extended_grs_matrix (F : Type) [DecidableEq F] [OddFiniteField F] :
    ExtendedGRSMatrixSO F → False :=
  fun M => no_self_orthogonal_extended_grs F (extendedGRSMatrixSO_to_moments M)

end FieldAlgebra

/-! ## 5. Concrete Instantiations for `F_3`, `F_7`, and `F_9` -/

/-- Prime field `F_3 = Fin 3` (regression test for the `q = 3`, `k = 1` boundary case). -/
abbrev GF3 := Fin 3

def gf3Inv (a : GF3) : GF3 :=
  match a.val with
  | 1 => 1 | 2 => 2 | _ => 0

instance : OddFiniteField GF3 where
  zero := 0
  one := 1
  add a b := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg a := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  inv := gf3Inv
  add_comm := by decide
  add_assoc := by decide
  zero_add := by decide
  add_neg := by decide
  mul_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv := by decide
  two_ne_zero := by decide
  elems := [0, 1, 2]
  elems_nodup := by decide
  elems_complete := by decide
  order_odd := by decide
  order_ge_three := by decide
  frobenius_id := by decide
  char_div_order := by decide

/-- Regression check at `q = 3`: the low-moment range `s < q - 3` is genuinely empty,
and the matrix Gram condition is simply the single equation `∑_{a ∈ F_3} v(a)^2 + v_inf^2 = 0`. -/
theorem q3_orth_low_vacuous : ∀ s : Nat, ¬ (s < qOrder GF3 - 3) := by
  intro s hs
  change s < 3 - 3 at hs
  omega

theorem q3_matrix_single_gram_eq (v : GF3 → GF3) (v_inf : GF3) :
    (∀ i j : Fin (conj2Dim GF3), extGRSGram v v_inf i j = (0 : GF3)) ↔
    OddFiniteField.add (fSumOver (fun a : GF3 => OddFiniteField.mul (v a) (v a)))
      (OddFiniteField.mul v_inf v_inf) = (0 : GF3) := by
  have hk1 : conj2Dim GF3 = 1 := rfl
  constructor
  · intro h
    have h0 := h ⟨0, by omega⟩ ⟨0, by omega⟩
    unfold extGRSGram extGRSEntry at h0
    have hrew : fSumOver (fun a : GF3 =>
        OddFiniteField.mul (OddFiniteField.mul (v a) (fPow a 0))
                           (OddFiniteField.mul (v a) (fPow a 0))) =
        fSumOver (fun a : GF3 => OddFiniteField.mul (v a) (v a)) := by
      unfold fSumOver
      apply fSum_map_congr
      intro a _
      simp [fPow, mul_one]
    simp only [hk1] at h0
    rw [hrew] at h0
    exact h0
  · intro h i j
    have hi_lt : i.val < 1 := i.isLt
    have hj_lt : j.val < 1 := j.isLt
    have hi : i.val = 0 := by omega
    have hj : j.val = 0 := by omega
    unfold extGRSGram extGRSEntry
    simp only [hi, hj, hk1, ↓reduceIte]
    have hrew : fSumOver (fun a : GF3 =>
        OddFiniteField.mul (OddFiniteField.mul (v a) (fPow a 0))
                           (OddFiniteField.mul (v a) (fPow a 0))) =
        fSumOver (fun a : GF3 => OddFiniteField.mul (v a) (v a)) := by
      unfold fSumOver
      apply fSum_map_congr
      intro a _
      simp [fPow, mul_one]
    rw [hrew]
    exact h

/-- Prime field `F_7 = Fin 7`. -/
abbrev GF7 := Fin 7

def gf7Inv (a : GF7) : GF7 :=
  match a.val with
  | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | 6 => 6 | _ => 0

instance : OddFiniteField GF7 where
  zero := 0
  one := 1
  add a b := ⟨(a.val + b.val) % 7, Nat.mod_lt _ (by decide)⟩
  neg a := ⟨(7 - a.val) % 7, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 7, Nat.mod_lt _ (by decide)⟩
  inv := gf7Inv
  add_comm := by decide
  add_assoc := by decide
  zero_add := by decide
  add_neg := by decide
  mul_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv := by decide
  two_ne_zero := by decide
  elems := [0, 1, 2, 3, 4, 5, 6]
  elems_nodup := by decide
  elems_complete := by decide
  order_odd := by decide
  order_ge_three := by decide
  frobenius_id := by decide
  char_div_order := by decide

/-- Non-prime odd field `F_9 = F_3[i]/(i^2 + 1)`, encoded as `Fin 9` via `3 * b + a` for `a + b*i`. -/
abbrev GF9 := Fin 9

def gf9Mk (a b : Nat) : GF9 :=
  ⟨(b % 3) * 3 + (a % 3), by omega⟩

def gf9Add (x y : GF9) : GF9 :=
  gf9Mk (x.val % 3 + y.val % 3) (x.val / 3 + y.val / 3)

def gf9Neg (x : GF9) : GF9 :=
  gf9Mk (3 - x.val % 3) (3 - x.val / 3)

def gf9Mul (x y : GF9) : GF9 :=
  let a := x.val % 3; let b := x.val / 3
  let c := y.val % 3; let d := y.val / 3
  gf9Mk (a * c + 2 * b * d) (a * d + b * c)

def gf9Inv (x : GF9) : GF9 :=
  let a := x.val % 3; let b := x.val / 3
  let norm := (a * a + b * b) % 3
  let ninv := if norm == 1 then 1 else if norm == 2 then 2 else 0
  gf9Mk (a * ninv) ((3 - b) * ninv)

instance : OddFiniteField GF9 where
  zero := 0
  one := 1
  add := gf9Add
  neg := gf9Neg
  mul := gf9Mul
  inv := gf9Inv
  add_comm := by decide
  add_assoc := by decide
  zero_add := by decide
  add_neg := by decide
  mul_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv := by decide
  two_ne_zero := by decide
  elems := [0, 1, 2, 3, 4, 5, 6, 7, 8]
  elems_nodup := by decide
  elems_complete := by decide
  order_odd := by decide
  order_ge_three := by decide
  frobenius_id := by decide
  char_div_order := by decide

theorem no_extended_grs_F3 : ExtendedGRSMatrixSO GF3 → False :=
  no_self_orthogonal_extended_grs_matrix GF3

theorem no_extended_grs_F7 : ExtendedGRSMatrixSO GF7 → False :=
  no_self_orthogonal_extended_grs_matrix GF7

theorem no_extended_grs_F9 : ExtendedGRSMatrixSO GF9 → False :=
  no_self_orthogonal_extended_grs_matrix GF9

end SelfOrthogonalMDS

#print axioms SelfOrthogonalMDS.extendedGRSMatrixSO_to_moments
#print axioms SelfOrthogonalMDS.no_self_orthogonal_extended_grs
#print axioms SelfOrthogonalMDS.no_self_orthogonal_extended_grs_matrix
#print axioms SelfOrthogonalMDS.q3_orth_low_vacuous
#print axioms SelfOrthogonalMDS.q3_matrix_single_gram_eq
#print axioms SelfOrthogonalMDS.no_extended_grs_F3
#print axioms SelfOrthogonalMDS.no_extended_grs_F7
#print axioms SelfOrthogonalMDS.no_extended_grs_F9
