/-!
# Formal Proof of the Augmented Sombor Index Turán Conjecture
# (Xu–Das–Bera Conjecture 4.1, arXiv:2606.26509, July 2026)

Standalone pure Lean 4 formalization (zero external dependencies, zero `sorry`,
zero `native_decide`, standard Lean 4 kernel axioms only).

## Mathematical Statement

For a simple graph `G` on `n ≥ 3` vertices containing no isolated edge (i.e., no
component isomorphic to `P_2`, equivalently `d(u) + d(v) ≥ 3` for every edge `uv`),
the **Augmented Sombor index** is defined as:

  `ASO(G) = ∑_{uv ∈ E(G)} √((d(u)² + d(v)²) / (d(u) + d(v) - 2))`.

Let `k ≥ 2` and let `T_n(k)` be the Turán graph of order `n` (the complete
`k`-partite graph whose part sizes differ by at most `1`).

**Theorem (`xu_das_bera_conjecture_4_1`):**
For every `n ≥ 3`, `k ≥ 2`, every linearly ordered commutative field `K` with
nonnegative square roots (in particular `ℝ`), every `k`-partite simple graph `G`
of order `n` containing no isolated edge, and every Turán graph `T` of order `n`
with `k` parts:
  1. `ASO(G) ≤ ASO(T)`, and
  2. `ASO(G) = ASO(T) ↔ IsTuranGraph k G`.

We also prove the corrected exact closed-form formula `turan_aso_formula` for
`ASO(T_n(k))` in terms of `q = n / k` and `r = n % k`.
-/

namespace ASOTuran

/-! ## Section 1: Linearly Ordered Commutative Field with Square Roots -/

/-- A linearly ordered commutative field equipped with a nonnegative square-root
    operation (modeled by `ℝ` and any real closed field). -/
class OrdSqrtField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  sqrt : K → K
  le : K → K → Prop
  lt : K → K → Prop
  add_comm : ∀ a b : K, add a b = add b a
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_comm : ∀ a b : K, mul a b = mul b a
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  le_refl : ∀ a : K, le a a
  le_trans : ∀ a b c : K, le a b → le b c → le a c
  le_antisymm : ∀ a b : K, le a b → le b a → a = b
  le_total : ∀ a b : K, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : K, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c : K, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : K, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ a b : K, lt zero a → lt zero b → lt zero (mul a b)
  zero_lt_one : lt zero one
  sqrt_nonneg : ∀ a : K, le zero a → le zero (sqrt a)
  sqrt_mul_self : ∀ a : K, le zero a → mul (sqrt a) (sqrt a) = a

section FieldTheory

variable {K : Type} [F : OrdSqrtField K]

def ofNatF : Nat → K
  | 0 => F.zero
  | n + 1 => F.add (ofNatF n) F.one

def ofIntF : Int → K
  | Int.ofNat n => ofNatF n
  | Int.negSucc n => F.neg (ofNatF (n + 1))

scoped instance : Add K := ⟨F.add⟩
scoped instance : Neg K := ⟨F.neg⟩
scoped instance : Sub K := ⟨fun a b => F.add a (F.neg b)⟩
scoped instance : Mul K := ⟨F.mul⟩
scoped instance : Div K := ⟨fun a b => F.mul a (F.inv b)⟩
scoped instance : LE K := ⟨F.le⟩
scoped instance : LT K := ⟨F.lt⟩

@[simp] theorem ofNatF_zero : (ofNatF 0 : K) = F.zero := rfl
theorem ofNatF_one : (ofNatF 1 : K) = F.one := F.zero_add F.one
theorem ofNatF_succ (n : Nat) : (ofNatF (n + 1) : K) = ofNatF n + F.one := rfl

theorem add_commF (a b : K) : a + b = b + a := F.add_comm a b
theorem add_assocF (a b c : K) : a + b + c = a + (b + c) := F.add_assoc a b c
theorem zero_addF (a : K) : F.zero + a = a := F.zero_add a
theorem add_zeroF (a : K) : a + F.zero = a := by rw [add_commF, zero_addF]
theorem add_left_negF (a : K) : -a + a = F.zero := F.add_left_neg a
theorem add_right_negF (a : K) : a + -a = F.zero := by rw [add_commF, add_left_negF]
theorem mul_commF (a b : K) : a * b = b * a := F.mul_comm a b
theorem mul_assocF (a b c : K) : a * b * c = a * (b * c) := F.mul_assoc a b c
theorem one_mulF (a : K) : F.one * a = a := F.one_mul a
theorem mul_oneF (a : K) : a * F.one = a := by rw [mul_commF, one_mulF]
theorem left_distribF (a b c : K) : a * (b + c) = a * b + a * c := F.left_distrib a b c
theorem right_distribF (a b c : K) : (a + b) * c = a * c + b * c := by
  change F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
theorem mul_inv_cancelF (a : K) (ha : a ≠ F.zero) : a * F.inv a = F.one := F.mul_inv_cancel a ha
theorem lt_iff_le_not_leF (a b : K) : a < b ↔ a ≤ b ∧ ¬ b ≤ a := F.lt_iff_le_not_le a b

theorem sub_eq_add_negF (a b : K) : a - b = a + -b := rfl
theorem div_eq_mul_invF (a b : K) : a / b = a * F.inv b := rfl

theorem add_left_cancelF {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (F.add (-a)) h
  rw [← add_assocF, ← add_assocF, add_left_negF, zero_addF, zero_addF] at h1
  exact h1

theorem add_right_cancelF {a b c : K} (h : a + c = b + c) : a = b := by
  rw [add_commF a c, add_commF b c] at h
  exact add_left_cancelF h

theorem neg_zeroF : -(F.zero : K) = F.zero := by
  apply add_left_cancelF (a := (F.zero : K))
  rw [add_right_negF, zero_addF]

theorem neg_negF (a : K) : -(-a) = a := by
  apply add_left_cancelF (a := -a)
  rw [add_right_negF, add_left_negF]

theorem neg_addF (a b : K) : -(a + b) = -a + -b := by
  apply add_left_cancelF (a := a + b)
  rw [add_right_negF]
  symm
  calc (a + b) + (-a + -b)
      = (a + -a) + (b + -b) := by
          rw [add_assocF, ← add_assocF b (-a), add_commF b (-a), add_assocF (-a) b, ← add_assocF]
    _ = F.zero := by rw [add_right_negF, add_right_negF, zero_addF]

theorem mul_zeroF (a : K) : a * F.zero = F.zero := by
  apply add_left_cancelF (a := a * F.zero)
  rw [← left_distribF, zero_addF, add_zeroF]

theorem zero_mulF (a : K) : F.zero * a = F.zero := by rw [mul_commF, mul_zeroF]

theorem mul_negF (a b : K) : a * (-b) = -(a * b) := by
  apply add_left_cancelF (a := a * b)
  rw [← left_distribF, add_right_negF, mul_zeroF, add_right_negF]

theorem neg_mulF (a b : K) : (-a) * b = -(a * b) := by
  rw [mul_commF, mul_negF, mul_commF]

theorem sub_selfF (a : K) : a - a = F.zero := add_right_negF a
theorem sub_zeroF (a : K) : a - F.zero = a := by rw [sub_eq_add_negF, neg_zeroF, add_zeroF]
theorem zero_subF (a : K) : F.zero - a = -a := by rw [sub_eq_add_negF, zero_addF]

theorem sub_add_cancelF (a b : K) : (a - b) + b = a := by
  rw [sub_eq_add_negF, add_assocF, add_left_negF, add_zeroF]

theorem add_sub_cancelF (a b : K) : (a + b) - b = a := by
  rw [sub_eq_add_negF, add_assocF, add_right_negF, add_zeroF]

theorem mul_subF (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_negF, left_distribF, mul_negF, sub_eq_add_negF]

theorem sub_mulF (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_negF, right_distribF, neg_mulF, sub_eq_add_negF]

theorem neg_subF (a b : K) : -(a - b) = b - a := by
  rw [sub_eq_add_negF, neg_addF, neg_negF, add_commF, ← sub_eq_add_negF]

theorem sub_eq_iff_eq_addF {a b c : K} : a - b = c ↔ a = c + b := by
  constructor
  · intro h; rw [← h, sub_add_cancelF]
  · intro h; rw [h, add_sub_cancelF]

-- Order lemmas
theorem le_reflF (a : K) : a ≤ a := F.le_refl a
theorem le_transF {a b c : K} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := F.le_trans a b c h1 h2
theorem le_antisymmF {a b : K} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := F.le_antisymm a b h1 h2
theorem le_of_ltF {a b : K} (h : a < b) : a ≤ b := (lt_iff_le_not_leF a b).1 h |>.1
theorem ne_of_ltF {a b : K} (h : a < b) : a ≠ b := by
  intro heq; subst heq; exact ((lt_iff_le_not_leF a a).1 h).2 (le_reflF a)
theorem ne_of_gtF {a b : K} (h : a < b) : b ≠ a := (ne_of_ltF h).symm
theorem lt_irreflF (a : K) : ¬ (a < a) := fun h => ne_of_ltF h rfl

theorem lt_of_lt_of_leF {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_le_not_leF] at h1 ⊢
  exact ⟨le_transF h1.1 h2, fun hca => h1.2 (le_transF h2 hca)⟩

theorem lt_of_le_of_ltF {a b c : K} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_leF] at h2 ⊢
  exact ⟨le_transF h1 h2.1, fun hca => h2.2 (le_transF hca h1)⟩

theorem lt_transF {a b c : K} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_leF h1 (le_of_ltF h2)

theorem add_le_add_leftF {a b : K} (h : a ≤ b) (c : K) : c + a ≤ c + b :=
  F.add_le_add_left a b c h

theorem add_le_add_rightF {a b : K} (h : a ≤ b) (c : K) : a + c ≤ b + c := by
  rw [add_commF a c, add_commF b c]; exact add_le_add_leftF h c

theorem add_le_addF {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_transF (add_le_add_rightF h1 c) (add_le_add_leftF h2 b)

theorem add_lt_add_leftF {a b : K} (h : a < b) (c : K) : c + a < c + b := by
  rw [lt_iff_le_not_leF] at h ⊢
  refine ⟨add_le_add_leftF h.1 c, fun hcb => h.2 ?_⟩
  have h1 := add_le_add_leftF hcb (-c)
  rw [← add_assocF, ← add_assocF, add_left_negF, zero_addF, zero_addF] at h1
  exact h1

theorem add_lt_add_rightF {a b : K} (h : a < b) (c : K) : a + c < b + c := by
  rw [add_commF a c, add_commF b c]; exact add_lt_add_leftF h c

theorem add_lt_add_of_le_of_ltF {a b c d : K} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  lt_of_le_of_ltF (add_le_add_rightF h1 c) (add_lt_add_leftF h2 b)

theorem add_lt_add_of_lt_of_leF {a b c d : K} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  lt_of_lt_of_leF (add_lt_add_rightF h1 c) (add_le_add_leftF h2 b)

theorem add_posF {a b : K} (ha : F.zero < a) (hb : F.zero < b) : F.zero < a + b := by
  have := add_lt_add_of_lt_of_leF ha (le_of_ltF hb)
  rwa [zero_addF] at this

theorem add_nonnegF {a b : K} (ha : F.zero ≤ a) (hb : F.zero ≤ b) : F.zero ≤ a + b := by
  have := add_le_addF ha hb
  rwa [zero_addF] at this

theorem add_pos_of_pos_of_nonnegF {a b : K} (ha : F.zero < a) (hb : F.zero ≤ b) : F.zero < a + b := by
  have := add_lt_add_of_lt_of_leF ha hb
  rwa [zero_addF] at this

theorem add_pos_of_nonneg_of_posF {a b : K} (ha : F.zero ≤ a) (hb : F.zero < b) : F.zero < a + b := by
  have := add_lt_add_of_le_of_ltF ha hb
  rwa [zero_addF] at this

theorem sub_nonnegF {a b : K} : F.zero ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := add_le_add_rightF h b
    rwa [zero_addF, sub_add_cancelF] at h1
  · intro h
    have h1 := add_le_add_rightF h (-b)
    rwa [add_right_negF] at h1

theorem sub_posF {a b : K} : F.zero < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 := add_lt_add_rightF h b
    rwa [zero_addF, sub_add_cancelF] at h1
  · intro h
    have h1 := add_lt_add_rightF h (-b)
    rwa [add_right_negF] at h1

theorem sub_le_subF {a b c d : K} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  have hneg : -c ≤ -d := by
    have := add_le_add_rightF (add_le_add_leftF h2 (-c)) (-d)
    rw [add_left_negF, zero_addF, add_assocF, add_right_negF, add_zeroF] at this
    exact this
  exact add_le_addF h1 hneg

theorem sub_lt_sub_of_lt_of_leF {a b c d : K} (h1 : a < b) (h2 : d ≤ c) : a - c < b - d := by
  have hneg : -c ≤ -d := by
    have := add_le_add_rightF (add_le_add_leftF h2 (-c)) (-d)
    rw [add_left_negF, zero_addF, add_assocF, add_right_negF, add_zeroF] at this
    exact this
  exact add_lt_add_of_lt_of_leF h1 hneg

theorem mul_nonnegF {a b : K} (ha : F.zero ≤ a) (hb : F.zero ≤ b) : F.zero ≤ a * b :=
  F.mul_nonneg a b ha hb

theorem mul_posF {a b : K} (ha : F.zero < a) (hb : F.zero < b) : F.zero < a * b :=
  F.mul_pos a b ha hb

theorem sq_nonnegF (a : K) : F.zero ≤ a * a := by
  cases F.le_total F.zero a with
  | inl ha => exact mul_nonnegF ha ha
  | inr ha =>
    have hna : F.zero ≤ -a := by
      have := add_le_add_rightF ha (-a)
      rwa [zero_addF, add_right_negF] at this
    have h := mul_nonnegF hna hna
    rwa [neg_mulF, mul_negF, neg_negF] at h

theorem mul_le_mul_of_nonneg_leftF {a b c : K} (h : a ≤ b) (hc : F.zero ≤ c) : c * a ≤ c * b := by
  rw [← sub_nonnegF, ← mul_subF]
  exact mul_nonnegF hc (sub_nonnegF.2 h)

theorem mul_le_mul_of_nonneg_rightF {a b c : K} (h : a ≤ b) (hc : F.zero ≤ c) : a * c ≤ b * c := by
  rw [mul_commF a c, mul_commF b c]
  exact mul_le_mul_of_nonneg_leftF h hc

theorem mul_lt_mul_of_pos_leftF {a b c : K} (h : a < b) (hc : F.zero < c) : c * a < c * b := by
  rw [← sub_posF, ← mul_subF]
  exact mul_posF hc (sub_posF.2 h)

theorem mul_lt_mul_of_pos_rightF {a b c : K} (h : a < b) (hc : F.zero < c) : a * c < b * c := by
  rw [mul_commF a c, mul_commF b c]
  exact mul_lt_mul_of_pos_leftF h hc

theorem mul_le_mulF {a b c d : K} (hab : a ≤ b) (hcd : c ≤ d) (hc : F.zero ≤ c) (hb : F.zero ≤ b) :
    a * c ≤ b * d :=
  le_transF (mul_le_mul_of_nonneg_rightF hab hc) (mul_le_mul_of_nonneg_leftF hcd hb)

theorem le_of_mul_le_mul_rightF {a b c : K} (h : a * c ≤ b * c) (hc : F.zero < c) : a ≤ b := by
  cases F.le_total a b with
  | inl hab => exact hab
  | inr hba =>
    by_cases heq : a = b
    · rw [heq]; exact le_reflF b
    · have hlt : b < a := (lt_iff_le_not_leF b a).2 ⟨hba, fun hab => heq (le_antisymmF hab hba)⟩
      exact absurd h ((lt_iff_le_not_leF _ _).1 (mul_lt_mul_of_pos_rightF hlt hc)).2

theorem lt_of_mul_lt_mul_rightF {a b c : K} (h : a * c < b * c) (hc : F.zero < c) : a < b := by
  rw [lt_iff_le_not_leF]
  refine ⟨le_of_mul_le_mul_rightF (le_of_ltF h) hc, fun hba => ?_⟩
  exact ((lt_iff_le_not_leF _ _).1 h).2 (mul_le_mul_of_nonneg_rightF hba (le_of_ltF hc))

theorem inv_posF {a : K} (ha : F.zero < a) : F.zero < F.inv a := by
  apply lt_of_mul_lt_mul_rightF (c := a) _ ha
  rw [zero_mulF, mul_commF, mul_inv_cancelF a (ne_of_gtF ha)]
  exact F.zero_lt_one

theorem inv_nonnegF {a : K} (ha : F.zero < a) : F.zero ≤ F.inv a := le_of_ltF (inv_posF ha)

theorem div_mul_cancelF {a b : K} (hb : b ≠ F.zero) : (a / b) * b = a := by
  rw [div_eq_mul_invF, mul_assocF, mul_commF (F.inv b) b, mul_inv_cancelF b hb, mul_oneF]

theorem mul_div_cancelF {a b : K} (hb : b ≠ F.zero) : (a * b) / b = a := by
  rw [div_eq_mul_invF, mul_assocF, mul_inv_cancelF b hb, mul_oneF]

theorem mul_div_assocF (a b c : K) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_invF, div_eq_mul_invF, mul_assocF]

theorem div_mul_eq_mul_divF (a b c : K) : (a / b) * c = (a * c) / b := by
  rw [div_eq_mul_invF, div_eq_mul_invF, mul_assocF, mul_commF (F.inv b) c, ← mul_assocF]

theorem div_add_div_sameF (a b c : K) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_invF, div_eq_mul_invF, div_eq_mul_invF, right_distribF]

theorem div_sub_div_sameF (a b c : K) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_invF, div_eq_mul_invF, div_eq_mul_invF, sub_mulF]

theorem mul_right_cancelF {a b c : K} (hc : c ≠ F.zero) (h : a * c = b * c) : a = b := by
  have h1 : (a * c) * F.inv c = (b * c) * F.inv c := congrArg (fun x => x * F.inv c) h
  rw [mul_assocF, mul_assocF, mul_inv_cancelF c hc, mul_oneF, mul_oneF] at h1
  exact h1

theorem div_divF (a b c : K) (hb : b ≠ F.zero) (hc : c ≠ F.zero) : (a / b) / c = a / (b * c) := by
  have hbc : b * c ≠ F.zero := fun h => hb (mul_right_cancelF hc (by rw [h, zero_mulF]))
  apply mul_right_cancelF hbc
  rw [div_mul_cancelF hbc, mul_commF b c, ← mul_assocF, div_mul_cancelF hc, div_mul_cancelF hb]

theorem div_mul_divF (a b c d : K) (hb : b ≠ F.zero) (hd : d ≠ F.zero) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ F.zero := fun h => hb (mul_right_cancelF hd (by rw [h, zero_mulF]))
  apply mul_right_cancelF hbd
  rw [div_mul_cancelF hbd]
  calc ((a / b) * (c / d)) * (b * d)
      = ((a / b) * b) * ((c / d) * d) := by
          rw [mul_assocF, ← mul_assocF (c / d) b d, mul_commF (c / d) b,
              mul_assocF b (c / d) d, ← mul_assocF]
    _ = a * c := by rw [div_mul_cancelF hb, div_mul_cancelF hd]

theorem div_posF {a b : K} (ha : F.zero < a) (hb : F.zero < b) : F.zero < a / b :=
  mul_posF ha (inv_posF hb)

theorem div_nonnegF {a b : K} (ha : F.zero ≤ a) (hb : F.zero < b) : F.zero ≤ a / b :=
  mul_nonnegF ha (inv_nonnegF hb)

theorem div_le_div_of_nonneg_rightF {a b c : K} (h : a ≤ b) (hc : F.zero < c) : a / c ≤ b / c :=
  mul_le_mul_of_nonneg_rightF h (inv_nonnegF hc)

theorem div_lt_div_of_pos_rightF {a b c : K} (h : a < b) (hc : F.zero < c) : a / c < b / c :=
  mul_lt_mul_of_pos_rightF h (inv_posF hc)

theorem div_le_iffF {a b c : K} (hb : F.zero < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_rightF h (le_of_ltF hb)
    rwa [div_mul_cancelF (ne_of_gtF hb)] at h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_rightF h (inv_nonnegF hb)
    rwa [mul_assocF, mul_inv_cancelF b (ne_of_gtF hb), mul_oneF] at h1

theorem le_div_iffF {a b c : K} (hc : F.zero < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_rightF h (le_of_ltF hc)
    rwa [div_mul_cancelF (ne_of_gtF hc)] at h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_rightF h (inv_nonnegF hc)
    rwa [mul_assocF, mul_inv_cancelF c (ne_of_gtF hc), mul_oneF] at h1

theorem div_lt_iffF {a b c : K} (hb : F.zero < b) : a / b < c ↔ a < c * b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_rightF h hb
    rwa [div_mul_cancelF (ne_of_gtF hb)] at h1
  · intro h
    have h1 := mul_lt_mul_of_pos_rightF h (inv_posF hb)
    rwa [mul_assocF, mul_inv_cancelF b (ne_of_gtF hb), mul_oneF] at h1

theorem lt_div_iffF {a b c : K} (hc : F.zero < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_rightF h hc
    rwa [div_mul_cancelF (ne_of_gtF hc)] at h1
  · intro h
    have h1 := mul_lt_mul_of_pos_rightF h (inv_posF hc)
    rwa [mul_assocF, mul_inv_cancelF c (ne_of_gtF hc), mul_oneF] at h1

theorem div_le_div_of_nonneg_leftF {a b c : K} (ha : F.zero ≤ a) (hb : F.zero < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : F.zero < c := lt_of_lt_of_leF hb hbc
  rw [div_le_iffF hc, div_mul_eq_mul_divF, le_div_iffF hb]
  exact mul_le_mul_of_nonneg_leftF hbc ha

theorem div_lt_div_of_pos_leftF {a b c : K} (ha : F.zero < a) (hb : F.zero < b) (hbc : b < c) :
    a / c < a / b := by
  have hc : F.zero < c := lt_transF hb hbc
  rw [div_lt_iffF hc, div_mul_eq_mul_divF, lt_div_iffF hb]
  exact mul_lt_mul_of_pos_leftF hbc ha

-- `ofNatF` and `ofIntF` homomorphisms
theorem ofNatF_add (m n : Nat) : (ofNatF (m + n) : K) = ofNatF m + ofNatF n := by
  induction n with
  | zero => rw [Nat.add_zero, ofNatF_zero, add_zeroF]
  | succ k ih =>
    rw [Nat.add_succ, ofNatF_succ, ofNatF_succ, ih, add_assocF]

theorem ofNatF_mul (m n : Nat) : (ofNatF (m * n) : K) = ofNatF m * ofNatF n := by
  induction n with
  | zero => rw [Nat.mul_zero, ofNatF_zero, mul_zeroF]
  | succ k ih =>
    rw [Nat.mul_succ, ofNatF_add, ih, ofNatF_succ, left_distribF, mul_oneF]

theorem ofNatF_nonneg (n : Nat) : F.zero ≤ (ofNatF n : K) := by
  induction n with
  | zero => exact le_reflF _
  | succ k ih => exact le_of_ltF (add_pos_of_nonneg_of_posF ih F.zero_lt_one)

theorem ofNatF_pos {n : Nat} (hn : 0 < n) : F.zero < (ofNatF n : K) := by
  cases n with
  | zero => omega
  | succ k => exact add_pos_of_nonneg_of_posF (ofNatF_nonneg k) F.zero_lt_one

theorem ofNatF_le {m n : Nat} (h : m ≤ n) : (ofNatF m : K) ≤ ofNatF n := by
  have ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  rw [hd, ofNatF_add]
  have := add_le_add_leftF (ofNatF_nonneg (K := K) d) (ofNatF m)
  rwa [add_zeroF] at this

theorem ofNatF_lt {m n : Nat} (h : m < n) : (ofNatF m : K) < ofNatF n := by
  have ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
  have hd' : n = m + (d + 1) := by omega
  rw [hd', ofNatF_add]
  have := add_lt_add_leftF (ofNatF_pos (K := K) (Nat.succ_pos d)) (ofNatF m)
  rwa [add_zeroF] at this

theorem ofNatF_sub {m n : Nat} (h : n ≤ m) : (ofNatF (m - n) : K) = ofNatF m - ofNatF n := by
  symm
  rw [sub_eq_iff_eq_addF, ← ofNatF_add, Nat.sub_add_cancel h]

theorem ofIntF_ofNat (n : Nat) : (ofIntF (n : Int) : K) = ofNatF n := rfl
theorem ofIntF_zero : (ofIntF 0 : K) = F.zero := rfl
theorem ofIntF_one : (ofIntF 1 : K) = F.one := ofNatF_one

theorem ofIntF_neg (a : Int) : (ofIntF (-a) : K) = -(ofIntF a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact neg_zeroF.symm
    | succ k => rfl
  | negSucc k =>
    change ofNatF (k + 1) = -(-(ofNatF (k + 1)))
    rw [neg_negF]

theorem ofIntF_add (a b : Int) : (ofIntF (a + b) : K) = ofIntF a + ofIntF b := by
  have hsub : ∀ m n : Nat, (ofIntF ((m : Int) - (n : Int)) : K) = ofNatF m - ofNatF n := by
    intro m n
    by_cases h : n ≤ m
    · have heq : ((m : Int) - (n : Int)) = ((m - n : Nat) : Int) := by omega
      rw [heq, ofIntF_ofNat, ofNatF_sub h]
    · have heq : ((m : Int) - (n : Int)) = Int.negSucc (n - m - 1) := by omega
      rw [heq]
      change -(ofNatF (n - m - 1 + 1)) = ofNatF m - ofNatF n
      have h1 : n - m - 1 + 1 = n - m := by omega
      rw [h1, ofNatF_sub (by omega), neg_subF]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact ofNatF_add m n
    | negSucc n =>
      have : (Int.ofNat m + Int.negSucc n : Int) = (m : Int) - ((n + 1 : Nat) : Int) := by
        change (m : Int) + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int); omega
      rw [this, hsub, sub_eq_add_negF]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have : (Int.negSucc m + Int.ofNat n : Int) = (n : Int) - ((m + 1 : Nat) : Int) := by
        change Int.negSucc m + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int); omega
      rw [this, hsub, sub_eq_add_negF, add_commF]; rfl
    | negSucc n =>
      have : (Int.negSucc m + Int.negSucc n : Int) = Int.negSucc (m + n + 1) := by omega
      rw [this]
      change -(ofNatF (m + n + 1 + 1)) = -(ofNatF (m + 1)) + -(ofNatF (n + 1))
      have h1 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h1, ofNatF_add, neg_addF]

theorem ofIntF_sub (a b : Int) : (ofIntF (a - b) : K) = ofIntF a - ofIntF b := by
  have : a - b = a + (-b) := by omega
  rw [this, ofIntF_add, ofIntF_neg, sub_eq_add_negF]

theorem ofIntF_mul (a b : Int) : (ofIntF (a * b) : K) = ofIntF a * ofIntF b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact ofNatF_mul m n
    | negSucc n =>
      have h1 : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
      have h2 : Int.ofNat m * Int.negSucc n = -((m * (n + 1) : Nat) : Int) := by
        change (m : Int) * Int.negSucc n = -((m * (n + 1) : Nat) : Int)
        rw [h1, Int.mul_neg]; rfl
      rw [h2, ofIntF_neg, ofIntF_ofNat, ofNatF_mul]
      change -(ofNatF m * ofNatF (n + 1)) = ofNatF m * -(ofNatF (n + 1))
      rw [mul_negF]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m = -((m + 1 : Nat) : Int) := by omega
      have h2 : Int.negSucc m * Int.ofNat n = -(((m + 1) * n : Nat) : Int) := by
        change Int.negSucc m * (n : Int) = -(((m + 1) * n : Nat) : Int)
        rw [h1, Int.neg_mul]; rfl
      rw [h2, ofIntF_neg, ofIntF_ofNat, ofNatF_mul]
      change -(ofNatF (m + 1) * ofNatF n) = -(ofNatF (m + 1)) * ofNatF n
      rw [neg_mulF]
    | negSucc n =>
      have h1 : Int.negSucc m = -((m + 1 : Nat) : Int) := by omega
      have h2 : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
      have h3 : Int.negSucc m * Int.negSucc n = (((m + 1) * (n + 1) : Nat) : Int) := by
        rw [h1, h2, Int.neg_mul_neg]; rfl
      rw [h3, ofIntF_ofNat, ofNatF_mul]
      change ofNatF (m + 1) * ofNatF (n + 1) = (-(ofNatF (m + 1))) * (-(ofNatF (n + 1)))
      rw [neg_mulF, mul_negF, neg_negF]

theorem ofIntF_nonneg {a : Int} (h : 0 ≤ a) : F.zero ≤ (ofIntF a : K) := by
  cases a with
  | ofNat n => exact ofNatF_nonneg n
  | negSucc n => omega

theorem ofIntF_pos {a : Int} (h : 0 < a) : F.zero < (ofIntF a : K) := by
  cases a with
  | ofNat n =>
    have hn : 0 < n := by change 0 < (n : Int) at h; omega
    exact ofNatF_pos hn
  | negSucc n => omega

theorem ofIntF_le {a b : Int} (h : a ≤ b) : (ofIntF a : K) ≤ ofIntF b := by
  rw [← sub_nonnegF, ← ofIntF_sub]
  exact ofIntF_nonneg (by omega)

theorem ofIntF_lt {a b : Int} (h : a < b) : (ofIntF a : K) < ofIntF b := by
  rw [← sub_posF, ← ofIntF_sub]
  exact ofIntF_pos (by omega)

-- Square root lemmas
theorem sqrt_nonnegF {a : K} (ha : F.zero ≤ a) : F.zero ≤ F.sqrt a := F.sqrt_nonneg a ha
theorem sqrt_mul_selfF {a : K} (ha : F.zero ≤ a) : F.sqrt a * F.sqrt a = a := F.sqrt_mul_self a ha

theorem sqrt_posF {a : K} (ha : F.zero < a) : F.zero < F.sqrt a := by
  have hge := sqrt_nonnegF (le_of_ltF ha)
  rw [lt_iff_le_not_leF]
  refine ⟨hge, fun hle => ?_⟩
  have h0 : F.sqrt a = F.zero := le_antisymmF hle hge
  have hsq := sqrt_mul_selfF (le_of_ltF ha)
  rw [h0, mul_zeroF] at hsq
  exact ne_of_ltF ha hsq

theorem le_of_sq_le_sqF {a b : K} (_ha : F.zero ≤ a) (hb : F.zero ≤ b) (h : a * a ≤ b * b) :
    a ≤ b := by
  cases F.le_total a b with
  | inl hab => exact hab
  | inr hba =>
    by_cases hlt : b < a
    · have h1 : b * b < a * a := by
        have hba' : F.zero < a - b := sub_posF.2 hlt
        have hsum : F.zero < a + b := add_pos_of_pos_of_nonnegF (lt_of_le_of_ltF hb hlt) hb
        have hprod := mul_posF hba' hsum
        have heq : (a - b) * (a + b) = a * a - b * b := by
          rw [sub_mulF, left_distribF, left_distribF, mul_commF b a]
          rw [sub_eq_add_negF, neg_addF, add_assocF, ← add_assocF (a * b) (-(a * b)),
              add_right_negF, zero_addF, ← sub_eq_add_negF]
        rw [heq] at hprod
        exact sub_posF.1 hprod
      exact absurd h ((lt_iff_le_not_leF _ _).1 h1).2
    · exact Classical.byContradiction (fun hnab => hlt ((lt_iff_le_not_leF b a).2 ⟨hba, hnab⟩))

theorem lt_of_sq_lt_sqF {a b : K} (ha : F.zero ≤ a) (hb : F.zero ≤ b) (h : a * a < b * b) :
    a < b := by
  rw [lt_iff_le_not_leF]
  refine ⟨le_of_sq_le_sqF ha hb (le_of_ltF h), fun hba => ?_⟩
  exact ((lt_iff_le_not_leF _ _).1 h).2 (mul_le_mulF hba hba hb ha)

theorem sqrt_uniqueF {a x : K} (hx : F.zero ≤ x) (hsq : x * x = a) : F.sqrt a = x := by
  have ha : F.zero ≤ a := by rw [← hsq]; exact mul_nonnegF hx hx
  have hs := sqrt_nonnegF ha
  have h1 : F.sqrt a * F.sqrt a = x * x := by rw [sqrt_mul_selfF ha, hsq]
  exact le_antisymmF
    (le_of_sq_le_sqF hs hx (by rw [h1]; exact le_reflF _))
    (le_of_sq_le_sqF hx hs (by rw [h1]; exact le_reflF _))

theorem sqrt_le_sqrtF {a b : K} (ha : F.zero ≤ a) (hab : a ≤ b) : F.sqrt a ≤ F.sqrt b := by
  have hb : F.zero ≤ b := le_transF ha hab
  exact le_of_sq_le_sqF (sqrt_nonnegF ha) (sqrt_nonnegF hb)
    (by rw [sqrt_mul_selfF ha, sqrt_mul_selfF hb]; exact hab)

theorem sqrt_lt_sqrtF {a b : K} (ha : F.zero ≤ a) (hab : a < b) : F.sqrt a < F.sqrt b := by
  have hb : F.zero ≤ b := le_transF ha (le_of_ltF hab)
  exact lt_of_sq_lt_sqF (sqrt_nonnegF ha) (sqrt_nonnegF hb)
    (by rw [sqrt_mul_selfF ha, sqrt_mul_selfF hb]; exact hab)

theorem sqrt_mulF {a b : K} (ha : F.zero ≤ a) (hb : F.zero ≤ b) :
    F.sqrt (a * b) = F.sqrt a * F.sqrt b := by
  apply sqrt_uniqueF (mul_nonnegF (sqrt_nonnegF ha) (sqrt_nonnegF hb))
  calc (F.sqrt a * F.sqrt b) * (F.sqrt a * F.sqrt b)
      = (F.sqrt a * F.sqrt a) * (F.sqrt b * F.sqrt b) := by
          rw [mul_assocF, ← mul_assocF (F.sqrt b) (F.sqrt a), mul_commF (F.sqrt b) (F.sqrt a),
              mul_assocF (F.sqrt a) (F.sqrt b), ← mul_assocF]
    _ = a * b := by rw [sqrt_mul_selfF ha, sqrt_mul_selfF hb]

theorem sqrt_divF {a b : K} (ha : F.zero ≤ a) (hb : F.zero < b) :
    F.sqrt (a / b) = F.sqrt a / F.sqrt b := by
  have hsb : F.zero < F.sqrt b := sqrt_posF hb
  apply sqrt_uniqueF (div_nonnegF (sqrt_nonnegF ha) hsb)
  rw [div_mul_divF _ _ _ _ (ne_of_gtF hsb) (ne_of_gtF hsb),
      sqrt_mul_selfF ha, sqrt_mul_selfF (le_of_ltF hb)]

theorem sqrt_sub_sqrtF {a b : K} (ha : F.zero ≤ a) (hb : F.zero ≤ b)
    (hpos : F.zero < F.sqrt a + F.sqrt b) :
    F.sqrt a - F.sqrt b = (a - b) / (F.sqrt a + F.sqrt b) := by
  have hmul : (F.sqrt a - F.sqrt b) * (F.sqrt a + F.sqrt b) = a - b := by
    rw [sub_mulF, left_distribF, left_distribF, sqrt_mul_selfF ha, sqrt_mul_selfF hb,
        mul_commF (F.sqrt b) (F.sqrt a), sub_eq_add_negF, neg_addF, add_assocF,
        ← add_assocF (F.sqrt a * F.sqrt b) (-(F.sqrt a * F.sqrt b)),
        add_right_negF, zero_addF, ← sub_eq_add_negF]
  rw [← hmul, mul_div_cancelF (ne_of_gtF hpos)]

theorem le_sqrt_of_sq_leF {a x : K} (hx : F.zero ≤ x) (h : x * x ≤ a) : x ≤ F.sqrt a := by
  have ha : F.zero ≤ a := le_transF (mul_nonnegF hx hx) h
  exact le_of_sq_le_sqF hx (sqrt_nonnegF ha) (by rw [sqrt_mul_selfF ha]; exact h)

theorem lt_sqrt_of_sq_ltF {a x : K} (hx : F.zero ≤ x) (h : x * x < a) : x < F.sqrt a := by
  have ha : F.zero ≤ a := le_transF (mul_nonnegF hx hx) (le_of_ltF h)
  exact lt_of_sq_lt_sqF hx (sqrt_nonnegF ha) (by rw [sqrt_mul_selfF ha]; exact h)

theorem sqrt_le_of_le_sqF {a x : K} (ha : F.zero ≤ a) (hx : F.zero ≤ x) (h : a ≤ x * x) :
    F.sqrt a ≤ x := by
  exact le_of_sq_le_sqF (sqrt_nonnegF ha) hx (by rw [sqrt_mul_selfF ha]; exact h)

/-- AM-GM: `2 * √(a * b) ≤ a + b` for `0 ≤ a, b`. -/
theorem two_mul_sqrt_mul_leF {a b : K} (ha : F.zero ≤ a) (hb : F.zero ≤ b) :
    ofNatF 2 * F.sqrt (a * b) ≤ a + b := by
  have hsq : F.zero ≤ (F.sqrt a - F.sqrt b) * (F.sqrt a - F.sqrt b) := sq_nonnegF _
  have h2 : (ofNatF 2 : K) = F.one + F.one := by
    change (F.zero + F.one) + F.one = F.one + F.one; rw [zero_addF]
  have hexp : (F.sqrt a - F.sqrt b) * (F.sqrt a - F.sqrt b)
      = (a + b) - ofNatF 2 * F.sqrt (a * b) := by
    rw [sqrt_mulF ha hb, sub_mulF, mul_subF, mul_subF,
        sqrt_mul_selfF ha, sqrt_mul_selfF hb, mul_commF (F.sqrt b) (F.sqrt a),
        h2, right_distribF, one_mulF]
    generalize F.sqrt a * F.sqrt b = p
    rw [sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF,
        neg_addF, neg_negF, neg_addF]
    calc (a + -p) + (-p + b)
        = a + ((-p + -p) + b) := by rw [add_assocF, ← add_assocF (-p) (-p) b]
      _ = a + (b + (-p + -p)) := by rw [add_commF (-p + -p) b]
      _ = (a + b) + (-p + -p) := by rw [add_assocF]
  rw [hexp] at hsq
  exact sub_nonnegF.1 hsq

/-- Concavity of `sqrt`: `√a + √b ≤ √(2 * (a + b))` for `0 ≤ a, b`. -/
theorem sqrt_add_sqrt_leF {a b : K} (ha : F.zero ≤ a) (hb : F.zero ≤ b) :
    F.sqrt a + F.sqrt b ≤ F.sqrt (ofNatF 2 * (a + b)) := by
  apply le_sqrt_of_sq_leF (add_nonnegF (sqrt_nonnegF ha) (sqrt_nonnegF hb))
  have ham := two_mul_sqrt_mul_leF ha hb
  have h2 : (ofNatF 2 : K) = F.one + F.one := by
    change (F.zero + F.one) + F.one = F.one + F.one; rw [zero_addF]
  have hsq : (F.sqrt a + F.sqrt b) * (F.sqrt a + F.sqrt b)
      = (a + b) + ofNatF 2 * F.sqrt (a * b) := by
    rw [sqrt_mulF ha hb, left_distribF, right_distribF, right_distribF,
        sqrt_mul_selfF ha, sqrt_mul_selfF hb, mul_commF (F.sqrt b) (F.sqrt a),
        h2, right_distribF, one_mulF]
    generalize F.sqrt a * F.sqrt b = p
    calc (a + p) + (p + b)
        = a + ((p + p) + b) := by rw [add_assocF, ← add_assocF p p b]
      _ = a + (b + (p + p)) := by rw [add_commF (p + p) b]
      _ = (a + b) + (p + p) := by rw [add_assocF]
  rw [hsq]
  have hle := add_le_add_leftF ham (a + b)
  rw [h2, right_distribF, right_distribF, one_mulF, one_mulF]
  rw [h2, right_distribF, one_mulF] at hle
  exact hle

/-! ## Section 2: Finite Sums and Cardinalities over `Fin n` -/

def sumFinAux : (m : Nat) → (∀ i, i < m → K) → K
  | 0, _ => F.zero
  | m + 1, f => sumFinAux m (fun i hi => f i (Nat.lt_succ_of_lt hi)) + f m (Nat.lt_succ_self m)

def sumFin {n : Nat} (f : Fin n → K) : K :=
  sumFinAux n (fun i hi => f ⟨i, hi⟩)

def countFinAux : (m : Nat) → (∀ i, i < m → Bool) → Nat
  | 0, _ => 0
  | m + 1, f => countFinAux m (fun i hi => f i (Nat.lt_succ_of_lt hi)) +
      (if f m (Nat.lt_succ_self m) then 1 else 0)

def countFin {n : Nat} (p : Fin n → Bool) : Nat :=
  countFinAux n (fun i hi => p ⟨i, hi⟩)

theorem sumFinAux_congr {m : Nat} (f g : ∀ i, i < m → K) (h : ∀ i hi, f i hi = g i hi) :
    sumFinAux m f = sumFinAux m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinAux]
    rw [ih _ _ (fun i hi => h i _), h k _]

theorem sumFin_congr {n : Nat} (f g : Fin n → K) (h : ∀ i, f i = g i) :
    sumFin f = sumFin g :=
  sumFinAux_congr _ _ (fun i hi => h ⟨i, hi⟩)

theorem sumFinAux_zero (m : Nat) : sumFinAux m (fun _ _ => (F.zero : K)) = F.zero := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [sumFinAux]; rw [ih, add_zeroF]

theorem sumFin_zero {n : Nat} : sumFin (fun _ : Fin n => (F.zero : K)) = F.zero :=
  sumFinAux_zero n

theorem sumFinAux_add {m : Nat} (f g : ∀ i, i < m → K) :
    sumFinAux m (fun i hi => f i hi + g i hi) = sumFinAux m f + sumFinAux m g := by
  induction m with
  | zero => simp only [sumFinAux]; rw [add_zeroF]
  | succ k ih =>
    simp only [sumFinAux]
    rw [ih]
    generalize sumFinAux k (fun i hi => f i _) = A
    generalize sumFinAux k (fun i hi => g i _) = B
    generalize f k (Nat.lt_succ_self k) = a
    generalize g k (Nat.lt_succ_self k) = b
    calc (A + B) + (a + b)
        = A + (B + (a + b)) := add_assocF _ _ _
      _ = A + ((a + b) + B) := by rw [add_commF B (a + b)]
      _ = A + (a + (b + B)) := by rw [add_assocF a b B]
      _ = (A + a) + (b + B) := (add_assocF A a (b + B)).symm
      _ = (A + a) + (B + b) := by rw [add_commF b B]

theorem sumFin_add {n : Nat} (f g : Fin n → K) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g :=
  sumFinAux_add _ _

theorem sumFinAux_sub {m : Nat} (f g : ∀ i, i < m → K) :
    sumFinAux m (fun i hi => f i hi - g i hi) = sumFinAux m f - sumFinAux m g := by
  symm
  rw [sub_eq_iff_eq_addF, ← sumFinAux_add]
  exact sumFinAux_congr _ _ (fun i hi => (sub_add_cancelF _ _).symm)

theorem sumFin_sub {n : Nat} (f g : Fin n → K) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g :=
  sumFinAux_sub _ _

theorem sumFinAux_mul_left {m : Nat} (c : K) (f : ∀ i, i < m → K) :
    sumFinAux m (fun i hi => c * f i hi) = c * sumFinAux m f := by
  induction m with
  | zero => simp only [sumFinAux]; rw [mul_zeroF]
  | succ k ih => simp only [sumFinAux]; rw [ih, left_distribF]

theorem sumFin_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    sumFin (fun i => c * f i) = c * sumFin f :=
  sumFinAux_mul_left c _

theorem sumFin_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  rw [mul_commF, ← sumFin_mul_left]
  exact sumFin_congr _ _ (fun i => mul_commF (f i) c)

theorem sumFinAux_le {m : Nat} (f g : ∀ i, i < m → K) (h : ∀ i hi, f i hi ≤ g i hi) :
    sumFinAux m f ≤ sumFinAux m g := by
  induction m with
  | zero => exact le_reflF _
  | succ k ih =>
    simp only [sumFinAux]
    exact add_le_addF (ih _ _ (fun i hi => h i _)) (h k _)

theorem sumFin_le {n : Nat} (f g : Fin n → K) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g :=
  sumFinAux_le _ _ (fun i hi => h ⟨i, hi⟩)

theorem sumFin_nonneg {n : Nat} (f : Fin n → K) (h : ∀ i, F.zero ≤ f i) :
    F.zero ≤ sumFin f := by
  rw [← sumFin_zero (n := n)]
  exact sumFin_le _ _ h

theorem sumFinAux_single {m : Nat} (idx : Nat) (hidx : idx < m) (v : K) :
    sumFinAux m (fun i _ => if i = idx then v else F.zero) = v := by
  induction m with
  | zero => omega
  | succ k ih =>
    simp only [sumFinAux]
    by_cases heq : k = idx
    · subst heq
      have h0 : sumFinAux k (fun i _ => if i = k then v else F.zero) = F.zero := by
        calc sumFinAux k (fun i _ => if i = k then v else F.zero)
            = sumFinAux k (fun _ _ => (F.zero : K)) :=
              sumFinAux_congr _ _ (fun i hi => by simp [Nat.ne_of_lt hi])
          _ = F.zero := sumFinAux_zero k
      rw [h0, zero_addF]
      simp
    · have hlt : idx < k := by omega
      simp [heq, add_zeroF, ih hlt]

theorem sumFin_single {n : Nat} (j : Fin n) (v : K) :
    sumFin (fun i : Fin n => if i = j then v else F.zero) = v := by
  unfold sumFin
  have h : sumFinAux n (fun i hi => if (⟨i, hi⟩ : Fin n) = j then v else F.zero)
      = sumFinAux n (fun i _ => if i = j.val then v else F.zero) := by
    apply sumFinAux_congr
    intro i hi
    split
    · next h2 =>
      have h1 : i = j.val := congrArg Fin.val h2
      simp [h1]
    · next h2 =>
      have h1 : i ≠ j.val := fun heq => h2 (Fin.ext heq)
      simp [h1]
  rw [h]
  exact sumFinAux_single j.val j.isLt v

theorem sumFin_const_boolAux {m : Nat} (p : ∀ i, i < m → Bool) (c : K) :
    sumFinAux m (fun i hi => if p i hi then c else F.zero) = ofNatF (countFinAux m p) * c := by
  induction m with
  | zero => simp only [sumFinAux, countFinAux, ofNatF_zero]; rw [zero_mulF]
  | succ k ih =>
    simp only [sumFinAux, countFinAux]
    rw [ih]
    cases hp : p k (Nat.lt_succ_self k)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, add_zeroF]
    · simp only [↓reduceIte, ofNatF_succ, right_distribF, one_mulF]

theorem sumFin_const_bool {n : Nat} (p : Fin n → Bool) (c : K) :
    sumFin (fun i => if p i then c else F.zero) = ofNatF (countFin p) * c :=
  sumFin_const_boolAux _ c

theorem sumFin_const {n : Nat} (c : K) :
    sumFin (fun _ : Fin n => c) = ofNatF n * c := by
  have hc : ∀ m, countFinAux m (fun _ _ => true) = m := by
    intro m; induction m with
    | zero => rfl
    | succ k ih => simp only [countFinAux, ↓reduceIte, ih]
  have h := sumFin_const_boolAux (m := n) (fun _ _ => true) c
  simp only [↓reduceIte, hc] at h
  exact h

theorem sumFin_swapAux {m₁ m₂ : Nat} (f : ∀ i, i < m₁ → ∀ j, j < m₂ → K) :
    sumFinAux m₁ (fun i hi => sumFinAux m₂ (fun j hj => f i hi j hj)) =
    sumFinAux m₂ (fun j hj => sumFinAux m₁ (fun i hi => f i hi j hj)) := by
  induction m₁ with
  | zero =>
    simp only [sumFinAux]
    rw [sumFinAux_zero]
  | succ k ih =>
    simp only [sumFinAux]
    rw [ih, ← sumFinAux_add]

theorem sumFin_swap {n₁ n₂ : Nat} (f : Fin n₁ → Fin n₂ → K) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) :=
  sumFin_swapAux _

theorem sumFin_lt {n : Nat} (f g : Fin n → K) (hle : ∀ i, f i ≤ g i)
    (j : Fin n) (hlt : f j < g j) : sumFin f < sumFin g := by
  have hdiff : sumFin g - sumFin f = sumFin (fun i => g i - f i) := (sumFin_sub g f).symm
  rw [← sub_posF, hdiff]
  have hge : sumFin (fun i => if i = j then g j - f j else F.zero) ≤ sumFin (fun i => g i - f i) := by
    apply sumFin_le
    intro i
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]; exact le_reflF _
    · simp only [h, ↓reduceIte]; exact sub_nonnegF.2 (hle i)
  rw [sumFin_single] at hge
  exact lt_of_lt_of_leF (sub_posF.2 hlt) hge

theorem sumFin_update {n : Nat} (f : Fin n → K) (j : Fin n) (v : K) :
    sumFin (fun i => if i = j then v else f i) = sumFin f + (v - f j) := by
  have h : sumFin (fun i => if i = j then v else f i) - sumFin f
      = sumFin (fun i => if i = j then v - f j else F.zero) := by
    rw [← sumFin_sub]
    apply sumFin_congr
    intro i
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
    · simp only [hij, ↓reduceIte, sub_selfF]
  rw [sumFin_single] at h
  rw [← h, add_commF, sub_add_cancelF]

def sumFinNatAux : (m : Nat) → (∀ i, i < m → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumFinNatAux m (fun i hi => f i (Nat.lt_succ_of_lt hi)) + f m (Nat.lt_succ_self m)

def sumFinNat {n : Nat} (f : Fin n → Nat) : Nat :=
  sumFinNatAux n (fun i hi => f ⟨i, hi⟩)

theorem sumFinAux_ofNat {m : Nat} (f : ∀ i, i < m → Nat) :
    sumFinAux m (fun i hi => (ofNatF (f i hi) : K)) = ofNatF (sumFinNatAux m f) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinAux, sumFinNatAux]
    rw [ih, ofNatF_add]

theorem sumFin_ofNat_eq {n : Nat} (f : Fin n → Nat) :
    sumFin (fun i => (ofNatF (f i) : K)) = ofNatF (sumFinNat f) :=
  sumFinAux_ofNat _

/-! ## Section 3: Core Algebraic Inequalities for the Augmented Sombor Index -/

/-- The Augmented Sombor edge weight `h(x, y) = √((x² + y²) / (x + y - 2))` for `x + y ≥ 3`. -/
def hWeight (x y : Nat) : K :=
  if 3 ≤ x + y then
    F.sqrt (ofNatF (x * x + y * y) / ofNatF (x + y - 2))
  else
    F.zero

theorem hWeight_comm (x y : Nat) : (hWeight x y : K) = hWeight y x := by
  unfold hWeight
  have h1 : x + y = y + x := Nat.add_comm x y
  have h2 : x * x + y * y = y * y + x * x := Nat.add_comm _ _
  rw [h1, h2]

theorem hWeight_eq {x y : Nat} (hxy : 3 ≤ x + y) :
    (hWeight x y : K) = F.sqrt (ofNatF (x * x + y * y) / ofNatF (x + y - 2)) := by
  unfold hWeight; simp [hxy]

theorem hWeight_pos {x y : Nat} (hxy : 3 ≤ x + y) : F.zero < (hWeight x y : K) := by
  rw [hWeight_eq hxy]
  apply sqrt_posF
  apply div_posF
  · apply ofNatF_pos
    have : 0 < x ∨ 0 < y := by omega
    rcases this with hx | hy
    · exact Nat.lt_of_lt_of_le (Nat.mul_pos hx hx) (Nat.le_add_right _ _)
    · exact Nat.lt_of_lt_of_le (Nat.mul_pos hy hy) (Nat.le_add_left _ _)
  · exact ofNatF_pos (by omega)

theorem zero_divF (a : K) : F.zero / a = F.zero := by
  rw [div_eq_mul_invF, zero_mulF]

/-- Helper: `a / b - c / d = (a * d - c * b) / (b * d)` for `b, d ≠ 0`. -/
theorem div_sub_divF {a b c d : K} (hb : b ≠ F.zero) (hd : d ≠ F.zero) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  have hbd : b * d ≠ F.zero := fun h => hb (mul_right_cancelF hd (by rw [h, zero_mulF]))
  apply mul_right_cancelF hbd
  rw [div_mul_cancelF hbd, sub_mulF]
  have h1 : (a / b) * (b * d) = a * d := by rw [← mul_assocF, div_mul_cancelF hb]
  have h2 : (c / d) * (b * d) = c * b := by rw [mul_commF b d, ← mul_assocF, div_mul_cancelF hd]
  rw [h1, h2]

/-- Helper: `a / b + c / d = (a * d + c * b) / (b * d)` for `b, d ≠ 0`. -/
theorem div_add_divF {a b c d : K} (hb : b ≠ F.zero) (hd : d ≠ F.zero) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  have hbd : b * d ≠ F.zero := fun h => hb (mul_right_cancelF hd (by rw [h, zero_mulF]))
  apply mul_right_cancelF hbd
  rw [div_mul_cancelF hbd, right_distribF]
  have h1 : (a / b) * (b * d) = a * d := by rw [← mul_assocF, div_mul_cancelF hb]
  have h2 : (c / d) * (b * d) = c * b := by rw [mul_commF b d, ← mul_assocF, div_mul_cancelF hd]
  rw [h1, h2]

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h1 := Int.mul_nonneg (a := -a) (b := -a) (by omega) (by omega)
    rwa [Int.neg_mul_neg] at h1

/-- Lemma 1a (Single-Edge Loss Bound):
    For all integers `d ≥ 1`, `w ≥ 1` with `d + w ≥ 3`,
    `h(d, w) - h(d + 1, w) ≤ 1 / (2 * √d)`. -/
theorem h_step_loss_le {d w : Nat} (hd : 1 ≤ d) (hw : 1 ≤ w) (hdw : 3 ≤ d + w) :
    (hWeight d w : K) - hWeight (d + 1) w ≤ F.one / (ofNatF 2 * F.sqrt (ofNatF d)) := by
  have hdw1 : 3 ≤ (d + 1) + w := by omega
  rw [hWeight_eq hdw, hWeight_eq hdw1]
  have hdw_sub : (d + 1) + w - 2 = d + w - 1 := by omega
  rw [hdw_sub]
  let A0 : K := ofNatF (d * d + w * w) / ofNatF (d + w - 2)
  let A1 : K := ofNatF ((d + 1) * (d + 1) + w * w) / ofNatF (d + w - 1)
  change F.sqrt A0 - F.sqrt A1 ≤ _
  have hB0pos : F.zero < (ofNatF (d + w - 2) : K) := ofNatF_pos (by omega)
  have hB1pos : F.zero < (ofNatF (d + w - 1) : K) := ofNatF_pos (by omega)
  have hA0pos : F.zero < A0 := div_posF (ofNatF_pos (by
    exact Nat.lt_of_lt_of_le (Nat.mul_pos hd hd) (Nat.le_add_right _ _))) hB0pos
  have hA1pos : F.zero < A1 := div_posF (ofNatF_pos (by
    exact Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) (Nat.le_add_right _ _))) hB1pos
  have hA0nn : F.zero ≤ A0 := le_of_ltF hA0pos
  have hA1nn : F.zero ≤ A1 := le_of_ltF hA1pos
  have hSpos : F.zero < F.sqrt A0 + F.sqrt A1 := add_posF (sqrt_posF hA0pos) (sqrt_posF hA1pos)
  -- Express A0 - A1 using integer numerator N
  let N : Int := ((d * d + w * w : Nat) : Int) * ((d + w - 1 : Nat) : Int) -
                 (((d + 1) * (d + 1) + w * w : Nat) : Int) * ((d + w - 2 : Nat) : Int)
  have hdiff : A0 - A1 = ofIntF N / (ofNatF (d + w - 2) * ofNatF (d + w - 1)) := by
    show ofNatF (d * d + w * w) / ofNatF (d + w - 2) -
         ofNatF ((d + 1) * (d + 1) + w * w) / ofNatF (d + w - 1) = _
    rw [div_sub_divF (ne_of_gtF hB0pos) (ne_of_gtF hB1pos)]
    have hN : (ofIntF N : K) =
        ofNatF (d * d + w * w) * ofNatF (d + w - 1) -
        ofNatF ((d + 1) * (d + 1) + w * w) * ofNatF (d + w - 2) := by
      dsimp only [N]
      rw [ofIntF_sub, ofIntF_mul, ofIntF_mul, ofIntF_ofNat, ofIntF_ofNat,
          ofIntF_ofNat, ofIntF_ofNat]
    rw [hN]
  have hsd_pos : F.zero < F.sqrt (ofNatF d) := sqrt_posF (ofNatF_pos (by omega))
  have hrhs_nn : F.zero ≤ F.one / (ofNatF 2 * F.sqrt (ofNatF d)) :=
    div_nonnegF (le_of_ltF F.zero_lt_one) (mul_posF (ofNatF_pos (by omega)) hsd_pos)
  by_cases hNle : N ≤ 0
  · have hA0leA1 : A0 ≤ A1 := by
      rw [← sub_nonnegF]
      have hneg : A0 - A1 ≤ F.zero := by
        rw [hdiff]
        have h1 : (ofIntF N : K) ≤ F.zero := by
          rw [← ofIntF_zero]; exact ofIntF_le hNle
        have hden : F.zero < (ofNatF (d + w - 2) : K) * ofNatF (d + w - 1) := mul_posF hB0pos hB1pos
        have := div_le_div_of_nonneg_rightF h1 hden
        rwa [zero_divF] at this
      have h2 := add_le_add_rightF hneg A1
      rw [zero_addF, sub_add_cancelF] at h2
      -- wait we want 0 ≤ A1 - A0
      exact sub_nonnegF.2 h2
    have hle : F.sqrt A0 ≤ F.sqrt A1 := sqrt_le_sqrtF hA0nn hA0leA1
    have hsub : F.sqrt A0 - F.sqrt A1 ≤ F.zero := by
      have := add_le_add_rightF hle (-F.sqrt A1)
      rwa [add_right_negF] at this
    exact le_transF hsub hrhs_nn
  · have hNpos : 0 < N := by omega
    -- Core integer bound: N ≤ w * (d + w - 2)
    have hN_le_int : N ≤ (w : Int) * ((d + w - 2 : Nat) : Int) := by
      have hdm : ((d + w - 2 : Nat) : Int) = (d : Int) + (w : Int) - 2 := by omega
      have hdm1 : ((d + w - 1 : Nat) : Int) = (d : Int) + (w : Int) - 1 := by omega
      have hN_eq : (w : Int) * ((d + w - 2 : Nat) : Int) - N =
          ((d : Int) - 1) * ((d : Int) + 3 * (w : Int) - 2) + 2 * ((w : Int) - 2) := by
        dsimp only [N]
        have hsq1 : ((d * d + w * w : Nat) : Int) = (d : Int) * (d : Int) + (w : Int) * (w : Int) := by grind
        have hsq2 : (((d + 1) * (d + 1) + w * w : Nat) : Int) =
            ((d : Int) + 1) * ((d : Int) + 1) + (w : Int) * (w : Int) := by grind
        rw [hsq1, hsq2, hdm, hdm1]
        grind
      by_cases hd1 : d = 1
      · have hw2 : 2 ≤ w := by omega
        have : (w : Int) * ((d + w - 2 : Nat) : Int) - N = 2 * ((w : Int) - 2) := by
          rw [hN_eq, hd1]; grind
        omega
      · have hd2 : 2 ≤ d := by omega
        have hident : (w : Int) * ((d + w - 2 : Nat) : Int) - N =
            ((d : Int) - 2) * ((d : Int) - 2) + 4 * ((d : Int) - 2) + 1 +
            (3 * (d : Int) - 1) * ((w : Int) - 1) := by
          rw [hN_eq]; grind
        have h1 : 0 ≤ ((d : Int) - 2) * ((d : Int) - 2) := int_sq_nonneg _
        have h2 : 0 ≤ (3 * (d : Int) - 1) * ((w : Int) - 1) := Int.mul_nonneg (by omega) (by omega)
        omega
    -- Lift numerator bound to K
    have hN_le : (ofIntF N : K) ≤ ofNatF w * ofNatF (d + w - 2) := by
      have h := ofIntF_le (K := K) hN_le_int
      rwa [ofIntF_mul, ofIntF_ofNat, ofIntF_ofNat] at h
    -- Bound denominator √A0 + √A1 from below by 2 * w / √(d + w - 1)
    have hsb1_pos : F.zero < F.sqrt (ofNatF (d + w - 1)) := sqrt_posF hB1pos
    have hw_nn : F.zero ≤ (ofNatF w : K) := ofNatF_nonneg w
    have hA0_lb : ofNatF w / F.sqrt (ofNatF (d + w - 1)) ≤ F.sqrt A0 := by
      apply le_sqrt_of_sq_leF (div_nonnegF hw_nn hsb1_pos)
      rw [div_mul_divF _ _ _ _ (ne_of_gtF hsb1_pos) (ne_of_gtF hsb1_pos),
          sqrt_mul_selfF (le_of_ltF hB1pos)]
      have hnum : (ofNatF w : K) * ofNatF w ≤ ofNatF (d * d + w * w) := by
        rw [← ofNatF_mul]; exact ofNatF_le (Nat.le_add_left _ _)
      have h1 : (ofNatF w * ofNatF w) / ofNatF (d + w - 1) ≤
                ofNatF (d * d + w * w) / ofNatF (d + w - 1) :=
        div_le_div_of_nonneg_rightF hnum hB1pos
      have h2 : ofNatF (d * d + w * w) / ofNatF (d + w - 1) ≤ A0 :=
        div_le_div_of_nonneg_leftF (ofNatF_nonneg _) hB0pos (ofNatF_le (by omega))
      exact le_transF h1 h2
    have hA1_lb : ofNatF w / F.sqrt (ofNatF (d + w - 1)) ≤ F.sqrt A1 := by
      apply le_sqrt_of_sq_leF (div_nonnegF hw_nn hsb1_pos)
      rw [div_mul_divF _ _ _ _ (ne_of_gtF hsb1_pos) (ne_of_gtF hsb1_pos),
          sqrt_mul_selfF (le_of_ltF hB1pos)]
      have hnum : (ofNatF w : K) * ofNatF w ≤ ofNatF ((d + 1) * (d + 1) + w * w) := by
        rw [← ofNatF_mul]; exact ofNatF_le (Nat.le_add_left _ _)
      exact div_le_div_of_nonneg_rightF hnum hB1pos
    have hS_lb : (ofNatF 2 * ofNatF w) / F.sqrt (ofNatF (d + w - 1)) ≤ F.sqrt A0 + F.sqrt A1 := by
      have hsum := add_le_addF hA0_lb hA1_lb
      rw [div_add_div_sameF] at hsum
      have h2w : (ofNatF w : K) + ofNatF w = ofNatF 2 * ofNatF w := by
        rw [← ofNatF_add, ← ofNatF_mul]; congr 1; omega
      rwa [h2w] at hsum
    -- Combine: √A0 - √A1 = (A0 - A1) / (√A0 + √A1) ≤ 1 / (2 * √(d + w - 1)) ≤ 1 / (2 * √d)
    rw [sqrt_sub_sqrtF hA0nn hA1nn hSpos, hdiff]
    have hden_pos : F.zero < (ofNatF (d + w - 2) : K) * ofNatF (d + w - 1) := mul_posF hB0pos hB1pos
    have hnum_pos : F.zero < (ofIntF N : K) / (ofNatF (d + w - 2) * ofNatF (d + w - 1)) :=
      div_posF (ofIntF_pos hNpos) hden_pos
    have hlb_pos : F.zero < (ofNatF 2 * ofNatF w) / F.sqrt (ofNatF (d + w - 1)) :=
      div_posF (mul_posF (ofNatF_pos (by omega)) (ofNatF_pos (by omega))) hsb1_pos
    have hstep1 :
        (ofIntF N / (ofNatF (d + w - 2) * ofNatF (d + w - 1))) / (F.sqrt A0 + F.sqrt A1) ≤
        ((ofNatF w * ofNatF (d + w - 2)) / (ofNatF (d + w - 2) * ofNatF (d + w - 1))) /
          ((ofNatF 2 * ofNatF w) / F.sqrt (ofNatF (d + w - 1))) := by
      have ha := div_le_div_of_nonneg_leftF (le_of_ltF hnum_pos) hlb_pos hS_lb
      have hb := div_le_div_of_nonneg_rightF (div_le_div_of_nonneg_rightF hN_le hden_pos) hlb_pos
      exact le_transF ha hb
    have hsimp :
        ((ofNatF w * ofNatF (d + w - 2)) / (ofNatF (d + w - 2) * ofNatF (d + w - 1))) /
          ((ofNatF 2 * ofNatF w) / F.sqrt (ofNatF (d + w - 1))) =
        F.one / (ofNatF 2 * F.sqrt (ofNatF (d + w - 1))) := by
      have h2sb1_ne : ofNatF 2 * F.sqrt (ofNatF (d + w - 1)) ≠ F.zero :=
        ne_of_gtF (mul_posF (ofNatF_pos (by omega)) hsb1_pos)
      apply mul_right_cancelF (ne_of_gtF hlb_pos)
      rw [div_mul_cancelF (ne_of_gtF hlb_pos)]
      apply mul_right_cancelF (ne_of_gtF hden_pos)
      rw [div_mul_cancelF (ne_of_gtF hden_pos)]
      -- RHS: (1 / (2*√B1)) * ((2*w) / √B1) * (B0 * B1) = w * B0
      rw [div_mul_divF _ _ _ _ h2sb1_ne (ne_of_gtF hsb1_pos), one_mulF,
          mul_assocF (ofNatF 2) (F.sqrt (ofNatF (d + w - 1))),
          sqrt_mul_selfF (le_of_ltF hB1pos), div_mul_eq_mul_divF]
      have h2B1_ne : (ofNatF 2 : K) * ofNatF (d + w - 1) ≠ F.zero :=
        ne_of_gtF (mul_posF (ofNatF_pos (by omega)) hB1pos)
      apply mul_right_cancelF h2B1_ne
      rw [div_mul_cancelF h2B1_ne]
      -- Goal: (w * B0) * (2 * B1) = (2 * w) * (B0 * B1)
      have hL : ((ofNatF w : K) * ofNatF (d + w - 2)) * (ofNatF 2 * ofNatF (d + w - 1)) =
                (ofNatF 2 * ofNatF w) * (ofNatF (d + w - 2) * ofNatF (d + w - 1)) := by
        rw [← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul]
        congr 1; grind
      exact hL
    have hstep2 : F.one / (ofNatF 2 * F.sqrt (ofNatF (d + w - 1))) ≤
                  F.one / (ofNatF 2 * F.sqrt (ofNatF d)) := by
      apply div_le_div_of_nonneg_leftF (le_of_ltF F.zero_lt_one)
        (mul_posF (ofNatF_pos (by omega)) hsd_pos)
      apply mul_le_mul_of_nonneg_leftF _ (ofNatF_nonneg 2)
      exact sqrt_le_sqrtF (ofNatF_nonneg d) (ofNatF_le (by omega))
    exact le_transF (by rw [← hsimp]; exact hstep1) hstep2

/-- Lemma 1b (New-Edge Lower Bound):
    For all integers `du, dv` with `du + dv ≥ 1`,
    `(√(du + 1) + √(dv + 1)) / 2 < h(du + 1, dv + 1)`. -/
theorem h_new_edge_gt {du dv : Nat} (h : 1 ≤ du + dv) :
    (F.sqrt (ofNatF (du + 1)) + F.sqrt (ofNatF (dv + 1))) / ofNatF 2 <
    hWeight (du + 1) (dv + 1) := by
  have hsum3 : 3 ≤ (du + 1) + (dv + 1) := by omega
  rw [hWeight_eq hsum3]
  have h2pos : F.zero < (ofNatF 2 : K) := ofNatF_pos (by omega)
  have h4pos : F.zero < (ofNatF 4 : K) := ofNatF_pos (by omega)
  have hsum_eq : (ofNatF (du + 1) : K) + ofNatF (dv + 1) = ofNatF (du + dv + 2) := by
    rw [← ofNatF_add]; congr 1; omega
  have hle1 : F.sqrt (ofNatF (du + 1)) + F.sqrt (ofNatF (dv + 1)) ≤
              F.sqrt (ofNatF 2 * ofNatF (du + dv + 2)) := by
    rw [← hsum_eq]
    exact sqrt_add_sqrt_leF (ofNatF_nonneg _) (ofNatF_nonneg _)
  have hdiv1 : (F.sqrt (ofNatF (du + 1)) + F.sqrt (ofNatF (dv + 1))) / ofNatF 2 ≤
               F.sqrt (ofNatF (du + dv + 2) / ofNatF 2) := by
    have hle2 := div_le_div_of_nonneg_rightF hle1 h2pos
    have heq : F.sqrt (ofNatF 2 * ofNatF (du + dv + 2)) / ofNatF 2 =
               F.sqrt (ofNatF (du + dv + 2) / ofNatF 2) := by
      apply (sqrt_uniqueF (div_nonnegF (sqrt_nonnegF (mul_nonnegF (le_of_ltF h2pos) (ofNatF_nonneg _))) h2pos) _).symm
      rw [div_mul_divF _ _ _ _ (ne_of_gtF h2pos) (ne_of_gtF h2pos),
          sqrt_mul_selfF (mul_nonnegF (le_of_ltF h2pos) (ofNatF_nonneg _))]
      have h22 : (ofNatF 2 : K) * ofNatF 2 ≠ F.zero := ne_of_gtF (mul_posF h2pos h2pos)
      apply mul_right_cancelF (ne_of_gtF h2pos)
      rw [div_mul_cancelF (ne_of_gtF h2pos)]
      apply mul_right_cancelF (ne_of_gtF h2pos)
      rw [mul_assocF, div_mul_cancelF h22, mul_commF]
    rwa [heq] at hle2
  have hlt2 : F.sqrt (ofNatF (du + dv + 2) / ofNatF 2) <
              F.sqrt (ofNatF ((du + 1) * (du + 1) + (dv + 1) * (dv + 1)) /
                      ofNatF ((du + 1) + (dv + 1) - 2)) := by
    apply sqrt_lt_sqrtF (div_nonnegF (ofNatF_nonneg _) h2pos)
    have hden_eq : (du + 1) + (dv + 1) - 2 = du + dv := by omega
    rw [hden_eq]
    have hd_pos : F.zero < (ofNatF (du + dv) : K) := ofNatF_pos (by omega)
    rw [div_lt_iffF h2pos, div_mul_eq_mul_divF, lt_div_iffF hd_pos]
    rw [← ofNatF_mul, ← ofNatF_mul]
    apply ofNatF_lt
    -- Need (du + dv + 2) * (du + dv) < ((du+1)^2 + (dv+1)^2) * 2
    -- Note 2*((du+1)^2 + (dv+1)^2) - (du+dv+2)*(du+dv) = (du - dv)^2 + 2*(du+dv+2) > 0!
    have hint : ((du + dv + 2) * (du + dv) : Int) <
                (((du + 1) * (du + 1) + (dv + 1) * (dv + 1)) * 2 : Int) := by
      have hdiff :
          (((du + 1) * (du + 1) + (dv + 1) * (dv + 1)) * 2 : Int) -
          ((du + dv + 2) * (du + dv) : Int) =
          ((du : Int) - (dv : Int)) * ((du : Int) - (dv : Int)) + 2 * ((du : Int) + (dv : Int) + 2) := by
        grind
      have hsq : 0 ≤ ((du : Int) - (dv : Int)) * ((du : Int) - (dv : Int)) := int_sq_nonneg _
      omega
    exact Int.ofNat_lt.1 hint
  exact lt_of_le_of_ltF hdiv1 hlt2

/-- Lemma 2a (Primary Pair Balancing Lower Bound):
    For all integers `n, a, b` with `1 ≤ b`, `b + 2 ≤ a`, `a + b ≤ n`,
    `(a - b - 1) * √n / (2 * √2) < (a-1)(b+1) h(n-a+1, n-b-1) - ab h(n-a, n-b)`. -/
theorem deltaA_gt {n a b : Nat} (hb : 1 ≤ b) (hab : b + 2 ≤ a) (hsum : a + b ≤ n) :
    ofNatF (a - b - 1) * F.sqrt (ofNatF n) / (ofNatF 2 * F.sqrt (ofNatF 2)) <
    ofNatF ((a - 1) * (b + 1)) * hWeight (n - a + 1) (n - b - 1) -
    ofNatF (a * b) * hWeight (n - a) (n - b) := by
  have hD_ge : 2 ≤ 2 * n - a - b - 2 := by omega
  have hD_eq1 : (n - a + 1) + (n - b - 1) - 2 = 2 * n - a - b - 2 := by omega
  have hD_eq0 : (n - a) + (n - b) - 2 = 2 * n - a - b - 2 := by omega
  have hsum1 : 3 ≤ (n - a + 1) + (n - b - 1) := by omega
  have hsum0 : 3 ≤ (n - a) + (n - b) := by omega
  rw [hWeight_eq hsum1, hWeight_eq hsum0, hD_eq1, hD_eq0]
  let t : Nat := a - b - 1
  let P0 : Nat := a * b
  let P1 : Nat := (a - 1) * (b + 1)
  let Q1 : Nat := (n - a + 1) * (n - a + 1) + (n - b - 1) * (n - b - 1)
  let Q0 : Nat := (n - a) * (n - a) + (n - b) * (n - b)
  let D : Nat := 2 * n - a - b - 2
  change ofNatF t * F.sqrt (ofNatF n) / (ofNatF 2 * F.sqrt (ofNatF 2)) <
         ofNatF P1 * F.sqrt (ofNatF Q1 / ofNatF D) - ofNatF P0 * F.sqrt (ofNatF Q0 / ofNatF D)
  have ht_pos : 1 ≤ t := by omega
  have hP1 : P1 = P0 + t := by
    have h2 : (P1 : Int) = (P0 : Int) + (t : Int) := by
      dsimp only [P1, P0, t]
      have ha1 : ((a - 1 : Nat) : Int) = (a : Int) - 1 := by omega
      have ht' : ((a - b - 1 : Nat) : Int) = (a : Int) - (b : Int) - 1 := by omega
      have h1 : (((a - 1) * (b + 1) : Nat) : Int) = ((a - 1 : Nat) : Int) * ((b : Int) + 1) := by grind
      have h0 : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by grind
      rw [h1, h0, ha1, ht']; grind
    omega
  have hQ0 : Q0 = Q1 + 2 * t := by
    have h2 : (Q0 : Int) = (Q1 : Int) + 2 * (t : Int) := by
      dsimp only [Q0, Q1, t]
      have hna : ((n - a : Nat) : Int) = (n : Int) - (a : Int) := by omega
      have hnb : ((n - b : Nat) : Int) = (n : Int) - (b : Int) := by omega
      have hnb1 : ((n - b - 1 : Nat) : Int) = (n : Int) - (b : Int) - 1 := by omega
      have ht' : ((a - b - 1 : Nat) : Int) = (a : Int) - (b : Int) - 1 := by omega
      have e1 : (((n - a) * (n - a) + (n - b) * (n - b) : Nat) : Int) =
          ((n - a : Nat) : Int) * ((n - a : Nat) : Int) + ((n - b : Nat) : Int) * ((n - b : Nat) : Int) := by grind
      have e2 : (((n - a + 1) * (n - a + 1) + (n - b - 1) * (n - b - 1) : Nat) : Int) =
          (((n - a : Nat) : Int) + 1) * (((n - a : Nat) : Int) + 1) + ((n - b - 1 : Nat) : Int) * ((n - b - 1 : Nat) : Int) := by grind
      rw [e1, e2, hna, hnb, hnb1, ht']; grind
    omega
  have hQ1_ge_2P0 : 2 * P0 ≤ Q1 := by
    have h2 : 4 * (P0 : Int) ≤ 2 * (Q1 : Int) := by
      dsimp only [P0, Q1]
      have hna : ((n - a : Nat) : Int) = (n : Int) - (a : Int) := by omega
      have hnb1 : ((n - b - 1 : Nat) : Int) = (n : Int) - (b : Int) - 1 := by omega
      have e2 : (((n - a + 1) * (n - a + 1) + (n - b - 1) * (n - b - 1) : Nat) : Int) =
          (((n - a : Nat) : Int) + 1) * (((n - a : Nat) : Int) + 1) + ((n - b - 1 : Nat) : Int) * ((n - b - 1 : Nat) : Int) := by grind
      have eP : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by grind
      have hident :
          2 * ((((n - a : Nat) : Int) + 1) * (((n - a : Nat) : Int) + 1) +
               ((n - b - 1 : Nat) : Int) * ((n - b - 1 : Nat) : Int)) -
          4 * ((a : Int) * (b : Int)) =
          ((a : Int) - (b : Int) - 2) * ((a : Int) - (b : Int) - 2) +
          ((a : Int) - (b : Int)) * ((a : Int) - (b : Int)) +
          4 * (n : Int) * ((n : Int) - (a : Int) - (b : Int)) := by
        rw [hna, hnb1]; grind
      rw [e2, eP]
      have s1 : 0 ≤ ((a : Int) - (b : Int) - 2) * ((a : Int) - (b : Int) - 2) := int_sq_nonneg _
      have s2 : 0 ≤ ((a : Int) - (b : Int)) * ((a : Int) - (b : Int)) := int_sq_nonneg _
      have s3 : 0 ≤ 4 * (n : Int) * ((n : Int) - (a : Int) - (b : Int)) :=
        Int.mul_nonneg (by omega) (by omega)
      omega
    omega
  have h2Q1_ge : (2 * n - a - b) * (2 * n - a - b) ≤ 2 * Q1 := by
    have h2 : (((2 * n - a - b) * (2 * n - a - b) : Nat) : Int) ≤ 2 * (Q1 : Int) := by
      dsimp only [Q1]
      have hna : ((n - a : Nat) : Int) = (n : Int) - (a : Int) := by omega
      have hnb1 : ((n - b - 1 : Nat) : Int) = (n : Int) - (b : Int) - 1 := by omega
      have h2n : ((2 * n - a - b : Nat) : Int) = 2 * (n : Int) - (a : Int) - (b : Int) := by omega
      have e1 : (((2 * n - a - b) * (2 * n - a - b) : Nat) : Int) =
          ((2 * n - a - b : Nat) : Int) * ((2 * n - a - b : Nat) : Int) := by grind
      have e2 : (((n - a + 1) * (n - a + 1) + (n - b - 1) * (n - b - 1) : Nat) : Int) =
          (((n - a : Nat) : Int) + 1) * (((n - a : Nat) : Int) + 1) + ((n - b - 1 : Nat) : Int) * ((n - b - 1 : Nat) : Int) := by grind
      have hident :
          2 * ((((n - a : Nat) : Int) + 1) * (((n - a : Nat) : Int) + 1) +
               ((n - b - 1 : Nat) : Int) * ((n - b - 1 : Nat) : Int)) -
          ((2 * n - a - b : Nat) : Int) * ((2 * n - a - b : Nat) : Int) =
          ((a : Int) - (b : Int) - 2) * ((a : Int) - (b : Int) - 2) := by
        rw [hna, hnb1, h2n]; grind
      rw [e1, e2]
      have s1 : 0 ≤ ((a : Int) - (b : Int) - 2) * ((a : Int) - (b : Int) - 2) := int_sq_nonneg _
      omega
    exact Int.ofNat_le.1 h2
  have hQ1_pos : 0 < Q1 := by
    have : 0 < P0 := Nat.mul_pos (by omega) hb
    omega
  have hDpos : F.zero < (ofNatF D : K) := ofNatF_pos (by omega)
  have hsDpos : F.zero < F.sqrt (ofNatF D) := sqrt_posF hDpos
  have hsQ1pos : F.zero < F.sqrt (ofNatF Q1) := sqrt_posF (ofNatF_pos hQ1_pos)
  have hsQ0pos : F.zero < F.sqrt (ofNatF Q0) := sqrt_posF (ofNatF_pos (by omega))
  -- Factor out 1 / √D
  rw [sqrt_divF (ofNatF_nonneg Q1) hDpos, sqrt_divF (ofNatF_nonneg Q0) hDpos,
      mul_div_assocF, mul_div_assocF, div_sub_div_sameF]
  -- Step 1: P1 * √Q1 - P0 * √Q0 > t * √Q1 / 2
  have hnum_gt : ofNatF t * F.sqrt (ofNatF Q1) / ofNatF 2 <
                 ofNatF P1 * F.sqrt (ofNatF Q1) - ofNatF P0 * F.sqrt (ofNatF Q0) := by
    have hrew : ofNatF P1 * F.sqrt (ofNatF Q1) - ofNatF P0 * F.sqrt (ofNatF Q0) =
                ofNatF t * F.sqrt (ofNatF Q1) - ofNatF P0 * (F.sqrt (ofNatF Q0) - F.sqrt (ofNatF Q1)) := by
      rw [hP1, ofNatF_add, right_distribF, mul_subF]
      generalize ofNatF P0 * F.sqrt (ofNatF Q1) = X
      generalize ofNatF t * F.sqrt (ofNatF Q1) = Y
      generalize ofNatF P0 * F.sqrt (ofNatF Q0) = Z
      -- (X + Y) - Z = Y - (Z - X)
      rw [sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF, neg_addF, neg_negF]
      calc (X + Y) + -Z = Y + (X + -Z) := by rw [add_commF X Y, add_assocF]
        _ = Y + (-Z + X) := by rw [add_commF X (-Z)]
    rw [hrew]
    have hQ0_gt_Q1 : (ofNatF Q1 : K) < ofNatF Q0 := ofNatF_lt (by omega)
    have hsQ_sum_gt : ofNatF 2 * F.sqrt (ofNatF Q1) < F.sqrt (ofNatF Q0) + F.sqrt (ofNatF Q1) := by
      have h1 : F.sqrt (ofNatF Q1) < F.sqrt (ofNatF Q0) := sqrt_lt_sqrtF (ofNatF_nonneg Q1) hQ0_gt_Q1
      have h2 := add_lt_add_rightF h1 (F.sqrt (ofNatF Q1))
      have heq : F.sqrt (ofNatF Q1) + F.sqrt (ofNatF Q1) = ofNatF 2 * F.sqrt (ofNatF Q1) := by
        have h2d : (ofNatF 2 : K) = F.one + F.one := by
          change (F.zero + F.one) + F.one = F.one + F.one; rw [zero_addF]
        rw [h2d, right_distribF, one_mulF]
      rwa [heq] at h2
    have hsQ_diff : F.sqrt (ofNatF Q0) - F.sqrt (ofNatF Q1) =
                    (ofNatF 2 * ofNatF t) / (F.sqrt (ofNatF Q0) + F.sqrt (ofNatF Q1)) := by
      rw [sqrt_sub_sqrtF (ofNatF_nonneg Q0) (ofNatF_nonneg Q1) (add_posF hsQ0pos hsQ1pos),
          hQ0, ofNatF_add, add_commF (ofNatF Q1), add_sub_cancelF, ofNatF_mul]
    have h2sQ1_pos : F.zero < ofNatF 2 * F.sqrt (ofNatF Q1) := mul_posF (ofNatF_pos (by omega)) hsQ1pos
    have hdiff_lt : F.sqrt (ofNatF Q0) - F.sqrt (ofNatF Q1) <
                    (ofNatF 2 * ofNatF t) / (ofNatF 2 * F.sqrt (ofNatF Q1)) := by
      rw [hsQ_diff]
      exact div_lt_div_of_pos_leftF (mul_posF (ofNatF_pos (by omega)) (ofNatF_pos (by omega)))
        h2sQ1_pos hsQ_sum_gt
    have hcancel2 : (ofNatF 2 * ofNatF t) / (ofNatF 2 * F.sqrt (ofNatF Q1)) =
                    ofNatF t / F.sqrt (ofNatF Q1) := by
      have h2ne : (ofNatF 2 : K) ≠ F.zero := ne_of_gtF (ofNatF_pos (by omega))
      apply mul_right_cancelF (ne_of_gtF hsQ1pos)
      rw [div_mul_cancelF (ne_of_gtF hsQ1pos)]
      apply mul_right_cancelF h2ne
      rw [mul_assocF, mul_commF (F.sqrt (ofNatF Q1)) (ofNatF 2),
          div_mul_cancelF (ne_of_gtF h2sQ1_pos), mul_commF]
    rw [hcancel2] at hdiff_lt
    have hP0_pos : F.zero < (ofNatF P0 : K) := ofNatF_pos (Nat.mul_pos (by omega) hb)
    have hmul_lt := mul_lt_mul_of_pos_leftF hdiff_lt hP0_pos
    -- Also P0 * (t / √Q1) ≤ t * √Q1 / 2 since 2 * P0 ≤ Q1!
    have hP0_le : ofNatF P0 * (ofNatF t / F.sqrt (ofNatF Q1)) ≤
                  ofNatF t * F.sqrt (ofNatF Q1) / ofNatF 2 := by
      rw [mul_div_assocF, div_le_iffF hsQ1pos, div_mul_eq_mul_divF, le_div_iffF (ofNatF_pos (by omega))]
      rw [mul_assocF (ofNatF t) (F.sqrt (ofNatF Q1)), sqrt_mul_selfF (ofNatF_nonneg Q1)]
      have h1 : ((ofNatF P0 : K) * ofNatF t) * ofNatF 2 = ofNatF t * (ofNatF 2 * ofNatF P0) := by
        rw [← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul]; congr 1; grind
      rw [h1]
      apply mul_le_mul_of_nonneg_leftF _ (ofNatF_nonneg t)
      rw [← ofNatF_mul]; exact ofNatF_le hQ1_ge_2P0
    have hcomb : ofNatF P0 * (F.sqrt (ofNatF Q0) - F.sqrt (ofNatF Q1)) <
                 ofNatF t * F.sqrt (ofNatF Q1) / ofNatF 2 :=
      lt_of_lt_of_leF hmul_lt hP0_le
    -- Therefore t*√Q1 / 2 = t*√Q1 - t*√Q1 / 2 < t*√Q1 - P0*(√Q0 - √Q1)
    have hhalf : ofNatF t * F.sqrt (ofNatF Q1) / ofNatF 2 =
                 ofNatF t * F.sqrt (ofNatF Q1) - ofNatF t * F.sqrt (ofNatF Q1) / ofNatF 2 := by
      symm
      rw [sub_eq_iff_eq_addF, div_add_div_sameF]
      have h2pos : F.zero < (ofNatF 2 : K) := ofNatF_pos (by omega)
      apply mul_right_cancelF (ne_of_gtF h2pos)
      rw [div_mul_cancelF (ne_of_gtF h2pos)]
      have h2d : (ofNatF 2 : K) = F.one + F.one := by
        change (F.zero + F.one) + F.one = F.one + F.one; rw [zero_addF]
      rw [mul_commF _ (ofNatF 2), h2d, right_distribF, one_mulF]
    rw [hhalf]
    have hneg_lt : -(ofNatF t * F.sqrt (ofNatF Q1) / ofNatF 2) <
                   -(ofNatF P0 * (F.sqrt (ofNatF Q0) - F.sqrt (ofNatF Q1))) := by
      have := add_lt_add_leftF (add_lt_add_rightF hcomb (-(ofNatF P0 * (F.sqrt (ofNatF Q0) - F.sqrt (ofNatF Q1)))))
        (-(ofNatF t * F.sqrt (ofNatF Q1) / ofNatF 2))
      rw [add_right_negF, add_zeroF, ← add_assocF, add_left_negF, zero_addF] at this
      exact this
    exact add_lt_add_leftF hneg_lt _
  -- Step 2: (t * √Q1 / 2) / √D ≥ t * √n / (2 * √2)
  have hstep2 : ofNatF t * F.sqrt (ofNatF n) / (ofNatF 2 * F.sqrt (ofNatF 2)) ≤
                (ofNatF t * F.sqrt (ofNatF Q1) / ofNatF 2) / F.sqrt (ofNatF D) := by
    have h2pos : F.zero < (ofNatF 2 : K) := ofNatF_pos (by omega)
    have hs2pos : F.zero < F.sqrt (ofNatF 2) := sqrt_posF h2pos
    rw [div_divF _ _ _ (ne_of_gtF h2pos) (ne_of_gtF hsDpos)]
    have hden1 : F.zero < ofNatF 2 * F.sqrt (ofNatF 2) := mul_posF h2pos hs2pos
    have hden2 : F.zero < ofNatF 2 * F.sqrt (ofNatF D) := mul_posF h2pos hsDpos
    rw [div_le_iffF hden1, div_mul_eq_mul_divF, le_div_iffF hden2]
    -- Need: (t * √n) * (2 * √D) ≤ (t * √Q1) * (2 * √2)
    have hcore : F.sqrt (ofNatF n) * F.sqrt (ofNatF D) ≤ F.sqrt (ofNatF Q1) * F.sqrt (ofNatF 2) := by
      rw [← sqrt_mulF (ofNatF_nonneg n) (ofNatF_nonneg D),
          ← sqrt_mulF (ofNatF_nonneg Q1) (ofNatF_nonneg 2)]
      apply sqrt_le_sqrtF (mul_nonnegF (ofNatF_nonneg n) (ofNatF_nonneg D))
      rw [← ofNatF_mul, ← ofNatF_mul]
      apply ofNatF_le
      -- n * D ≤ (2*n - a - b) * (2*n - a - b) ≤ 2 * Q1 = Q1 * 2
      have h1 : n ≤ 2 * n - a - b := by omega
      have h2 : D ≤ 2 * n - a - b := by omega
      have h3 : n * D ≤ (2 * n - a - b) * (2 * n - a - b) := Nat.mul_le_mul h1 h2
      have h4 : Q1 * 2 = 2 * Q1 := Nat.mul_comm Q1 2
      omega
    have hmul := mul_le_mul_of_nonneg_leftF hcore (mul_nonnegF (ofNatF_nonneg t) (ofNatF_nonneg 2))
    have hL : (ofNatF t * ofNatF 2) * (F.sqrt (ofNatF n) * F.sqrt (ofNatF D)) =
              (ofNatF t * F.sqrt (ofNatF n)) * (ofNatF 2 * F.sqrt (ofNatF D)) := by
      rw [mul_assocF, ← mul_assocF (ofNatF 2) (F.sqrt (ofNatF n)), mul_commF (ofNatF 2) (F.sqrt (ofNatF n)),
          mul_assocF (F.sqrt (ofNatF n)) (ofNatF 2), ← mul_assocF]
    have hR : (ofNatF t * ofNatF 2) * (F.sqrt (ofNatF Q1) * F.sqrt (ofNatF 2)) =
              (ofNatF t * F.sqrt (ofNatF Q1)) * (ofNatF 2 * F.sqrt (ofNatF 2)) := by
      rw [mul_assocF, ← mul_assocF (ofNatF 2) (F.sqrt (ofNatF Q1)), mul_commF (ofNatF 2) (F.sqrt (ofNatF Q1)),
          mul_assocF (F.sqrt (ofNatF Q1)) (ofNatF 2), ← mul_assocF]
    rwa [hL, hR] at hmul
  exact lt_of_le_of_ltF hstep2 (div_lt_div_of_pos_rightF hnum_gt hsDpos)

/-! ### Exact Integer SOS Polynomial Certificates for `D1` and `D2` -/

private def polyD1 (n u v : Int) : Int :=
  let B := u + v - 2
  let Cv := v * v + (v - 2) * (v - 2)
  (B * B - 1) * v * (6 * n + 5 * B) - 32 * (u - 2) * (n - u) * Cv

private def polyD2 (n u v : Int) : Int :=
  let B := u + v - 2
  let Cv := v * v + (v - 2) * (v - 2)
  (B * B - 1) * v * (6 * n + 5 * B) - 32 * (u - 2) * (B * (Cv - (B * B - 1)) + (n - u) * Cv)

private theorem polyD1_endA {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ polyD1 (x + y + 5) (x + 3) (y + 4) := by
  have hid : polyD1 (x + y + 5) (x + 3) (y + 4) =
      4000 + 3168 * y + 1976 * x + 962 * (y * y) + 726 * (x * y) + 660 * (x * x) +
      25 * (y * ((y - x) * (y - x))) + 120 * (y * y * y) + 272 * (x * x * y) + 44 * (x * x * x) +
      y * y * ((3 * y - 5 * x) * (3 * y - 5 * x)) + 2 * (y * y * ((y - x) * (y - x))) +
      3 * (x * y * y * y) + 6 * (x * x * y * y) + 11 * (x * x * x * y) := by
    unfold polyD1; grind
  rw [hid]
  have h1 : 0 ≤ y * y := int_sq_nonneg y
  have h2 : 0 ≤ x * x := int_sq_nonneg x
  have h3 : 0 ≤ x * y := Int.mul_nonneg hx hy
  have h4 : 0 ≤ (y - x) * (y - x) := int_sq_nonneg _
  have h5 : 0 ≤ (3 * y - 5 * x) * (3 * y - 5 * x) := int_sq_nonneg _
  have h6 : 0 ≤ y * ((y - x) * (y - x)) := Int.mul_nonneg hy h4
  have h7 : 0 ≤ y * y * y := Int.mul_nonneg h1 hy
  have h8 : 0 ≤ x * x * y := Int.mul_nonneg h2 hy
  have h9 : 0 ≤ x * x * x := Int.mul_nonneg h2 hx
  have h10 : 0 ≤ y * y * ((3 * y - 5 * x) * (3 * y - 5 * x)) := Int.mul_nonneg h1 h5
  have h11 : 0 ≤ y * y * ((y - x) * (y - x)) := Int.mul_nonneg h1 h4
  have h12 : 0 ≤ x * y * y * y := Int.mul_nonneg (Int.mul_nonneg h3 hy) hy
  have h13 : 0 ≤ x * x * y * y := Int.mul_nonneg h8 hy
  have h14 : 0 ≤ x * x * x * y := Int.mul_nonneg h9 hy
  omega

private theorem polyD1_endB {x d : Int} (hx : 0 ≤ x) (hd : 0 ≤ d) :
    0 ≤ polyD1 (x + d + 5) (x + 3) (x + d + 4) := by
  have hid : polyD1 (x + d + 5) (x + 3) (x + d + 4) =
      4000 + 3168 * d + 5208 * x + 962 * (d * d) + 2650 * (x * d) + 2748 * (x * x) +
      145 * (d * d * d) + 365 * (x * d * d) + 868 * (x * x * d) + 668 * (x * x * x) +
      11 * (d * d * d * d) + 7 * (x * d * d * d) + 40 * (x * x * d * d) +
      108 * (x * x * x * d) + 64 * (x * x * x * x) := by
    unfold polyD1; grind
  rw [hid]
  have h1 : 0 ≤ d * d := int_sq_nonneg d
  have h2 : 0 ≤ x * x := int_sq_nonneg x
  have h3 : 0 ≤ x * d := Int.mul_nonneg hx hd
  have h4 : 0 ≤ d * d * d := Int.mul_nonneg h1 hd
  have h5 : 0 ≤ x * d * d := Int.mul_nonneg h3 hd
  have h6 : 0 ≤ x * x * d := Int.mul_nonneg h2 hd
  have h7 : 0 ≤ x * x * x := Int.mul_nonneg h2 hx
  have h8 : 0 ≤ d * d * d * d := Int.mul_nonneg h4 hd
  have h9 : 0 ≤ x * d * d * d := Int.mul_nonneg h5 hd
  have h10 : 0 ≤ x * x * d * d := Int.mul_nonneg h6 hd
  have h11 : 0 ≤ x * x * x * d := Int.mul_nonneg h7 hd
  have h12 : 0 ≤ x * x * x * x := Int.mul_nonneg h7 hx
  omega

private theorem polyD1_endC {y d : Int} (hy : 0 ≤ y) (hd : 0 ≤ d) :
    0 ≤ polyD1 (y + d + 5) (y + d + 3) (y + 4) := by
  have hid : polyD1 (y + d + 5) (y + d + 3) (y + 4) =
      4000 + 1976 * d + 5208 * y + 660 * (d * d) + 2446 * (y * d) + 2748 * (y * y) +
      44 * (d * d * d) + 405 * (y * d * d) + 904 * (y * y * d) + 668 * (y * y * y) +
      11 * (y * d * d * d) + 60 * (y * y * d * d) + 108 * (y * y * y * d) + 64 * (y * y * y * y) := by
    unfold polyD1; grind
  rw [hid]
  have h1 : 0 ≤ d * d := int_sq_nonneg d
  have h2 : 0 ≤ y * y := int_sq_nonneg y
  have h3 : 0 ≤ y * d := Int.mul_nonneg hy hd
  have h4 : 0 ≤ d * d * d := Int.mul_nonneg h1 hd
  have h5 : 0 ≤ y * d * d := Int.mul_nonneg h3 hd
  have h6 : 0 ≤ y * y * d := Int.mul_nonneg h2 hd
  have h7 : 0 ≤ y * y * y := Int.mul_nonneg h2 hy
  have h9 : 0 ≤ y * d * d * d := Int.mul_nonneg h5 hd
  have h10 : 0 ≤ y * y * d * d := Int.mul_nonneg h6 hd
  have h11 : 0 ≤ y * y * y * d := Int.mul_nonneg h7 hd
  have h12 : 0 ≤ y * y * y * y := Int.mul_nonneg h7 hy
  omega

private theorem polyD2_endA {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ polyD2 (x + y + 5) (x + 3) (y + 4) := by
  have hid : polyD2 (x + y + 5) (x + 3) (y + 4) =
      4640 + 2976 * y + 4344 * x + 738 * (y * y) + 1110 * (x * y) + 2868 * (x * x) +
      y * ((10 * y - 13 * x) * (10 * y - 13 * x)) + 13 * (y * y * y) + 18 * (x * y * y) +
      800 * (x * x * y) + 556 * (x * x * x) +
      11 * ((y * y - 3 * x * y - x * x) * (y * y - 3 * x * y - x * x)) +
      3 * (x * y * ((y - 2 * x) * (y - 2 * x))) + 29 * (x * x * x * y) + 21 * (x * x * x * x) := by
    unfold polyD2; grind
  rw [hid]
  have h1 : 0 ≤ y * y := int_sq_nonneg y
  have h2 : 0 ≤ x * x := int_sq_nonneg x
  have h3 : 0 ≤ x * y := Int.mul_nonneg hx hy
  have h4 : 0 ≤ (10 * y - 13 * x) * (10 * y - 13 * x) := int_sq_nonneg _
  have h5 : 0 ≤ (y * y - 3 * x * y - x * x) * (y * y - 3 * x * y - x * x) := int_sq_nonneg _
  have h6 : 0 ≤ (y - 2 * x) * (y - 2 * x) := int_sq_nonneg _
  have h7 : 0 ≤ y * ((10 * y - 13 * x) * (10 * y - 13 * x)) := Int.mul_nonneg hy h4
  have h8 : 0 ≤ y * y * y := Int.mul_nonneg h1 hy
  have h9 : 0 ≤ x * y * y := Int.mul_nonneg h3 hy
  have h10 : 0 ≤ x * x * y := Int.mul_nonneg h2 hy
  have h11 : 0 ≤ x * x * x := Int.mul_nonneg h2 hx
  have h12 : 0 ≤ x * y * ((y - 2 * x) * (y - 2 * x)) := Int.mul_nonneg h3 h6
  have h13 : 0 ≤ x * x * x * y := Int.mul_nonneg h11 hy
  have h14 : 0 ≤ x * x * x * x := Int.mul_nonneg h11 hx
  omega

private theorem polyD2_endB {x d : Int} (hx : 0 ≤ x) (hd : 0 ≤ d) :
    0 ≤ polyD2 (x + d + 5) (x + 3) (x + d + 4) := by
  have hid : polyD2 (x + d + 5) (x + 3) (x + d + 4) =
      4640 + 2976 * d + 7384 * x + 738 * (d * d) + 2586 * (x * d) + 5116 * (x * x) +
      113 * (d * d * d) + 77 * (x * d * d) + 1060 * (x * x * d) + 1628 * (x * x * x) +
      10 * ((d * d - x * d - 2 * x * x) * (d * d - x * d - 2 * x * x)) +
      (d * d - 3 * x * d - 2 * x * x) * (d * d - 3 * x * d - 2 * x * x) +
      x * d * d * d + x * x * d * d + 120 * (x * x * x * d) + 148 * (x * x * x * x) := by
    unfold polyD2; grind
  rw [hid]
  have h1 : 0 ≤ d * d := int_sq_nonneg d
  have h2 : 0 ≤ x * x := int_sq_nonneg x
  have h3 : 0 ≤ x * d := Int.mul_nonneg hx hd
  have h4 : 0 ≤ d * d * d := Int.mul_nonneg h1 hd
  have h5 : 0 ≤ x * d * d := Int.mul_nonneg h3 hd
  have h6 : 0 ≤ x * x * d := Int.mul_nonneg h2 hd
  have h7 : 0 ≤ x * x * x := Int.mul_nonneg h2 hx
  have h8 : 0 ≤ (d * d - x * d - 2 * x * x) * (d * d - x * d - 2 * x * x) := int_sq_nonneg _
  have h9 : 0 ≤ (d * d - 3 * x * d - 2 * x * x) * (d * d - 3 * x * d - 2 * x * x) := int_sq_nonneg _
  have h10 : 0 ≤ x * d * d * d := Int.mul_nonneg h5 hd
  have h11 : 0 ≤ x * x * d * d := Int.mul_nonneg h6 hd
  have h12 : 0 ≤ x * x * x * d := Int.mul_nonneg h7 hd
  have h13 : 0 ≤ x * x * x * x := Int.mul_nonneg h7 hx
  omega

private theorem polyD2_endC {y d : Int} (hy : 0 ≤ y) (hd : 0 ≤ d) :
    0 ≤ polyD2 (y + d + 5) (y + d + 3) (y + 4) := by
  have hid : polyD2 (y + d + 5) (y + d + 3) (y + 4) =
      4640 + 4344 * d + 7384 * y + 2868 * (d * d) + 7246 * (y * d) + 5116 * (y * y) +
      556 * (d * d * d) + 2613 * (y * d * d) + 3592 * (y * y * d) + 1628 * (y * y * y) +
      32 * (d * d * d * d) + 235 * (y * d * d * d) + 572 * (y * y * d * d) +
      556 * (y * y * y * d) + 192 * (y * y * y * y) := by
    unfold polyD2; grind
  rw [hid]
  have h1 : 0 ≤ d * d := int_sq_nonneg d
  have h2 : 0 ≤ y * y := int_sq_nonneg y
  have h3 : 0 ≤ y * d := Int.mul_nonneg hy hd
  have h4 : 0 ≤ d * d * d := Int.mul_nonneg h1 hd
  have h5 : 0 ≤ y * d * d := Int.mul_nonneg h3 hd
  have h6 : 0 ≤ y * y * d := Int.mul_nonneg h2 hd
  have h7 : 0 ≤ y * y * y := Int.mul_nonneg h2 hy
  have h8 : 0 ≤ d * d * d * d := Int.mul_nonneg h4 hd
  have h9 : 0 ≤ y * d * d * d := Int.mul_nonneg h5 hd
  have h10 : 0 ≤ y * y * d * d := Int.mul_nonneg h6 hd
  have h11 : 0 ≤ y * y * y * d := Int.mul_nonneg h7 hd
  have h12 : 0 ≤ y * y * y * y := Int.mul_nonneg h7 hy
  omega

/-- Affine interpolation in `n`: `polyD1 n u v ≥ 0` on the entire discrete domain. -/
theorem polyD1_nonneg {n u v : Int} (hu : 3 ≤ u) (hv : 4 ≤ v)
    (hnu : u + 2 ≤ n) (hnv : v + 1 ≤ n) (huv : n ≤ u + v - 2) :
    0 ≤ polyD1 n u v := by
  have hA : 0 ≤ polyD1 (u + v - 2) u v := by
    have := polyD1_endA (x := u - 3) (y := v - 4) (by omega) (by omega)
    have e1 : (u - 3) + (v - 4) + 5 = u + v - 2 := by omega
    have e2 : (u - 3) + 3 = u := by omega
    have e3 : (v - 4) + 4 = v := by omega
    rwa [e1, e2, e3] at this
  by_cases hcmp : v + 1 ≤ u + 2
  · have hC : 0 ≤ polyD1 (u + 2) u v := by
      have := polyD1_endC (y := v - 4) (d := u - v + 1) (by omega) (by omega)
      have e1 : (v - 4) + (u - v + 1) + 5 = u + 2 := by omega
      have e2 : (v - 4) + (u - v + 1) + 3 = u := by omega
      have e3 : (v - 4) + 4 = v := by omega
      rwa [e1, e2, e3] at this
    by_cases heq : u + 2 = u + v - 2
    · have : n = u + 2 := by omega
      rw [this]; exact hC
    · have hlen : 0 < (u + v - 2) - (u + 2) := by omega
      have haff : ((u + v - 2) - (u + 2)) * polyD1 n u v =
          ((u + v - 2) - n) * polyD1 (u + 2) u v + (n - (u + 2)) * polyD1 (u + v - 2) u v := by
        unfold polyD1; grind
      have hpos : 0 ≤ ((u + v - 2) - (u + 2)) * polyD1 n u v := by
        rw [haff]
        exact Int.add_nonneg (Int.mul_nonneg (by omega) hC) (Int.mul_nonneg (by omega) hA)
      exact Int.nonneg_of_mul_nonneg_right hpos hlen
  · have hB : 0 ≤ polyD1 (v + 1) u v := by
      have := polyD1_endB (x := u - 3) (d := v - u - 1) (by omega) (by omega)
      have e1 : (u - 3) + (v - u - 1) + 5 = v + 1 := by omega
      have e2 : (u - 3) + 3 = u := by omega
      have e3 : (u - 3) + (v - u - 1) + 4 = v := by omega
      rwa [e1, e2, e3] at this
    by_cases heq : v + 1 = u + v - 2
    · have : n = v + 1 := by omega
      rw [this]; exact hB
    · have hlen : 0 < (u + v - 2) - (v + 1) := by omega
      have haff : ((u + v - 2) - (v + 1)) * polyD1 n u v =
          ((u + v - 2) - n) * polyD1 (v + 1) u v + (n - (v + 1)) * polyD1 (u + v - 2) u v := by
        unfold polyD1; grind
      have hpos : 0 ≤ ((u + v - 2) - (v + 1)) * polyD1 n u v := by
        rw [haff]
        exact Int.add_nonneg (Int.mul_nonneg (by omega) hB) (Int.mul_nonneg (by omega) hA)
      exact Int.nonneg_of_mul_nonneg_right hpos hlen

/-- Affine interpolation in `n`: `polyD2 n u v ≥ 0` on the entire discrete domain. -/
theorem polyD2_nonneg {n u v : Int} (hu : 3 ≤ u) (hv : 4 ≤ v)
    (hnu : u + 2 ≤ n) (hnv : v + 1 ≤ n) (huv : n ≤ u + v - 2) :
    0 ≤ polyD2 n u v := by
  have hA : 0 ≤ polyD2 (u + v - 2) u v := by
    have := polyD2_endA (x := u - 3) (y := v - 4) (by omega) (by omega)
    have e1 : (u - 3) + (v - 4) + 5 = u + v - 2 := by omega
    have e2 : (u - 3) + 3 = u := by omega
    have e3 : (v - 4) + 4 = v := by omega
    rwa [e1, e2, e3] at this
  by_cases hcmp : v + 1 ≤ u + 2
  · have hC : 0 ≤ polyD2 (u + 2) u v := by
      have := polyD2_endC (y := v - 4) (d := u - v + 1) (by omega) (by omega)
      have e1 : (v - 4) + (u - v + 1) + 5 = u + 2 := by omega
      have e2 : (v - 4) + (u - v + 1) + 3 = u := by omega
      have e3 : (v - 4) + 4 = v := by omega
      rwa [e1, e2, e3] at this
    by_cases heq : u + 2 = u + v - 2
    · have : n = u + 2 := by omega
      rw [this]; exact hC
    · have hlen : 0 < (u + v - 2) - (u + 2) := by omega
      have haff : ((u + v - 2) - (u + 2)) * polyD2 n u v =
          ((u + v - 2) - n) * polyD2 (u + 2) u v + (n - (u + 2)) * polyD2 (u + v - 2) u v := by
        unfold polyD2; grind
      have hpos : 0 ≤ ((u + v - 2) - (u + 2)) * polyD2 n u v := by
        rw [haff]
        exact Int.add_nonneg (Int.mul_nonneg (by omega) hC) (Int.mul_nonneg (by omega) hA)
      exact Int.nonneg_of_mul_nonneg_right hpos hlen
  · have hB : 0 ≤ polyD2 (v + 1) u v := by
      have := polyD2_endB (x := u - 3) (d := v - u - 1) (by omega) (by omega)
      have e1 : (u - 3) + (v - u - 1) + 5 = v + 1 := by omega
      have e2 : (u - 3) + 3 = u := by omega
      have e3 : (u - 3) + (v - u - 1) + 4 = v := by omega
      rwa [e1, e2, e3] at this
    by_cases heq : v + 1 = u + v - 2
    · have : n = v + 1 := by omega
      rw [this]; exact hB
    · have hlen : 0 < (u + v - 2) - (v + 1) := by omega
      have haff : ((u + v - 2) - (v + 1)) * polyD2 n u v =
          ((u + v - 2) - n) * polyD2 (v + 1) u v + (n - (v + 1)) * polyD2 (u + v - 2) u v := by
        unfold polyD2; grind
      have hpos : 0 ≤ ((u + v - 2) - (v + 1)) * polyD2 n u v := by
        rw [haff]
        exact Int.add_nonneg (Int.mul_nonneg (by omega) hB) (Int.mul_nonneg (by omega) hA)
      exact Int.nonneg_of_mul_nonneg_right hpos hlen

/-- Auxiliary function `g(n, c, x) = x * h(n - x, n - c)`. -/
def gTerm (n c x : Nat) : K :=
  ofNatF x * hWeight (n - x) (n - c)

/-- Discrete second difference `d2_g(n, c, x) = g(x+1) - 2*g(x) + g(x-1)`. -/
def d2g (n c x : Nat) : K :=
  gTerm n c (x + 1) - ofNatF 2 * gTerm n c x + gTerm n c (x - 1)

/-- Linear lower bound `(6*n + 5*B) / 8 ≤ √(2 * n * B)` when `n ≤ B ≤ 2*n - 5`. -/
theorem sqrt_two_n_B_ge {n B : Nat} (hn : 5 ≤ n) (hB1 : n ≤ B) (hB2 : B + 1 ≤ 2 * n) :
    ofNatF (6 * n + 5 * B) / ofNatF 8 ≤ F.sqrt (ofNatF (2 * n * B)) := by
  have h8pos : F.zero < (ofNatF 8 : K) := ofNatF_pos (by omega)
  apply le_sqrt_of_sq_leF (div_nonnegF (ofNatF_nonneg _) h8pos)
  rw [div_mul_divF _ _ _ _ (ne_of_gtF h8pos) (ne_of_gtF h8pos),
      div_le_iffF (mul_posF h8pos h8pos),
      ← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul]
  apply ofNatF_le
  have hint : (((6 * n + 5 * B) * (6 * n + 5 * B) : Nat) : Int) ≤
              ((2 * n * B * (8 * 8) : Nat) : Int) := by
    have hdiff : ((2 * n * B * (8 * 8) : Nat) : Int) -
                 (((6 * n + 5 * B) * (6 * n + 5 * B) : Nat) : Int) =
                 (2 * (n : Int) - (B : Int)) * (25 * (B : Int) - 18 * (n : Int)) := by
      grind
    have hpos := Int.mul_nonneg (a := 2 * (n : Int) - (B : Int))
                                (b := 25 * (B : Int) - 18 * (n : Int)) (by omega) (by omega)
    omega
  exact Int.ofNat_le.1 hint

private theorem nat_D1_le {n u v : Nat} (hu : 3 ≤ u) (hv : 4 ≤ v)
    (hnu : u + 2 ≤ n) (hnv : v + 1 ≤ n) (huv : n + 2 ≤ u + v) :
    32 * (u - 2) * ((n - u) * (v * v + (v - 2) * (v - 2))) ≤
    ((u + v - 2) * (u + v - 2) - 1) * v * (6 * n + 5 * (u + v - 2)) := by
  have hD := polyD1_nonneg (n := n) (u := u) (v := v) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold polyD1 at hD
  have eB : ((u + v - 2 : Nat) : Int) = (u : Int) + (v : Int) - 2 := by omega
  have ev2 : ((v - 2 : Nat) : Int) = (v : Int) - 2 := by omega
  have eu2 : ((u - 2 : Nat) : Int) = (u : Int) - 2 := by omega
  have ex : ((n - u : Nat) : Int) = (n : Int) - (u : Int) := by omega
  have hB5 : 5 ≤ u + v - 2 := by omega
  have hB2ge : 1 ≤ (u + v - 2) * (u + v - 2) := Nat.mul_pos (by omega) (by omega)
  have eB2 : (((u + v - 2) * (u + v - 2) - 1 : Nat) : Int) =
      ((u + v - 2 : Nat) : Int) * ((u + v - 2 : Nat) : Int) - 1 := by omega
  have hint : ((32 * (u - 2) * ((n - u) * (v * v + (v - 2) * (v - 2))) : Nat) : Int) ≤
              ((((u + v - 2) * (u + v - 2) - 1) * v * (6 * n + 5 * (u + v - 2)) : Nat) : Int) := by
    have hL : ((32 * (u - 2) * ((n - u) * (v * v + (v - 2) * (v - 2))) : Nat) : Int) =
        32 * ((u - 2 : Nat) : Int) * (((n - u : Nat) : Int) * ((v : Int) * (v : Int) + ((v - 2 : Nat) : Int) * ((v - 2 : Nat) : Int))) := by grind
    have hR : ((((u + v - 2) * (u + v - 2) - 1) * v * (6 * n + 5 * (u + v - 2)) : Nat) : Int) =
        (((u + v - 2) * (u + v - 2) - 1 : Nat) : Int) * (v : Int) * (6 * (n : Int) + 5 * ((u + v - 2 : Nat) : Int)) := by grind
    rw [hL, hR, eB2, eB, ev2, eu2, ex]
    grind
  exact Int.ofNat_le.1 hint

private theorem nat_D2_le {n u v : Nat} (hu : 3 ≤ u) (hv : 4 ≤ v)
    (hnu : u + 2 ≤ n) (hnv : v + 1 ≤ n) (huv : n + 2 ≤ u + v)
    (hCv_gt : (u + v - 2) * (u + v - 2) - 1 < v * v + (v - 2) * (v - 2)) :
    32 * (u - 2) * ((u + v - 2) * (v * v + (v - 2) * (v - 2) - ((u + v - 2) * (u + v - 2) - 1)) +
                    (n - u) * (v * v + (v - 2) * (v - 2))) ≤
    ((u + v - 2) * (u + v - 2) - 1) * v * (6 * n + 5 * (u + v - 2)) := by
  have hD := polyD2_nonneg (n := n) (u := u) (v := v) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold polyD2 at hD
  have eB : ((u + v - 2 : Nat) : Int) = (u : Int) + (v : Int) - 2 := by omega
  have ev2 : ((v - 2 : Nat) : Int) = (v : Int) - 2 := by omega
  have eu2 : ((u - 2 : Nat) : Int) = (u : Int) - 2 := by omega
  have ex : ((n - u : Nat) : Int) = (n : Int) - (u : Int) := by omega
  have hB2ge : 1 ≤ (u + v - 2) * (u + v - 2) := Nat.mul_pos (by omega) (by omega)
  have eB2 : (((u + v - 2) * (u + v - 2) - 1 : Nat) : Int) =
      ((u + v - 2 : Nat) : Int) * ((u + v - 2 : Nat) : Int) - 1 := by omega
  have eSub : ((v * v + (v - 2) * (v - 2) - ((u + v - 2) * (u + v - 2) - 1) : Nat) : Int) =
      ((v * v + (v - 2) * (v - 2) : Nat) : Int) - (((u + v - 2) * (u + v - 2) - 1 : Nat) : Int) := by omega
  have eCv : ((v * v + (v - 2) * (v - 2) : Nat) : Int) =
      (v : Int) * (v : Int) + ((v - 2 : Nat) : Int) * ((v - 2 : Nat) : Int) := by grind
  have hint :
      ((32 * (u - 2) * ((u + v - 2) * (v * v + (v - 2) * (v - 2) - ((u + v - 2) * (u + v - 2) - 1)) +
                        (n - u) * (v * v + (v - 2) * (v - 2))) : Nat) : Int) ≤
      ((((u + v - 2) * (u + v - 2) - 1) * v * (6 * n + 5 * (u + v - 2)) : Nat) : Int) := by
    have hL :
        ((32 * (u - 2) * ((u + v - 2) * (v * v + (v - 2) * (v - 2) - ((u + v - 2) * (u + v - 2) - 1)) +
                          (n - u) * (v * v + (v - 2) * (v - 2))) : Nat) : Int) =
        32 * ((u - 2 : Nat) : Int) *
          (((u + v - 2 : Nat) : Int) * ((v * v + (v - 2) * (v - 2) - ((u + v - 2) * (u + v - 2) - 1) : Nat) : Int) +
           ((n - u : Nat) : Int) * ((v * v + (v - 2) * (v - 2) : Nat) : Int)) := by grind
    have hR : ((((u + v - 2) * (u + v - 2) - 1) * v * (6 * n + 5 * (u + v - 2)) : Nat) : Int) =
        (((u + v - 2) * (u + v - 2) - 1 : Nat) : Int) * (v : Int) * (6 * (n : Int) + 5 * ((u + v - 2 : Nat) : Int)) := by grind
    rw [hL, hR, eSub, eCv, eB2, eB, ev2, eu2, ex]
    grind
  exact Int.ofNat_le.1 hint

/-- Lemma 2b (Zero-Calculus Discrete Second-Difference Bound):
    For all integers `n, c, x` with `5 ≤ n`, `1 ≤ c`, `2 ≤ x`, `c + x + 2 ≤ n`, and `n - c ≥ 4`:
    `(n - x - 2) * d2g(n, c, x) ≤ √n / (2 * √2)`. -/
theorem d2g_bound {n c x : Nat} (hn : 5 ≤ n) (hc : 1 ≤ c) (hx : 2 ≤ x)
    (hcx : c + x + 2 ≤ n) (hv4 : 4 ≤ n - c) :
    ofNatF (n - x - 2) * d2g n c x ≤ F.sqrt (ofNatF n) / (ofNatF 2 * F.sqrt (ofNatF 2)) := by
  let u : Nat := n - x
  let v : Nat := n - c
  let B : Nat := u + v - 2
  let Cv : Nat := v * v + (v - 2) * (v - 2)
  have hu3 : 3 ≤ u := by omega
  have hu_le : u + 2 ≤ n := by omega
  have hv_le : v + 1 ≤ n := by omega
  have huv : n + 2 ≤ u + v := by omega
  have hB_ge : n ≤ B := by omega
  have hB5 : 5 ≤ B := by omega
  have hB_le : B + 1 ≤ 2 * n := by omega
  have hBm1_pos : F.zero < (ofNatF (B - 1) : K) := ofNatF_pos (by omega)
  have hB_pos : F.zero < (ofNatF B : K) := ofNatF_pos (by omega)
  have hBp1_pos : F.zero < (ofNatF (B + 1) : K) := ofNatF_pos (by omega)
  have hB2m1_pos : F.zero < (ofNatF (B * B - 1) : K) := ofNatF_pos (by
    have : 25 ≤ B * B := Nat.mul_le_mul hB5 hB5; omega)
  have hv_pos : F.zero < (ofNatF v : K) := ofNatF_pos (by omega)
  have hsB_pos : F.zero < F.sqrt (ofNatF B) := sqrt_posF hB_pos
  have h2_pos : F.zero < (ofNatF 2 : K) := ofNatF_pos (by omega)
  have hs2_pos : F.zero < F.sqrt (ofNatF 2) := sqrt_posF h2_pos
  have hsn_pos : F.zero < F.sqrt (ofNatF n) := sqrt_posF (ofNatF_pos (by omega))
  -- Define q(u-1), q(u), q(u+1) and F(u-1), F(u), F(u+1)
  have hs_m : 3 ≤ (u - 1) + v := by omega
  have hs_0 : 3 ≤ u + v := by omega
  have hs_p : 3 ≤ (u + 1) + v := by omega
  have e_xm1 : n - (x - 1) = u + 1 := by omega
  have e_xp1 : n - (x + 1) = u - 1 := by omega
  have e_Bm : (u - 1) + v - 2 = B - 1 := by omega
  have e_B0 : u + v - 2 = B := rfl
  have e_Bp : (u + 1) + v - 2 = B + 1 := by omega
  let qm : K := ofNatF ((u - 1) * (u - 1) + v * v) / ofNatF (B - 1)
  let q0 : K := ofNatF (u * u + v * v) / ofNatF B
  let qp : K := ofNatF ((u + 1) * (u + 1) + v * v) / ofNatF (B + 1)
  have hqm_pos : F.zero < qm := div_posF (ofNatF_pos (Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) (Nat.le_add_left _ _))) hBm1_pos
  have hq0_pos : F.zero < q0 := div_posF (ofNatF_pos (Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) (Nat.le_add_left _ _))) hB_pos
  have hqp_pos : F.zero < qp := div_posF (ofNatF_pos (Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) (Nat.le_add_left _ _))) hBp1_pos
  have hFm : (hWeight (n - (x + 1)) (n - c) : K) = F.sqrt qm := by
    rw [e_xp1, hWeight_eq hs_m, e_Bm]
  have hF0 : (hWeight (n - x) (n - c) : K) = F.sqrt q0 := by
    rw [hWeight_eq hs_0, e_B0]
  have hFp : (hWeight (n - (x - 1)) (n - c) : K) = F.sqrt qp := by
    rw [e_xm1, hWeight_eq hs_p, e_Bp]
  -- Step 1: Decompose d2g = (√qm - √qp) + x * (√qm - 2√q0 + √qp)
  have hd2_eq : (d2g n c x : K) =
      (F.sqrt qm - F.sqrt qp) + ofNatF x * (F.sqrt qm - ofNatF 2 * F.sqrt q0 + F.sqrt qp) := by
    unfold d2g gTerm
    rw [hFm, hF0, hFp]
    have hx1 : (ofNatF (x + 1) : K) = ofNatF x + F.one := ofNatF_succ x
    have hx_1 : (ofNatF (x - 1) : K) = ofNatF x - F.one := by
      rw [ofNatF_sub (by omega), ofNatF_one]
    rw [hx1, hx_1, right_distribF, sub_mulF, one_mulF, one_mulF,
        left_distribF, mul_subF, ← mul_assocF (ofNatF 2), mul_commF (ofNatF 2) (ofNatF x),
        mul_assocF (ofNatF x)]
    generalize ofNatF x * F.sqrt qm = M
    generalize ofNatF x * (ofNatF 2 * F.sqrt q0) = Z
    generalize ofNatF x * F.sqrt qp = P
    generalize F.sqrt qm = a
    generalize F.sqrt qp = b
    rw [sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF]
    calc ((M + a) + -Z) + (P + -b)
        = (a + -b) + ((M + -Z) + P) := by
            rw [add_assocF M a (-Z), add_commF a (-Z), ← add_assocF M (-Z) a,
                add_assocF (M + -Z) a (P + -b), add_commF a (P + -b),
                add_assocF P (-b) a, add_commF (-b) a,
                ← add_assocF (M + -Z) P (a + -b), add_commF ((M + -Z) + P) (a + -b)]
      _ = (a + -b) + ((M + -Z) + P) := rfl
  -- Step 2: Exact rational identity q(u') = B' - 2*(v-2) + Cv / B'
  have hq_decomp : ∀ (u' B' : Nat), 1 ≤ B' → B' = u' + v - 2 → 2 ≤ v →
      (ofNatF (u' * u' + v * v) : K) / ofNatF B' =
      ofIntF ((B' : Int) - 2 * ((v : Int) - 2)) + ofNatF Cv / ofNatF B' := by
    intro u' B' hB'p hB'eq hv2
    have hBp : F.zero < (ofNatF B' : K) := ofNatF_pos hB'p
    apply mul_right_cancelF (ne_of_gtF hBp)
    rw [div_mul_cancelF (ne_of_gtF hBp), right_distribF, div_mul_cancelF (ne_of_gtF hBp)]
    rw [← ofIntF_ofNat, ← ofIntF_ofNat, ← ofIntF_ofNat, ← ofIntF_mul, ← ofIntF_add]
    congr 1
    dsimp only [Cv]
    have hv2' : ((v - 2 : Nat) : Int) = (v : Int) - 2 := by omega
    have hB' : (B' : Int) = (u' : Int) + (v : Int) - 2 := by omega
    have e1 : ((u' * u' + v * v : Nat) : Int) = (u' : Int) * (u' : Int) + (v : Int) * (v : Int) := by grind
    have e2 : ((v * v + (v - 2) * (v - 2) : Nat) : Int) =
        (v : Int) * (v : Int) + ((v - 2 : Nat) : Int) * ((v - 2 : Nat) : Int) := by grind
    rw [e1, e2, hv2', hB']; grind
  -- Step 3: Exact qm + qp - 2*q0 = 2 * Cv / ((B^2 - 1) * B)
  have hB2m1_nat : (B - 1) * (B + 1) = B * B - 1 := by
    have h1 : (((B - 1) * (B + 1) : Nat) : Int) = ((B * B - 1 : Nat) : Int) := by
      have e1 : ((B - 1 : Nat) : Int) = (B : Int) - 1 := by omega
      have e2 : (((B - 1) * (B + 1) : Nat) : Int) = ((B - 1 : Nat) : Int) * ((B : Int) + 1) := by grind
      have e3 : ((B * B - 1 : Nat) : Int) = (B : Int) * (B : Int) - 1 := by
        have : 1 ≤ B * B := Nat.mul_pos (by omega) (by omega); omega
      rw [e2, e1, e3]; grind
    exact Int.ofNat.inj h1
  have hB2m1_eq : (ofNatF (B - 1) : K) * ofNatF (B + 1) = ofNatF (B * B - 1) := by
    rw [← ofNatF_mul, hB2m1_nat]
  have hq_d2 : qm + qp - ofNatF 2 * q0 =
      (ofNatF 2 * ofNatF Cv) / (ofNatF (B * B - 1) * ofNatF B) := by
    have hm := hq_decomp (u - 1) (B - 1) (by omega) (by omega) (by omega)
    have h0 := hq_decomp u B (by omega) rfl (by omega)
    have hp := hq_decomp (u + 1) (B + 1) (by omega) (by omega) (by omega)
    have hlin : (ofIntF (((B - 1 : Nat) : Int) - 2 * ((v : Int) - 2)) : K) +
                ofIntF (((B + 1 : Nat) : Int) - 2 * ((v : Int) - 2)) -
                ofNatF 2 * ofIntF ((B : Int) - 2 * ((v : Int) - 2)) = F.zero := by
      rw [← ofIntF_ofNat 2, ← ofIntF_mul, ← ofIntF_add, ← ofIntF_sub, ← ofIntF_zero]
      congr 1; omega
    have hfrac : (ofNatF Cv : K) / ofNatF (B - 1) + ofNatF Cv / ofNatF (B + 1) -
                 ofNatF 2 * (ofNatF Cv / ofNatF B) =
                 (ofNatF 2 * ofNatF Cv) / (ofNatF (B * B - 1) * ofNatF B) := by
      rw [div_add_divF (ne_of_gtF hBm1_pos) (ne_of_gtF hBp1_pos), hB2m1_eq,
          mul_div_assocF, div_sub_divF (ne_of_gtF hB2m1_pos) (ne_of_gtF hB_pos)]
      congr 1
      -- (Cv * (B+1) + Cv * (B-1)) * B - (2 * Cv) * (B*B - 1) = 2 * Cv
      have hnum_nat : (Cv * (B + 1) + Cv * (B - 1)) * B - 2 * Cv * (B * B - 1) = 2 * Cv := by
        have h1 : (((Cv * (B + 1) + Cv * (B - 1)) * B : Nat) : Int) -
                  ((2 * Cv * (B * B - 1) : Nat) : Int) = ((2 * Cv : Nat) : Int) := by
          have e1 : ((B - 1 : Nat) : Int) = (B : Int) - 1 := by omega
          have e2 : ((B * B - 1 : Nat) : Int) = (B : Int) * (B : Int) - 1 := by
            have : 1 ≤ B * B := Nat.mul_pos (by omega) (by omega); omega
          have e3 : (((Cv * (B + 1) + Cv * (B - 1)) * B : Nat) : Int) =
              ((Cv : Int) * ((B : Int) + 1) + (Cv : Int) * ((B - 1 : Nat) : Int)) * (B : Int) := by grind
          have e4 : ((2 * Cv * (B * B - 1) : Nat) : Int) =
              2 * (Cv : Int) * ((B * B - 1 : Nat) : Int) := by grind
          rw [e3, e4, e1, e2]; grind
        omega
      have hle_nat : 2 * Cv * (B * B - 1) ≤ (Cv * (B + 1) + Cv * (B - 1)) * B := by
        have h1 : (((Cv * (B + 1) + Cv * (B - 1)) * B : Nat) : Int) -
                  ((2 * Cv * (B * B - 1) : Nat) : Int) = ((2 * Cv : Nat) : Int) := by
          have e1 : ((B - 1 : Nat) : Int) = (B : Int) - 1 := by omega
          have e2 : ((B * B - 1 : Nat) : Int) = (B : Int) * (B : Int) - 1 := by
            have : 1 ≤ B * B := Nat.mul_pos (by omega) (by omega); omega
          have e3 : (((Cv * (B + 1) + Cv * (B - 1)) * B : Nat) : Int) =
              ((Cv : Int) * ((B : Int) + 1) + (Cv : Int) * ((B - 1 : Nat) : Int)) * (B : Int) := by grind
          have e4 : ((2 * Cv * (B * B - 1) : Nat) : Int) =
              2 * (Cv : Int) * ((B * B - 1 : Nat) : Int) := by grind
          rw [e3, e4, e1, e2]; grind
        omega
      rw [← ofNatF_mul, ← ofNatF_mul, ← ofNatF_add, ← ofNatF_mul,
          ← ofNatF_mul, ← ofNatF_mul, ← ofNatF_sub hle_nat, hnum_nat, ofNatF_mul]
    dsimp only [qm, q0, qp]
    rw [hm, h0, hp, left_distribF]
    have hrearr : ∀ L1 R1 L2 R2 L0 R0 : K,
        (L1 + R1) + (L2 + R2) - (L0 + R0) = (L1 + L2 - L0) + (R1 + R2 - R0) := by
      intro L1 R1 L2 R2 L0 R0
      rw [sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF, neg_addF]
      calc (L1 + R1) + (L2 + R2) + (-L0 + -R0)
          = ((L1 + L2) + (R1 + R2)) + (-L0 + -R0) := by
              rw [add_assocF L1 R1 (L2 + R2), ← add_assocF R1 L2 R2, add_commF R1 L2,
                  add_assocF L2 R1 R2, ← add_assocF L1 L2 (R1 + R2)]
        _ = ((L1 + L2) + -L0) + ((R1 + R2) + -R0) := by
              rw [add_assocF (L1 + L2) (R1 + R2) (-L0 + -R0),
                  ← add_assocF (R1 + R2) (-L0) (-R0), add_commF (R1 + R2) (-L0),
                  add_assocF (-L0) (R1 + R2) (-R0), ← add_assocF (L1 + L2) (-L0)]
    rw [hrearr, hlin, zero_addF, hfrac]
  -- Step 4: Bound √qm - 2√q0 + √qp ≤ Cv / ((B^2 - 1) * v * √B)
  have hCv_pos : 0 < Cv := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) (Nat.le_add_right _ _)
  have h2q0_le : ofNatF 2 * q0 ≤ qm + qp := by
    rw [← sub_nonnegF, hq_d2]
    exact div_nonnegF (mul_nonnegF (ofNatF_nonneg 2) (ofNatF_nonneg Cv)) (mul_posF hB2m1_pos hB_pos)
  have hF_d2_le : F.sqrt qm - ofNatF 2 * F.sqrt q0 + F.sqrt qp ≤
                  ofNatF Cv / (ofNatF (B * B - 1) * ofNatF v * F.sqrt (ofNatF B)) := by
    have hrearr : F.sqrt qm - ofNatF 2 * F.sqrt q0 + F.sqrt qp =
                  (F.sqrt qm + F.sqrt qp) - ofNatF 2 * F.sqrt q0 := by
      rw [sub_eq_add_negF, sub_eq_add_negF, add_assocF, add_commF (-(ofNatF 2 * F.sqrt q0)), ← add_assocF]
    rw [hrearr]
    have hconc : F.sqrt qm + F.sqrt qp ≤ F.sqrt (ofNatF 2 * (qm + qp)) :=
      sqrt_add_sqrt_leF (le_of_ltF hqm_pos) (le_of_ltF hqp_pos)
    have h2sq0 : ofNatF 2 * F.sqrt q0 = F.sqrt (ofNatF 4 * q0) := by
      apply (sqrt_uniqueF (mul_nonnegF (ofNatF_nonneg 2) (sqrt_nonnegF (le_of_ltF hq0_pos))) _).symm
      calc (ofNatF 2 * F.sqrt q0) * (ofNatF 2 * F.sqrt q0)
          = (ofNatF 2 * ofNatF 2) * (F.sqrt q0 * F.sqrt q0) := by
              rw [mul_assocF, ← mul_assocF (F.sqrt q0) (ofNatF 2), mul_commF (F.sqrt q0) (ofNatF 2),
                  mul_assocF (ofNatF 2) (F.sqrt q0), ← mul_assocF]
        _ = ofNatF 4 * q0 := by rw [← ofNatF_mul, sqrt_mul_selfF (le_of_ltF hq0_pos)]
    have hstep1 : (F.sqrt qm + F.sqrt qp) - ofNatF 2 * F.sqrt q0 ≤
                  F.sqrt (ofNatF 2 * (qm + qp)) - F.sqrt (ofNatF 4 * q0) := by
      rw [← h2sq0]; exact sub_le_subF hconc (le_reflF _)
    have h4q0_le : ofNatF 4 * q0 ≤ ofNatF 2 * (qm + qp) := by
      have h4 : (ofNatF 4 : K) * q0 = ofNatF 2 * (ofNatF 2 * q0) := by
        rw [← mul_assocF, ← ofNatF_mul]
      rw [h4]; exact mul_le_mul_of_nonneg_leftF h2q0_le (ofNatF_nonneg 2)
    have hsum_ge : ofNatF 4 * F.sqrt q0 ≤ F.sqrt (ofNatF 2 * (qm + qp)) + F.sqrt (ofNatF 4 * q0) := by
      have hle := sqrt_le_sqrtF (mul_nonnegF (ofNatF_nonneg 4) (le_of_ltF hq0_pos)) h4q0_le
      have hadd := add_le_add_rightF hle (F.sqrt (ofNatF 4 * q0))
      rw [← h2sq0] at hadd
      have h4s : ofNatF 2 * F.sqrt q0 + ofNatF 2 * F.sqrt q0 = ofNatF 4 * F.sqrt q0 := by
        rw [← right_distribF, ← ofNatF_add]
      rw [h4s] at hadd
      rwa [h2sq0] at hadd
    have h4sq0_pos : F.zero < ofNatF 4 * F.sqrt q0 := mul_posF (ofNatF_pos (by omega)) (sqrt_posF hq0_pos)
    have hnum_eq : ofNatF 2 * (qm + qp) - ofNatF 4 * q0 =
                   (ofNatF 4 * ofNatF Cv) / (ofNatF (B * B - 1) * ofNatF B) := by
      have h1 : ofNatF 2 * (qm + qp) - ofNatF 4 * q0 = ofNatF 2 * (qm + qp - ofNatF 2 * q0) := by
        rw [mul_subF, ← mul_assocF, ← ofNatF_mul]
      rw [h1, hq_d2, mul_div_assocF, ← mul_assocF, ← ofNatF_mul]
    have hstep2 : F.sqrt (ofNatF 2 * (qm + qp)) - F.sqrt (ofNatF 4 * q0) ≤
                  ((ofNatF 4 * ofNatF Cv) / (ofNatF (B * B - 1) * ofNatF B)) / (ofNatF 4 * F.sqrt q0) := by
      rw [sqrt_sub_sqrtF (mul_nonnegF (ofNatF_nonneg 2) (add_nonnegF (le_of_ltF hqm_pos) (le_of_ltF hqp_pos)))
            (mul_nonnegF (ofNatF_nonneg 4) (le_of_ltF hq0_pos)) (lt_of_lt_of_leF h4sq0_pos hsum_ge),
          hnum_eq]
      exact div_le_div_of_nonneg_leftF
        (div_nonnegF (mul_nonnegF (ofNatF_nonneg 4) (ofNatF_nonneg Cv)) (mul_posF hB2m1_pos hB_pos))
        h4sq0_pos hsum_ge
    -- Lower bound √q0 ≥ v / √B
    have hsq0_lb : ofNatF v / F.sqrt (ofNatF B) ≤ F.sqrt q0 := by
      apply le_sqrt_of_sq_leF (div_nonnegF (ofNatF_nonneg v) hsB_pos)
      rw [div_mul_divF _ _ _ _ (ne_of_gtF hsB_pos) (ne_of_gtF hsB_pos),
          sqrt_mul_selfF (le_of_ltF hB_pos)]
      apply div_le_div_of_nonneg_rightF _ hB_pos
      rw [← ofNatF_mul]; exact ofNatF_le (Nat.le_add_left _ _)
    have hstep3 : ((ofNatF 4 * ofNatF Cv) / (ofNatF (B * B - 1) * ofNatF B)) / (ofNatF 4 * F.sqrt q0) ≤
                  ofNatF Cv / (ofNatF (B * B - 1) * ofNatF v * F.sqrt (ofNatF B)) := by
      have hden_lb : ofNatF 4 * (ofNatF v / F.sqrt (ofNatF B)) ≤ ofNatF 4 * F.sqrt q0 :=
        mul_le_mul_of_nonneg_leftF hsq0_lb (ofNatF_nonneg 4)
      have hden_lb_pos : F.zero < ofNatF 4 * (ofNatF v / F.sqrt (ofNatF B)) :=
        mul_posF (ofNatF_pos (by omega)) (div_posF hv_pos hsB_pos)
      have h1 := div_le_div_of_nonneg_leftF
        (div_nonnegF (mul_nonnegF (ofNatF_nonneg 4) (ofNatF_nonneg Cv)) (mul_posF hB2m1_pos hB_pos))
        hden_lb_pos hden_lb
      have heq : ((ofNatF 4 * ofNatF Cv) / (ofNatF (B * B - 1) * ofNatF B)) /
                   (ofNatF 4 * (ofNatF v / F.sqrt (ofNatF B))) =
                 ofNatF Cv / (ofNatF (B * B - 1) * ofNatF v * F.sqrt (ofNatF B)) := by
        have h4ne : (ofNatF 4 : K) ≠ F.zero := ne_of_gtF (ofNatF_pos (by omega))
        have hbig_ne : (ofNatF (B * B - 1) : K) * ofNatF v * F.sqrt (ofNatF B) ≠ F.zero :=
          ne_of_gtF (mul_posF (mul_posF hB2m1_pos hv_pos) hsB_pos)
        apply mul_right_cancelF (ne_of_gtF hden_lb_pos)
        rw [div_mul_cancelF (ne_of_gtF hden_lb_pos)]
        apply mul_right_cancelF (ne_of_gtF (mul_posF hB2m1_pos hB_pos))
        rw [div_mul_cancelF (ne_of_gtF (mul_posF hB2m1_pos hB_pos))]
        -- Simplify RHS
        rw [mul_div_assocF (ofNatF 4), div_mul_divF _ _ _ _ hbig_ne (ne_of_gtF hsB_pos),
            mul_assocF (ofNatF (B * B - 1) * ofNatF v), sqrt_mul_selfF (le_of_ltF hB_pos),
            div_mul_eq_mul_divF]
        have hdenR_ne : (ofNatF (B * B - 1) : K) * ofNatF v * ofNatF B ≠ F.zero :=
          ne_of_gtF (mul_posF (mul_posF hB2m1_pos hv_pos) hB_pos)
        apply mul_right_cancelF hdenR_ne
        rw [div_mul_cancelF hdenR_ne]
        -- Goal: (4 * Cv) * ((B^2 - 1) * v * B) = (Cv * (4 * v)) * ((B^2 - 1) * B)
        rw [← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul,
            ← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul]
        congr 1; grind
      rwa [heq] at h1
    exact le_transF hstep1 (le_transF hstep2 hstep3)
  -- Step 5: Exact qm - qp = 2 * (Cv - (B^2 - 1)) / (B^2 - 1)
  have hq_d1 : qm - qp = ofIntF (2 * ((Cv : Int) - ((B * B - 1 : Nat) : Int))) / ofNatF (B * B - 1) := by
    have hm := hq_decomp (u - 1) (B - 1) (by omega) (by omega) (by omega)
    have hp := hq_decomp (u + 1) (B + 1) (by omega) (by omega) (by omega)
    have hlin : (ofIntF (((B - 1 : Nat) : Int) - 2 * ((v : Int) - 2)) : K) -
                ofIntF (((B + 1 : Nat) : Int) - 2 * ((v : Int) - 2)) = ofIntF (-2) := by
      rw [← ofIntF_sub]; congr 1; omega
    have hfrac : (ofNatF Cv : K) / ofNatF (B - 1) - ofNatF Cv / ofNatF (B + 1) =
                 (ofNatF 2 * ofNatF Cv) / ofNatF (B * B - 1) := by
      rw [div_sub_divF (ne_of_gtF hBm1_pos) (ne_of_gtF hBp1_pos), hB2m1_eq]
      congr 1
      have hsub_nat : Cv * (B + 1) - Cv * (B - 1) = 2 * Cv := by
        have h1 : (((Cv * (B + 1) : Nat) : Int) - ((Cv * (B - 1) : Nat) : Int)) = ((2 * Cv : Nat) : Int) := by
          have e1 : ((B - 1 : Nat) : Int) = (B : Int) - 1 := by omega
          have e2 : ((Cv * (B + 1) : Nat) : Int) = (Cv : Int) * ((B : Int) + 1) := by grind
          have e3 : ((Cv * (B - 1) : Nat) : Int) = (Cv : Int) * ((B - 1 : Nat) : Int) := by grind
          rw [e2, e3, e1]; grind
        omega
      rw [← ofNatF_mul, ← ofNatF_mul, ← ofNatF_sub (Nat.mul_le_mul_left Cv (by omega)), hsub_nat, ofNatF_mul]
    dsimp only [qm, qp]
    rw [hm, hp]
    have hrearr : ∀ L1 R1 L2 R2 : K, (L1 + R1) - (L2 + R2) = (L1 - L2) + (R1 - R2) := by
      intro L1 R1 L2 R2
      rw [sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF, neg_addF]
      calc (L1 + R1) + (-L2 + -R2)
          = L1 + (R1 + (-L2 + -R2)) := add_assocF _ _ _
        _ = L1 + ((-L2 + R1) + -R2) := by rw [← add_assocF R1 (-L2) (-R2), add_commF R1 (-L2)]
        _ = (L1 + -L2) + (R1 + -R2) := by rw [add_assocF (-L2) R1 (-R2), ← add_assocF L1 (-L2)]
    rw [hrearr, hlin, hfrac]
    apply mul_right_cancelF (ne_of_gtF hB2m1_pos)
    rw [right_distribF, div_mul_cancelF (ne_of_gtF hB2m1_pos), div_mul_cancelF (ne_of_gtF hB2m1_pos)]
    rw [← ofIntF_ofNat (B * B - 1), ← ofIntF_ofNat 2, ← ofIntF_ofNat Cv,
        ← ofIntF_mul, ← ofIntF_mul, ← ofIntF_add]
    congr 1; grind
  -- Step 6: Split on Cv ≤ B^2 - 1 vs Cv > B^2 - 1
  -- Common linear lower bound on √(2 * n * B)
  have hsqrt_lb : ofNatF (6 * n + 5 * B) / ofNatF 8 ≤ F.sqrt (ofNatF (2 * n * B)) :=
    sqrt_two_n_B_ge hn hB_ge hB_le
  have h8_pos : F.zero < (ofNatF 8 : K) := ofNatF_pos (by omega)
  have hden_rhs_pos : F.zero < ofNatF 2 * F.sqrt (ofNatF 2) := mul_posF h2_pos hs2_pos
  have hden_all_pos : F.zero < ofNatF (B * B - 1) * ofNatF v * F.sqrt (ofNatF B) :=
    mul_posF (mul_posF hB2m1_pos hv_pos) hsB_pos
  -- Common helper: if 32 * (u - 2) * M ≤ (B^2 - 1) * v * (6*n + 5*B),
  -- then (u - 2) * (M / ((B^2 - 1) * v * √B)) ≤ √n / (2 * √2).
  have hbridge : ∀ (M : Nat),
      32 * (u - 2) * M ≤ (B * B - 1) * v * (6 * n + 5 * B) →
      ofNatF (u - 2) * (ofNatF M / (ofNatF (B * B - 1) * ofNatF v * F.sqrt (ofNatF B))) ≤
      F.sqrt (ofNatF n) / (ofNatF 2 * F.sqrt (ofNatF 2)) := by
    intro M hM
    rw [mul_div_assocF, div_le_iffF hden_all_pos, div_mul_eq_mul_divF, le_div_iffF hden_rhs_pos]
    -- Need: (u-2) * M * (2 * √2) ≤ √n * ((B^2-1) * v * √B)
    -- Multiply both sides by 2 * √2: wait, simpler: multiply by √2!
    -- Even simpler: compare squares? No, use hsqrt_lb directly after multiplying by 8 * √2!
    apply le_of_mul_le_mul_rightF (c := ofNatF 8 * F.sqrt (ofNatF 2)) _
      (mul_posF h8_pos hs2_pos)
    have hL : (ofNatF (u - 2) * ofNatF M * (ofNatF 2 * F.sqrt (ofNatF 2))) * (ofNatF 8 * F.sqrt (ofNatF 2)) =
              ofNatF (32 * (u - 2) * M) := by
      have hsq2 : F.sqrt (ofNatF 2) * F.sqrt (ofNatF 2) = ofNatF 2 := sqrt_mul_selfF (ofNatF_nonneg 2)
      calc (ofNatF (u - 2) * ofNatF M * (ofNatF 2 * F.sqrt (ofNatF 2))) * (ofNatF 8 * F.sqrt (ofNatF 2))
          = (ofNatF (u - 2) * ofNatF M) * ((ofNatF 2 * ofNatF 8) * (F.sqrt (ofNatF 2) * F.sqrt (ofNatF 2))) := by
              rw [mul_assocF (ofNatF (u - 2) * ofNatF M),
                  mul_assocF (ofNatF 2) (F.sqrt (ofNatF 2)),
                  ← mul_assocF (F.sqrt (ofNatF 2)) (ofNatF 8),
                  mul_commF (F.sqrt (ofNatF 2)) (ofNatF 8),
                  mul_assocF (ofNatF 8) (F.sqrt (ofNatF 2)),
                  ← mul_assocF (ofNatF 2) (ofNatF 8)]
        _ = (ofNatF (u - 2) * ofNatF M) * ((ofNatF 2 * ofNatF 8) * ofNatF 2) := by rw [hsq2]
        _ = ofNatF (32 * (u - 2) * M) := by
              rw [← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul]; congr 1; grind
    have hR : (F.sqrt (ofNatF n) * (ofNatF (B * B - 1) * ofNatF v * F.sqrt (ofNatF B))) *
                (ofNatF 8 * F.sqrt (ofNatF 2)) =
              ofNatF ((B * B - 1) * v) * (ofNatF 8 * F.sqrt (ofNatF (2 * n * B))) := by
      have hsq_comb : F.sqrt (ofNatF n) * F.sqrt (ofNatF B) * F.sqrt (ofNatF 2) =
                      F.sqrt (ofNatF (2 * n * B)) := by
        rw [← sqrt_mulF (ofNatF_nonneg n) (ofNatF_nonneg B),
            ← sqrt_mulF (mul_nonnegF (ofNatF_nonneg n) (ofNatF_nonneg B)) (ofNatF_nonneg 2),
            ← ofNatF_mul, ← ofNatF_mul]
        congr 2; grind
      rw [← hsq_comb, ofNatF_mul]
      generalize (ofNatF (B * B - 1) * ofNatF v : K) = W
      generalize F.sqrt (ofNatF n) = sn
      generalize F.sqrt (ofNatF B) = sB
      generalize F.sqrt (ofNatF 2) = s2
      calc (sn * (W * sB)) * (ofNatF 8 * s2)
          = ((sn * sB) * W) * (ofNatF 8 * s2) := by
              rw [← mul_assocF sn W sB, mul_commF sn W, mul_assocF W sn sB, mul_commF W (sn * sB)]
        _ = W * ((sn * sB) * (ofNatF 8 * s2)) := by
              rw [mul_commF (sn * sB) W, mul_assocF W (sn * sB)]
        _ = W * (ofNatF 8 * (sn * sB * s2)) := by
              rw [← mul_assocF (sn * sB) (ofNatF 8) s2, mul_commF (sn * sB) (ofNatF 8),
                  mul_assocF (ofNatF 8) (sn * sB) s2]
    rw [hL, hR]
    have h8lb : ofNatF (6 * n + 5 * B) ≤ ofNatF 8 * F.sqrt (ofNatF (2 * n * B)) := by
      have h1 := mul_le_mul_of_nonneg_leftF hsqrt_lb (ofNatF_nonneg 8)
      rwa [mul_commF (ofNatF 8), div_mul_cancelF (ne_of_gtF h8_pos)] at h1
    have hstepA : (ofNatF (32 * (u - 2) * M) : K) ≤ ofNatF ((B * B - 1) * v) * ofNatF (6 * n + 5 * B) := by
      rw [← ofNatF_mul]; exact ofNatF_le hM
    exact le_transF hstepA (mul_le_mul_of_nonneg_leftF h8lb (ofNatF_nonneg _))
  have hu2_eq : n - x - 2 = u - 2 := rfl
  rw [hu2_eq]
  by_cases hCv : Cv ≤ B * B - 1
  · -- Case 1: Cv ≤ B^2 - 1, so √qm - √qp ≤ 0
    have hqm_le_qp : qm ≤ qp := by
      rw [← sub_nonnegF]
      have hneg : qm - qp ≤ F.zero := by
        rw [hq_d1]
        have h1 : (ofIntF (2 * ((Cv : Int) - ((B * B - 1 : Nat) : Int))) : K) ≤ F.zero := by
          rw [← ofIntF_zero]; exact ofIntF_le (by omega)
        have h2 := div_le_div_of_nonneg_rightF h1 hB2m1_pos
        rwa [zero_divF] at h2
      have h2 := add_le_add_rightF hneg qp
      rw [zero_addF, sub_add_cancelF] at h2
      exact sub_nonnegF.2 h2
    have h1_le : F.sqrt qm - F.sqrt qp ≤ F.zero := by
      have hle := sqrt_le_sqrtF (le_of_ltF hqm_pos) hqm_le_qp
      have := add_le_add_rightF hle (-F.sqrt qp)
      rwa [add_right_negF] at this
    have hd2_le : d2g n c x ≤ ofNatF (x * Cv) / (ofNatF (B * B - 1) * ofNatF v * F.sqrt (ofNatF B)) := by
      rw [hd2_eq]
      have h2 := mul_le_mul_of_nonneg_leftF hF_d2_le (ofNatF_nonneg x)
      rw [mul_div_assocF, ← ofNatF_mul] at h2
      have hadd := add_le_addF h1_le h2
      rwa [zero_addF] at hadd
    have hmul := mul_le_mul_of_nonneg_leftF hd2_le (ofNatF_nonneg (u - 2))
    refine le_transF hmul (hbridge (x * Cv) ?_)
    have hx_eq : x = n - u := by omega
    rw [hx_eq]
    exact nat_D1_le hu3 hv4 hu_le hv_le huv
  · -- Case 2: Cv > B^2 - 1, bound √qm + √qp ≥ 2 * v / √B
    have hCv_gt : B * B - 1 < Cv := by omega
    have hinv_conv : ofNatF 2 / F.sqrt (ofNatF B) ≤
                     F.one / F.sqrt (ofNatF (B - 1)) + F.one / F.sqrt (ofNatF (B + 1)) := by
      have hsBm : F.zero < F.sqrt (ofNatF (B - 1)) := sqrt_posF hBm1_pos
      have hsBp : F.zero < F.sqrt (ofNatF (B + 1)) := sqrt_posF hBp1_pos
      have hLnn : F.zero ≤ ofNatF 2 / F.sqrt (ofNatF B) := div_nonnegF (ofNatF_nonneg 2) hsB_pos
      have hRnn : F.zero ≤ F.one / F.sqrt (ofNatF (B - 1)) + F.one / F.sqrt (ofNatF (B + 1)) :=
        add_nonnegF (div_nonnegF (le_of_ltF F.zero_lt_one) hsBm) (div_nonnegF (le_of_ltF F.zero_lt_one) hsBp)
      apply le_of_sq_le_sqF hLnn hRnn
      rw [div_mul_divF _ _ _ _ (ne_of_gtF hsB_pos) (ne_of_gtF hsB_pos),
          ← ofNatF_mul, sqrt_mul_selfF (le_of_ltF hB_pos)]
      -- Expand RHS^2 = 1/(B-1) + 1/(B+1) + 2/√(B^2-1) ≥ 2*B/(B^2-1) + 2/B ≥ 4/B!
      have hRsq : (F.one / F.sqrt (ofNatF (B - 1)) + F.one / F.sqrt (ofNatF (B + 1))) *
                  (F.one / F.sqrt (ofNatF (B - 1)) + F.one / F.sqrt (ofNatF (B + 1))) =
                  (ofNatF (2 * B) / ofNatF (B * B - 1)) + (ofNatF 2 / F.sqrt (ofNatF (B * B - 1))) := by
        let a1 : K := F.one / F.sqrt (ofNatF (B - 1))
        let b1 : K := F.one / F.sqrt (ofNatF (B + 1))
        have ha1sq : a1 * a1 = F.one / ofNatF (B - 1) := by
          dsimp only [a1]; rw [div_mul_divF _ _ _ _ (ne_of_gtF hsBm) (ne_of_gtF hsBm), one_mulF, sqrt_mul_selfF (le_of_ltF hBm1_pos)]
        have hb1sq : b1 * b1 = F.one / ofNatF (B + 1) := by
          dsimp only [b1]; rw [div_mul_divF _ _ _ _ (ne_of_gtF hsBp) (ne_of_gtF hsBp), one_mulF, sqrt_mul_selfF (le_of_ltF hBp1_pos)]
        have hab1 : a1 * b1 = F.one / F.sqrt (ofNatF (B * B - 1)) := by
          dsimp only [a1, b1]; rw [div_mul_divF _ _ _ _ (ne_of_gtF hsBm) (ne_of_gtF hsBp), one_mulF,
              ← sqrt_mulF (le_of_ltF hBm1_pos) (le_of_ltF hBp1_pos), hB2m1_eq]
        have hsum1 : a1 * a1 + b1 * b1 = ofNatF (2 * B) / ofNatF (B * B - 1) := by
          rw [ha1sq, hb1sq, div_add_divF (ne_of_gtF hBm1_pos) (ne_of_gtF hBp1_pos),
              one_mulF, one_mulF, hB2m1_eq, ← ofNatF_add]
          congr 2; omega
        have h2ab : a1 * b1 + a1 * b1 = ofNatF 2 / F.sqrt (ofNatF (B * B - 1)) := by
          rw [hab1, div_add_div_sameF]
          congr 1
          change F.one + F.one = (F.zero + F.one) + F.one
          rw [zero_addF]
        calc (a1 + b1) * (a1 + b1)
            = (a1 * a1 + b1 * a1) + (a1 * b1 + b1 * b1) := by rw [left_distribF, right_distribF, right_distribF]
          _ = (a1 * a1 + b1 * b1) + (a1 * b1 + a1 * b1) := by
                rw [mul_commF b1 a1, add_assocF (a1 * a1) (a1 * b1),
                    ← add_assocF (a1 * b1) (a1 * b1) (b1 * b1),
                    add_commF (a1 * b1 + a1 * b1) (b1 * b1),
                    ← add_assocF (a1 * a1) (b1 * b1)]
          _ = _ := by rw [hsum1, h2ab]
      rw [hRsq]
      have hpart1 : (ofNatF 2 : K) / ofNatF B ≤ ofNatF (2 * B) / ofNatF (B * B - 1) := by
        rw [div_le_iffF hB_pos, div_mul_eq_mul_divF, le_div_iffF hB2m1_pos,
            ← ofNatF_mul, ← ofNatF_mul]
        apply ofNatF_le
        have : 2 * (B * B - 1) ≤ 2 * B * B := by grind
        exact this
      have hpart2 : ofNatF 2 / ofNatF B ≤ ofNatF 2 / F.sqrt (ofNatF (B * B - 1)) := by
        apply div_le_div_of_nonneg_leftF (ofNatF_nonneg 2) (sqrt_posF hB2m1_pos)
        apply sqrt_le_of_le_sqF (le_of_ltF hB2m1_pos) (ofNatF_nonneg B)
        rw [← ofNatF_mul]; exact ofNatF_le (Nat.sub_le _ _)
      have hadd := add_le_addF hpart1 hpart2
      rw [div_add_div_sameF, ← ofNatF_add] at hadd
      exact hadd
    -- Hence √qm + √qp ≥ 2 * v / √B
    have hqm_lb : ofNatF v * (F.one / F.sqrt (ofNatF (B - 1))) ≤ F.sqrt qm := by
      have hsBm := sqrt_posF hBm1_pos
      apply le_sqrt_of_sq_leF (mul_nonnegF (ofNatF_nonneg v) (div_nonnegF (le_of_ltF F.zero_lt_one) hsBm))
      rw [mul_div_assocF, mul_oneF, div_mul_divF _ _ _ _ (ne_of_gtF hsBm) (ne_of_gtF hsBm),
          sqrt_mul_selfF (le_of_ltF hBm1_pos)]
      apply div_le_div_of_nonneg_rightF _ hBm1_pos
      rw [← ofNatF_mul]; exact ofNatF_le (Nat.le_add_left _ _)
    have hqp_lb : ofNatF v * (F.one / F.sqrt (ofNatF (B + 1))) ≤ F.sqrt qp := by
      have hsBp := sqrt_posF hBp1_pos
      apply le_sqrt_of_sq_leF (mul_nonnegF (ofNatF_nonneg v) (div_nonnegF (le_of_ltF F.zero_lt_one) hsBp))
      rw [mul_div_assocF, mul_oneF, div_mul_divF _ _ _ _ (ne_of_gtF hsBp) (ne_of_gtF hsBp),
          sqrt_mul_selfF (le_of_ltF hBp1_pos)]
      apply div_le_div_of_nonneg_rightF _ hBp1_pos
      rw [← ofNatF_mul]; exact ofNatF_le (Nat.le_add_left _ _)
    have hsum_lb : (ofNatF 2 * ofNatF v) / F.sqrt (ofNatF B) ≤ F.sqrt qm + F.sqrt qp := by
      have h1 := add_le_addF hqm_lb hqp_lb
      rw [← left_distribF] at h1
      have h2 := mul_le_mul_of_nonneg_leftF hinv_conv (ofNatF_nonneg v)
      rw [mul_div_assocF, mul_commF (ofNatF v) (ofNatF 2)] at h2
      exact le_transF h2 h1
    have hsum_lb_pos : F.zero < (ofNatF 2 * ofNatF v) / F.sqrt (ofNatF B) :=
      div_posF (mul_posF h2_pos hv_pos) hsB_pos
    have hF_d1_le : F.sqrt qm - F.sqrt qp ≤
                    ofNatF (B * (Cv - (B * B - 1))) / (ofNatF (B * B - 1) * ofNatF v * F.sqrt (ofNatF B)) := by
      rw [sqrt_sub_sqrtF (le_of_ltF hqm_pos) (le_of_ltF hqp_pos) (add_posF (sqrt_posF hqm_pos) (sqrt_posF hqp_pos)),
          hq_d1]
      have hnum_eq : (ofIntF (2 * ((Cv : Int) - ((B * B - 1 : Nat) : Int))) : K) =
                     ofNatF 2 * ofNatF (Cv - (B * B - 1)) := by
        have : 2 * ((Cv : Int) - ((B * B - 1 : Nat) : Int)) = ((2 * (Cv - (B * B - 1)) : Nat) : Int) := by
          have : ((Cv - (B * B - 1) : Nat) : Int) = (Cv : Int) - ((B * B - 1 : Nat) : Int) := by omega
          grind
        rw [this, ofIntF_ofNat, ofNatF_mul]
      rw [hnum_eq]
      have h1 := div_le_div_of_nonneg_leftF
        (div_nonnegF (mul_nonnegF (ofNatF_nonneg 2) (ofNatF_nonneg (Cv - (B * B - 1)))) hB2m1_pos)
        hsum_lb_pos hsum_lb
      have heq : ((ofNatF 2 * ofNatF (Cv - (B * B - 1))) / ofNatF (B * B - 1)) /
                   ((ofNatF 2 * ofNatF v) / F.sqrt (ofNatF B)) =
                 ofNatF (B * (Cv - (B * B - 1))) / (ofNatF (B * B - 1) * ofNatF v * F.sqrt (ofNatF B)) := by
        apply mul_right_cancelF (ne_of_gtF hsum_lb_pos)
        rw [div_mul_cancelF (ne_of_gtF hsum_lb_pos)]
        apply mul_right_cancelF (ne_of_gtF hB2m1_pos)
        rw [div_mul_cancelF (ne_of_gtF hB2m1_pos)]
        rw [div_mul_divF _ _ _ _ (ne_of_gtF hden_all_pos) (ne_of_gtF hsB_pos),
            mul_assocF (ofNatF (B * B - 1) * ofNatF v), sqrt_mul_selfF (le_of_ltF hB_pos),
            div_mul_eq_mul_divF]
        have hdenR_ne : (ofNatF (B * B - 1) : K) * ofNatF v * ofNatF B ≠ F.zero :=
          ne_of_gtF (mul_posF (mul_posF hB2m1_pos hv_pos) hB_pos)
        apply mul_right_cancelF hdenR_ne
        rw [div_mul_cancelF hdenR_ne]
        rw [← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul,
            ← ofNatF_mul, ← ofNatF_mul, ← ofNatF_mul]
        congr 1; grind
      rwa [heq] at h1
    have hd2_le : d2g n c x ≤
        ofNatF (B * (Cv - (B * B - 1)) + x * Cv) / (ofNatF (B * B - 1) * ofNatF v * F.sqrt (ofNatF B)) := by
      rw [hd2_eq]
      have h2 := mul_le_mul_of_nonneg_leftF hF_d2_le (ofNatF_nonneg x)
      rw [mul_div_assocF, ← ofNatF_mul] at h2
      have hadd := add_le_addF hF_d1_le h2
      rwa [div_add_div_sameF, ← ofNatF_add] at hadd
    have hmul := mul_le_mul_of_nonneg_leftF hd2_le (ofNatF_nonneg (u - 2))
    refine le_transF hmul (hbridge (B * (Cv - (B * B - 1)) + x * Cv) ?_)
    have hx_eq : x = n - u := by omega
    rw [hx_eq]
    exact nat_D2_le hu3 hv4 hu_le hv_le huv hCv_gt

/-- Telescoping bound on a single external part `c` in a balancing step `(a, b) → (a-1, b+1)`:
    `R * ((g(a) - g(a-1)) - (g(b+1) - g(b))) ≤ (a - b - 1) * √n / (2 * √2)`
    where `R = n - a - b ≥ 1` and `1 ≤ c ≤ R`. -/
theorem deltaB_single_le {n a b c : Nat} (hb : 1 ≤ b) (hab : b + 2 ≤ a)
    (hc : 1 ≤ c) (hR : c ≤ n - a - b) (hsum : a + b + 1 ≤ n) :
    ofNatF (n - a - b) *
      ((gTerm n c a - gTerm n c (a - 1)) - (gTerm n c (b + 1) - gTerm n c b)) ≤
    ofNatF (a - b - 1) * F.sqrt (ofNatF n) / (ofNatF 2 * F.sqrt (ofNatF 2)) := by
  let R : Nat := n - a - b
  let t : Nat := a - b - 1
  let bound : K := F.sqrt (ofNatF n) / (ofNatF 2 * F.sqrt (ofNatF 2))
  have hbound_nn : F.zero ≤ bound :=
    div_nonnegF (sqrt_nonnegF (ofNatF_nonneg n))
      (mul_posF (ofNatF_pos (by omega)) (sqrt_posF (ofNatF_pos (by omega))))
  -- Prove by induction on m ≤ t: R * ((g(b+1+m) - g(b+m)) - (g(b+1) - g(b))) ≤ m * bound
  have hind : ∀ m : Nat, m ≤ t →
      ofNatF R * ((gTerm n c (b + 1 + m) - gTerm n c (b + m)) - (gTerm n c (b + 1) - gTerm n c b)) ≤
      ofNatF m * bound := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.add_zero]
      rw [sub_selfF, mul_zeroF, ofNatF_zero, zero_mulF (K := K)]
      exact le_reflF _
    | succ k ih =>
      have hk : k ≤ t := by omega
      have hprev := ih hk
      let x : Nat := b + 1 + k
      have hstep_eq :
          ((gTerm n c (b + 1 + (k + 1)) : K) - gTerm n c (b + (k + 1))) - (gTerm n c (b + 1) - gTerm n c b) =
          ((gTerm n c (b + 1 + k) - gTerm n c (b + k)) - (gTerm n c (b + 1) - gTerm n c b)) +
          d2g n c x := by
        have e1 : b + 1 + (k + 1) = x + 1 := by omega
        have e2 : b + (k + 1) = x := by omega
        have e3 : b + 1 + k = x := rfl
        have e4 : b + k = x - 1 := by omega
        rw [e1, e2, e3, e4]
        unfold d2g
        have h2d : (ofNatF 2 : K) * gTerm n c x = gTerm n c x + gTerm n c x := by
          have h2 : (ofNatF 2 : K) = F.one + F.one := by
            change (F.zero + F.one) + F.one = F.one + F.one; rw [zero_addF]
          rw [h2, right_distribF, one_mulF]
        rw [h2d]
        generalize (gTerm n c (x + 1) : K) = Gp
        generalize (gTerm n c x : K) = G0
        generalize (gTerm n c (x - 1) : K) = Gm
        generalize ((gTerm n c (b + 1) : K) - gTerm n c b) = S
        rw [sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF,
            sub_eq_add_negF, neg_addF]
        symm
        -- ((G0 + -Gm) + -S) + ((Gp + (-G0 + -G0)) + Gm) = (Gp + -G0) + -S
        have hstep1 : (G0 + -Gm) + ((Gp + (-G0 + -G0)) + Gm) = Gp + -G0 := by
          calc (G0 + -Gm) + ((Gp + (-G0 + -G0)) + Gm)
              = (G0 + -Gm) + (Gm + (Gp + (-G0 + -G0))) := by rw [add_commF (Gp + (-G0 + -G0)) Gm]
            _ = (G0 + (-Gm + Gm)) + (Gp + (-G0 + -G0)) := by
                  rw [← add_assocF (G0 + -Gm) Gm, add_assocF G0 (-Gm) Gm]
            _ = G0 + (Gp + (-G0 + -G0)) := by rw [add_left_negF, add_zeroF]
            _ = Gp + (G0 + (-G0 + -G0)) := by
                  rw [← add_assocF G0 Gp, add_commF G0 Gp, add_assocF Gp G0]
            _ = Gp + -G0 := by rw [← add_assocF G0 (-G0) (-G0), add_right_negF, zero_addF]
        calc ((G0 + -Gm) + -S) + ((Gp + (-G0 + -G0)) + Gm)
            = ((G0 + -Gm) + ((Gp + (-G0 + -G0)) + Gm)) + -S := by
                rw [add_assocF (G0 + -Gm) (-S), add_commF (-S), ← add_assocF (G0 + -Gm)]
          _ = (Gp + -G0) + -S := by rw [hstep1]
      rw [hstep_eq, left_distribF, ofNatF_succ, right_distribF, one_mulF]
      apply add_le_addF hprev
      -- Bound R * d2g n c x ≤ bound
      have hR_le : R ≤ n - x - 2 := by omega
      have hd2 := d2g_bound (K := K) (n := n) (c := c) (x := x)
        (by omega) hc (by omega) (by omega) (by omega)
      cases F.le_total F.zero (d2g n c x) with
      | inl hpos =>
        exact le_transF (mul_le_mul_of_nonneg_rightF (ofNatF_le hR_le) hpos) hd2
      | inr hneg =>
        have hle0 : ofNatF R * d2g n c x ≤ F.zero := by
          have := mul_le_mul_of_nonneg_leftF hneg (ofNatF_nonneg R)
          rwa [mul_zeroF] at this
        exact le_transF hle0 hbound_nn
  have hfinal := hind t (Nat.le_refl t)
  have e1 : b + 1 + t = a := by omega
  have e2 : b + t = a - 1 := by omega
  rw [e1, e2] at hfinal
  rw [← mul_div_assocF]
  exact hfinal

/-! ## Section 4: Simple Graphs, the Augmented Sombor Index, and Edge-Addition Monotonicity -/

/-- Additional finite counting helpers over `Fin n`. -/
theorem countFinAux_congr {m : Nat} (p q : ∀ i, i < m → Bool) (h : ∀ i hi, p i hi = q i hi) :
    countFinAux m p = countFinAux m q := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [countFinAux]
    rw [ih _ _ (fun i hi => h i _), h k _]

theorem countFin_congr {n : Nat} (p q : Fin n → Bool) (h : ∀ i, p i = q i) :
    countFin p = countFin q :=
  countFinAux_congr _ _ (fun i hi => h ⟨i, hi⟩)

theorem countFinAux_false (m : Nat) : countFinAux m (fun _ _ => false) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [countFinAux, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]

theorem countFin_false {n : Nat} : countFin (fun _ : Fin n => false) = 0 :=
  countFinAux_false n

theorem countFinAux_le {m : Nat} (p q : ∀ i, i < m → Bool)
    (h : ∀ i hi, p i hi = true → q i hi = true) :
    countFinAux m p ≤ countFinAux m q := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [countFinAux]
    have h1 := ih (fun i hi => p i (Nat.lt_succ_of_lt hi)) (fun i hi => q i (Nat.lt_succ_of_lt hi))
      (fun i hi => h i (Nat.lt_succ_of_lt hi))
    cases hp : p k (Nat.lt_succ_self k)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.le_trans h1 (Nat.le_add_right _ _)
    · have hq := h k (Nat.lt_succ_self k) hp
      simp only [hq, ↓reduceIte]
      exact Nat.add_le_add_right h1 1

theorem countFin_le {n : Nat} (p q : Fin n → Bool) (h : ∀ i, p i = true → q i = true) :
    countFin p ≤ countFin q :=
  countFinAux_le _ _ (fun i hi => h ⟨i, hi⟩)

theorem countFinAux_eq_zero_iff {m : Nat} (p : ∀ i, i < m → Bool) :
    countFinAux m p = 0 ↔ ∀ i hi, p i hi = false := by
  induction m with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  | succ k ih =>
    simp only [countFinAux]
    constructor
    · intro h i hi
      have h1 : countFinAux k (fun j hj => p j (Nat.lt_succ_of_lt hj)) = 0 := by
        cases p k (Nat.lt_succ_self k) <;> simp_all
      have h2 : p k (Nat.lt_succ_self k) = false := by
        cases hp : p k (Nat.lt_succ_self k)
        · rfl
        · simp [hp] at h
      by_cases hik : i = k
      · subst hik; exact h2
      · exact (ih _).1 h1 i (by omega)
    · intro h
      have h1 := (ih _).2 (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have h2 := h k (Nat.lt_succ_self k)
      simp [h1, h2]

theorem countFin_eq_zero_iff {n : Nat} (p : Fin n → Bool) :
    countFin p = 0 ↔ ∀ i : Fin n, p i = false := by
  unfold countFin
  rw [countFinAux_eq_zero_iff]
  constructor
  · intro h i; exact h i.val i.isLt
  · intro h i hi; exact h ⟨i, hi⟩

theorem countFin_pos_iff {n : Nat} (p : Fin n → Bool) :
    0 < countFin p ↔ ∃ i : Fin n, p i = true := by
  constructor
  · intro h
    by_cases hex : ∃ i : Fin n, p i = true
    · exact hex
    · exfalso
      have hall : ∀ i : Fin n, p i = false := by
        intro i
        cases hp : p i
        · rfl
        · exact absurd ⟨i, hp⟩ hex
      have hz := (countFin_eq_zero_iff p).2 hall
      omega
  · rintro ⟨i, hi⟩
    by_cases hz : countFin p = 0
    · have := (countFin_eq_zero_iff p).1 hz i
      rw [hi] at this; cases this
    · omega

theorem countFinAux_update_true {m : Nat} (p : ∀ i, i < m → Bool) (idx : Nat) (hidx : idx < m)
    (hfalse : p idx hidx = false) :
    countFinAux m (fun i hi => if i = idx then true else p i hi) = countFinAux m p + 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    simp only [countFinAux]
    by_cases heq : k = idx
    · subst heq
      have hpre : countFinAux k (fun i hi => if i = k then true else p i (Nat.lt_succ_of_lt hi)) =
                  countFinAux k (fun i hi => p i (Nat.lt_succ_of_lt hi)) :=
        countFinAux_congr _ _ (fun i hi => by simp [Nat.ne_of_lt hi])
      rw [hpre]
      simp [hfalse]
    · have hlt : idx < k := by omega
      rw [ih (fun i hi => p i (Nat.lt_succ_of_lt hi)) hlt hfalse]
      simp only [heq, ↓reduceIte]
      omega

theorem countFin_update_true {n : Nat} (p : Fin n → Bool) (j : Fin n) (hfalse : p j = false) :
    countFin (fun i => if i = j then true else p i) = countFin p + 1 := by
  unfold countFin
  have hcongr : countFinAux n (fun i hi => if (⟨i, hi⟩ : Fin n) = j then true else p ⟨i, hi⟩) =
                countFinAux n (fun i hi => if i = j.val then true else p ⟨i, hi⟩) := by
    apply countFinAux_congr
    intro i hi
    split
    · next h2 =>
      have h1 : i = j.val := congrArg Fin.val h2
      simp [h1]
    · next h2 =>
      have h1 : i ≠ j.val := fun heq => h2 (Fin.ext heq)
      simp [h1]
  rw [hcongr]
  exact countFinAux_update_true (fun i hi => p ⟨i, hi⟩) j.val j.isLt hfalse

theorem countFin_update_false {n : Nat} (p : Fin n → Bool) (j : Fin n) (htrue : p j = true) :
    countFin (fun i => if i = j then false else p i) + 1 = countFin p := by
  let q : Fin n → Bool := fun i => if i = j then false else p i
  have hq : q j = false := by simp [q]
  have hup := countFin_update_true q j hq
  have hpeq : countFin (fun i => if i = j then true else q i) = countFin p := by
    apply countFin_congr
    intro i
    by_cases h : i = j
    · subst h; simp [htrue]
    · simp [q, h]
  rw [hpeq] at hup
  exact hup.symm

theorem countFinAux_add_compl {m : Nat} (p : ∀ i, i < m → Bool) :
    countFinAux m p + countFinAux m (fun i hi => !p i hi) = m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [countFinAux]
    have h1 := ih (fun i hi => p i (Nat.lt_succ_of_lt hi))
    by_cases hp : p k (Nat.lt_succ_self k) = true
    · simp [hp]; omega
    · have hpf : p k (Nat.lt_succ_self k) = false := by cases h : p k (Nat.lt_succ_self k) <;> simp_all
      simp [hpf]; omega

theorem countFin_add_compl {n : Nat} (p : Fin n → Bool) :
    countFin p + countFin (fun i => !p i) = n :=
  countFinAux_add_compl _

theorem countFinAux_or_disjoint {m : Nat} (p q : ∀ i, i < m → Bool)
    (hdisj : ∀ i hi, p i hi = true → q i hi = false) :
    countFinAux m (fun i hi => p i hi || q i hi) = countFinAux m p + countFinAux m q := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [countFinAux]
    have h1 := ih (fun i hi => p i (Nat.lt_succ_of_lt hi)) (fun i hi => q i (Nat.lt_succ_of_lt hi))
      (fun i hi => hdisj i (Nat.lt_succ_of_lt hi))
    by_cases hp : p k (Nat.lt_succ_self k) = true
    · have hq := hdisj k (Nat.lt_succ_self k) hp
      simp [hp, hq]; omega
    · have hpf : p k (Nat.lt_succ_self k) = false := by cases h : p k (Nat.lt_succ_self k) <;> simp_all
      by_cases hq : q k (Nat.lt_succ_self k) = true
      · simp [hpf, hq]; omega
      · have hqf : q k (Nat.lt_succ_self k) = false := by cases h : q k (Nat.lt_succ_self k) <;> simp_all
        simp [hpf, hqf]; omega

theorem countFin_or_disjoint {n : Nat} (p q : Fin n → Bool)
    (hdisj : ∀ i, p i = true → q i = false) :
    countFin (fun i => p i || q i) = countFin p + countFin q :=
  countFinAux_or_disjoint _ _ (fun i hi => hdisj ⟨i, hi⟩)

/-- A finite simple graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ u : Fin n, adj u u = false

namespace SimpleGraph

theorem ext {n : Nat} {G₁ G₂ : SimpleGraph n} (h : ∀ u v, G₁.adj u v = G₂.adj u v) : G₁ = G₂ := by
  cases G₁; cases G₂
  simp only [SimpleGraph.mk.injEq]
  funext u v
  exact h u v

/-- Degree of vertex `u` in `G`. -/
def deg {n : Nat} (G : SimpleGraph n) (u : Fin n) : Nat :=
  countFin (fun v => G.adj u v)

/-- `G` has no isolated edge (no `P_2` component): every edge `uv` satisfies `d(u) + d(v) ≥ 3`. -/
def NoIsolatedEdge {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, G.adj u v = true → 3 ≤ G.deg u + G.deg v

/-- `G` has at least one edge. -/
def HasEdge {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ u v : Fin n, G.adj u v = true

/-- Adding the edge `{u, v}` to `G` (for `u ≠ v`). -/
def addEdge {n : Nat} (G : SimpleGraph n) (u v : Fin n) (huv : u ≠ v) : SimpleGraph n where
  adj x y := G.adj x y || (decide (x = u) && decide (y = v)) || (decide (x = v) && decide (y = u))
  symm x y := by
    rw [G.symm x y]
    by_cases hxu : x = u <;> by_cases hyv : y = v <;> by_cases hxv : x = v <;> by_cases hyu : y = u <;>
      simp [hxu, hyv, hxv, hyu]
  loopless x := by
    rw [G.loopless x]
    by_cases hxu : x = u <;> by_cases hxv : x = v
    · subst hxu; exact absurd hxv huv
    · simp [hxv]
    · simp [hxu]
    · simp [hxu, hxv]

theorem addEdge_adj_eq {n : Nat} (G : SimpleGraph n) (u v : Fin n) (huv : u ≠ v) (x y : Fin n) :
    (G.addEdge u v huv).adj x y =
    (G.adj x y || (decide (x = u) && decide (y = v)) || (decide (x = v) && decide (y = u))) := rfl

theorem deg_addEdge_left {n : Nat} (G : SimpleGraph n) (u v : Fin n) (huv : u ≠ v)
    (hno : G.adj u v = false) :
    (G.addEdge u v huv).deg u = G.deg u + 1 := by
  unfold deg
  have hcongr : countFin (fun y => (G.addEdge u v huv).adj u y) =
                countFin (fun y => if y = v then true else G.adj u y) := by
    apply countFin_congr
    intro y
    rw [addEdge_adj_eq]
    by_cases hyv : y = v
    · subst hyv; simp
    · simp [hyv, huv]
  rw [hcongr]
  exact countFin_update_true (fun y => G.adj u y) v hno

theorem deg_addEdge_right {n : Nat} (G : SimpleGraph n) (u v : Fin n) (huv : u ≠ v)
    (hno : G.adj u v = false) :
    (G.addEdge u v huv).deg v = G.deg v + 1 := by
  unfold deg
  have hno' : G.adj v u = false := by rw [G.symm]; exact hno
  have hcongr : countFin (fun y => (G.addEdge u v huv).adj v y) =
                countFin (fun y => if y = u then true else G.adj v y) := by
    apply countFin_congr
    intro y
    rw [addEdge_adj_eq]
    by_cases hyu : y = u
    · subst hyu; simp
    · simp [hyu, huv.symm]
  rw [hcongr]
  exact countFin_update_true (fun y => G.adj v y) u hno'

theorem deg_addEdge_other {n : Nat} (G : SimpleGraph n) (u v : Fin n) (huv : u ≠ v)
    {w : Fin n} (hwu : w ≠ u) (hwv : w ≠ v) :
    (G.addEdge u v huv).deg w = G.deg w := by
  unfold deg
  apply countFin_congr
  intro y
  rw [addEdge_adj_eq]
  simp [hwu, hwv]

theorem noIsolatedEdge_addEdge {n : Nat} (G : SimpleGraph n) (hG : G.NoIsolatedEdge)
    (u v : Fin n) (huv : u ≠ v) (hno : G.adj u v = false) (hdeg : 1 ≤ G.deg u + G.deg v) :
    (G.addEdge u v huv).NoIsolatedEdge := by
  intro x y hxy
  have hle : ∀ z, G.deg z ≤ (G.addEdge u v huv).deg z := by
    intro z
    by_cases hzu : z = u
    · subst hzu; rw [deg_addEdge_left G z v huv hno]; omega
    · by_cases hzv : z = v
      · subst hzv; rw [deg_addEdge_right G u z huv hno]; omega
      · rw [deg_addEdge_other G u v huv hzu hzv]; exact Nat.le_refl _
  rw [addEdge_adj_eq] at hxy
  by_cases hold : G.adj x y = true
  · have h3 := hG x y hold
    have hx := hle x
    have hy := hle y
    omega
  · have holdf : G.adj x y = false := by cases h : G.adj x y <;> simp_all
    rw [holdf] at hxy
    by_cases h1 : x = u ∧ y = v
    · rcases h1 with ⟨rfl, rfl⟩
      rw [deg_addEdge_left G x y huv hno, deg_addEdge_right G x y huv hno]
      omega
    · by_cases h2 : x = v ∧ y = u
      · rcases h2 with ⟨rfl, rfl⟩
        rw [deg_addEdge_right G y x huv hno, deg_addEdge_left G y x huv hno]
        omega
      · exfalso
        by_cases hxu : x = u <;> by_cases hyv : y = v <;> by_cases hxv : x = v <;> by_cases hyu : y = u <;>
          simp_all

end SimpleGraph

/-- Twice the Augmented Sombor index: sum of `h(d(x), d(y))` over all ordered adjacent pairs `(x, y)`. -/
def twoASO {n : Nat} (G : SimpleGraph n) : K :=
  sumFin (fun x : Fin n => sumFin (fun y : Fin n =>
    if G.adj x y then hWeight (G.deg x) (G.deg y) else F.zero))

/-- The Augmented Sombor index `ASO(G) = ∑_{xy ∈ E(G)} √((d(x)² + d(y)²) / (d(x) + d(y) - 2))`. -/
def ASO {n : Nat} (G : SimpleGraph n) : K :=
  twoASO G / ofNatF 2

/-- Confirm `ASO(G)` equals the direct sum over unordered edges `{x < y}`. -/
theorem ASO_eq_sum_lt {n : Nat} (G : SimpleGraph n) :
    (ASO G : K) = sumFin (fun x : Fin n => sumFin (fun y : Fin n =>
      if x.val < y.val ∧ G.adj x y = true then hWeight (G.deg x) (G.deg y) else F.zero)) := by
  let S : K := sumFin (fun x : Fin n => sumFin (fun y : Fin n =>
      if x.val < y.val ∧ G.adj x y = true then hWeight (G.deg x) (G.deg y) else F.zero))
  have h2pos : F.zero < (ofNatF 2 : K) := ofNatF_pos (by omega)
  unfold ASO
  apply mul_right_cancelF (ne_of_gtF h2pos)
  rw [div_mul_cancelF (ne_of_gtF h2pos)]
  have h2S : S * ofNatF 2 = S + S := by
    have h2 : (ofNatF 2 : K) = F.one + F.one := by
      change (F.zero + F.one) + F.one = F.one + F.one; rw [zero_addF]
    rw [h2, left_distribF, mul_oneF]
  rw [h2S]
  -- S (with y < x) = S (with x < y) by swapping x and y
  have hS_gt : S = sumFin (fun x : Fin n => sumFin (fun y : Fin n =>
      if y.val < x.val ∧ G.adj x y = true then hWeight (G.deg x) (G.deg y) else F.zero)) := by
    dsimp only [S]
    rw [sumFin_swap]
    apply sumFin_congr; intro x
    apply sumFin_congr; intro y
    rw [G.symm y x, hWeight_comm]
  conv => rhs; arg 2; rw [hS_gt]
  dsimp only [S, twoASO]
  rw [← sumFin_add]
  apply sumFin_congr; intro x
  rw [← sumFin_add]
  apply sumFin_congr; intro y
  by_cases hadj : G.adj x y = true
  · have hne : x.val ≠ y.val := by
      intro heq
      have : x = y := Fin.ext heq
      subst this; rw [G.loopless] at hadj; cases hadj
    by_cases hlt : x.val < y.val
    · have hgt : ¬ (y.val < x.val) := by omega
      simp [hadj, hlt, hgt, add_zeroF]
    · have hgt : y.val < x.val := by omega
      simp [hadj, hlt, hgt, zero_addF]
  · have hadjf : G.adj x y = false := by cases h : G.adj x y <;> simp_all
    simp [hadjf, add_zeroF]

/-- Theorem 1 (Edge-Addition Monotonicity, Lemma 2.4 of Xu–Das–Bera):
    Adding any edge `uv` to a graph `G` with no isolated edge (such that `G + uv`
    also has no isolated edge, i.e. `d_G(u) + d_G(v) ≥ 1`) strictly increases `ASO`. -/
theorem aso_add_edge_strict {n : Nat} (G : SimpleGraph n) (hG : G.NoIsolatedEdge)
    (u v : Fin n) (huv : u ≠ v) (hno : G.adj u v = false) (hdeg : 1 ≤ G.deg u + G.deg v) :
    (ASO G : K) < ASO (G.addEdge u v huv) := by
  let G' := G.addEdge u v huv
  have hdu : G'.deg u = G.deg u + 1 := G.deg_addEdge_left u v huv hno
  have hdv : G'.deg v = G.deg v + 1 := G.deg_addEdge_right u v huv hno
  have hdw : ∀ w : Fin n, w ≠ u → w ≠ v → G'.deg w = G.deg w :=
    fun w h1 h2 => G.deg_addEdge_other u v huv h1 h2
  have h2pos : F.zero < (ofNatF 2 : K) := ofNatF_pos (by omega)
  unfold ASO
  apply div_lt_div_of_pos_rightF _ h2pos
  -- Compute exact difference twoASO G' - twoASO G
  rw [← sub_posF]
  let lossU : K := sumFin (fun w : Fin n =>
    if G.adj u w then hWeight (G.deg u) (G.deg w) - hWeight (G.deg u + 1) (G.deg w) else F.zero)
  let lossV : K := sumFin (fun z : Fin n =>
    if G.adj v z then hWeight (G.deg v) (G.deg z) - hWeight (G.deg v + 1) (G.deg z) else F.zero)
  have hdiff : twoASO G' - twoASO G =
      ofNatF 2 * (hWeight (G.deg u + 1) (G.deg v + 1) - lossU - lossV) := by
    unfold twoASO
    rw [← sumFin_sub]
    -- Split each (x, y) term into: (x=u,y=v), (x=v,y=u), (x=u,G.adj u y), (y=u,G.adj u x),
    --                              (x=v,G.adj v y), (y=v,G.adj v x), else 0
    have hcell : ∀ x y : Fin n,
        (if G'.adj x y then hWeight (G'.deg x) (G'.deg y) else F.zero) -
        (if G.adj x y then hWeight (G.deg x) (G.deg y) else F.zero) =
        (if x = u ∧ y = v then hWeight (G.deg u + 1) (G.deg v + 1) else F.zero) +
        (if x = v ∧ y = u then hWeight (G.deg u + 1) (G.deg v + 1) else F.zero) -
        (if x = u ∧ G.adj u y = true then hWeight (G.deg u) (G.deg y) - hWeight (G.deg u + 1) (G.deg y) else F.zero) -
        (if y = u ∧ G.adj u x = true then hWeight (G.deg u) (G.deg x) - hWeight (G.deg u + 1) (G.deg x) else F.zero) -
        (if x = v ∧ G.adj v y = true then hWeight (G.deg v) (G.deg y) - hWeight (G.deg v + 1) (G.deg y) else F.zero) -
        (if y = v ∧ G.adj v x = true then hWeight (G.deg v) (G.deg x) - hWeight (G.deg v + 1) (G.deg x) else F.zero) := by
      intro x y
      by_cases hxu : x = u
      · subst hxu
        by_cases hyv : y = v
        · subst hyv
          have hG'uv : G'.adj x y = true := by simp [G', SimpleGraph.addEdge_adj_eq]
          have hno' : G.adj y x = false := by rw [G.symm]; exact hno
          simp only [hG'uv, hno, hno', hdu, hdv, huv, huv.symm, G.loopless, Bool.false_eq_true,
                     and_self, and_false, ↓reduceIte, add_zeroF, sub_zeroF]
        · by_cases hyu : y = x
          · subst hyu
            simp [G'.loopless, G.loopless, huv, add_zeroF, sub_zeroF]
          · have hG'xy : G'.adj x y = G.adj x y := by simp [G', SimpleGraph.addEdge_adj_eq, hyv, huv]
            have hwy := hdw y hyu hyv
            rw [hG'xy, hdu, hwy]
            by_cases hadj : G.adj x y = true
            · simp only [hadj, hyv, hyu, huv, G.loopless, Bool.false_eq_true,
                         and_false, false_and, and_true, ↓reduceIte, add_zeroF, zero_subF, neg_subF, sub_zeroF]
            · have hadjf : G.adj x y = false := by cases h : G.adj x y <;> simp_all
              simp [hadjf, hyv, hyu, huv, add_zeroF, sub_zeroF]
      · by_cases hxv : x = v
        · subst hxv
          by_cases hyu : y = u
          · subst hyu
            have hG'vu : G'.adj x y = true := by simp [G', SimpleGraph.addEdge_adj_eq]
            have hno' : G.adj x y = false := by rw [G.symm]; exact hno
            simp only [hG'vu, hno, hno', hdu, hdv, huv, huv.symm, G.loopless, Bool.false_eq_true,
                       and_self, and_false, ↓reduceIte, zero_addF, sub_zeroF, hWeight_comm]
          · by_cases hyv : y = x
            · subst hyv
              simp [G'.loopless, G.loopless, huv.symm, add_zeroF, sub_zeroF]
            · have hG'xy : G'.adj x y = G.adj x y := by simp [G', SimpleGraph.addEdge_adj_eq, hyu, huv.symm]
              have hwy := hdw y hyu hyv
              rw [hG'xy, hdv, hwy]
              by_cases hadj : G.adj x y = true
              · simp only [hadj, hyu, hyv, huv.symm, G.loopless, Bool.false_eq_true,
                           and_false, false_and, and_true, ↓reduceIte, add_zeroF, sub_zeroF, zero_subF, neg_subF]
              · have hadjf : G.adj x y = false := by cases h : G.adj x y <;> simp_all
                simp [hadjf, hyu, hyv, huv.symm, add_zeroF, sub_zeroF]
        · -- x ≠ u and x ≠ v
          have hwx := hdw x hxu hxv
          have hG'xy : G'.adj x y = G.adj x y := by simp [G', SimpleGraph.addEdge_adj_eq, hxu, hxv]
          rw [hG'xy, hwx]
          by_cases hyu : y = u
          · subst hyu
            rw [hdu]
            have hsym : G.adj x y = G.adj y x := G.symm x y
            rw [hsym]
            by_cases hadj : G.adj y x = true
            · simp only [hadj, hxu, hxv, huv, and_false, false_and, and_true, ↓reduceIte,
                         add_zeroF, sub_zeroF, zero_subF, neg_subF]
              rw [hWeight_comm (G.deg x) (G.deg y + 1), hWeight_comm (G.deg x) (G.deg y)]
            · have hadjf : G.adj y x = false := by cases h : G.adj y x <;> simp_all
              simp [hadjf, hxu, hxv, huv, add_zeroF, sub_zeroF]
          · by_cases hyv : y = v
            · subst hyv
              rw [hdv]
              have hsym : G.adj x y = G.adj y x := G.symm x y
              rw [hsym]
              by_cases hadj : G.adj y x = true
              · simp only [hadj, hxu, hxv, huv.symm, and_false, false_and, and_true, ↓reduceIte,
                           add_zeroF, sub_zeroF, zero_subF, neg_subF]
                rw [hWeight_comm (G.deg x) (G.deg y + 1), hWeight_comm (G.deg x) (G.deg y)]
              · have hadjf : G.adj y x = false := by cases h : G.adj y x <;> simp_all
                simp [hadjf, hxu, hxv, huv.symm, add_zeroF, sub_zeroF]
            · have hwy := hdw y hyu hyv
              rw [hwy]
              simp [hxu, hxv, hyu, hyv, sub_selfF, add_zeroF]
    have hsum_eq :
        sumFin (fun x : Fin n => sumFin (fun y : Fin n =>
          if G'.adj x y then hWeight (G'.deg x) (G'.deg y) else F.zero) -
          sumFin (fun y : Fin n =>
          if G.adj x y then hWeight (G.deg x) (G.deg y) else F.zero)) =
        sumFin (fun x => sumFin (fun y =>
          (if x = u ∧ y = v then hWeight (G.deg u + 1) (G.deg v + 1) else F.zero) +
          (if x = v ∧ y = u then hWeight (G.deg u + 1) (G.deg v + 1) else F.zero) -
          (if x = u ∧ G.adj u y = true then hWeight (G.deg u) (G.deg y) - hWeight (G.deg u + 1) (G.deg y) else F.zero) -
          (if y = u ∧ G.adj u x = true then hWeight (G.deg u) (G.deg x) - hWeight (G.deg u + 1) (G.deg x) else F.zero) -
          (if x = v ∧ G.adj v y = true then hWeight (G.deg v) (G.deg y) - hWeight (G.deg v + 1) (G.deg y) else F.zero) -
          (if y = v ∧ G.adj v x = true then hWeight (G.deg v) (G.deg x) - hWeight (G.deg v + 1) (G.deg x) else F.zero))) := by
      apply sumFin_congr; intro x
      rw [← sumFin_sub]
      exact sumFin_congr _ _ (fun y => hcell x y)
    rw [hsum_eq]
    -- Evaluate each of the 6 double sums!
    have hs1 : sumFin (fun x : Fin n => sumFin (fun y : Fin n =>
        if x = u ∧ y = v then hWeight (G.deg u + 1) (G.deg v + 1) else F.zero)) =
        hWeight (G.deg u + 1) (G.deg v + 1) := by
      have h1 : sumFin (fun x : Fin n => sumFin (fun y : Fin n =>
          if x = u ∧ y = v then hWeight (G.deg u + 1) (G.deg v + 1) else F.zero)) =
          sumFin (fun x : Fin n => if x = u then hWeight (G.deg u + 1) (G.deg v + 1) else F.zero) := by
        apply sumFin_congr; intro x
        by_cases hxu : x = u
        · subst hxu
          have := sumFin_single v (hWeight (G.deg x + 1) (G.deg v + 1) : K)
          simpa using this
        · simp [hxu, sumFin_zero]
      rw [h1, sumFin_single]
    have hs2 : sumFin (fun x : Fin n => sumFin (fun y : Fin n =>
        if x = v ∧ y = u then hWeight (G.deg u + 1) (G.deg v + 1) else F.zero)) =
        hWeight (G.deg u + 1) (G.deg v + 1) := by
      have h1 : sumFin (fun x : Fin n => sumFin (fun y : Fin n =>
          if x = v ∧ y = u then hWeight (G.deg u + 1) (G.deg v + 1) else F.zero)) =
          sumFin (fun x : Fin n => if x = v then hWeight (G.deg u + 1) (G.deg v + 1) else F.zero) := by
        apply sumFin_congr; intro x
        by_cases hxv : x = v
        · subst hxv
          have := sumFin_single u (hWeight (G.deg u + 1) (G.deg x + 1) : K)
          simpa using this
        · simp [hxv, sumFin_zero]
      rw [h1, sumFin_single]
    have hs3 : sumFin (fun x : Fin n => sumFin (fun y : Fin n =>
        if x = u ∧ G.adj u y = true then hWeight (G.deg u) (G.deg y) - hWeight (G.deg u + 1) (G.deg y) else F.zero)) =
        lossU := by
      have h1 : sumFin (fun x : Fin n => sumFin (fun y : Fin n =>
          if x = u ∧ G.adj u y = true then hWeight (G.deg u) (G.deg y) - hWeight (G.deg u + 1) (G.deg y) else F.zero)) =
          sumFin (fun x : Fin n => if x = u then lossU else F.zero) := by
        apply sumFin_congr; intro x
        by_cases hxu : x = u
        · subst hxu; simp [lossU]
        · simp [hxu, sumFin_zero]
      rw [h1, sumFin_single]
    have hs4 : sumFin (fun x : Fin n => sumFin (fun y : Fin n =>
        if y = u ∧ G.adj u x = true then hWeight (G.deg u) (G.deg x) - hWeight (G.deg u + 1) (G.deg x) else F.zero)) =
        lossU := by
      rw [sumFin_swap]; exact hs3
    have hs5 : sumFin (fun x : Fin n => sumFin (fun y : Fin n =>
        if x = v ∧ G.adj v y = true then hWeight (G.deg v) (G.deg y) - hWeight (G.deg v + 1) (G.deg y) else F.zero)) =
        lossV := by
      have h1 : sumFin (fun x : Fin n => sumFin (fun y : Fin n =>
          if x = v ∧ G.adj v y = true then hWeight (G.deg v) (G.deg y) - hWeight (G.deg v + 1) (G.deg y) else F.zero)) =
          sumFin (fun x : Fin n => if x = v then lossV else F.zero) := by
        apply sumFin_congr; intro x
        by_cases hxv : x = v
        · subst hxv; simp [lossV]
        · simp [hxv, sumFin_zero]
      rw [h1, sumFin_single]
    have hs6 : sumFin (fun x : Fin n => sumFin (fun y : Fin n =>
        if y = v ∧ G.adj v x = true then hWeight (G.deg v) (G.deg x) - hWeight (G.deg v + 1) (G.deg x) else F.zero)) =
        lossV := by
      rw [sumFin_swap]; exact hs5
    simp only [sumFin_sub, sumFin_add]
    rw [hs1, hs2, hs3, hs4, hs5, hs6]
    have h2 : (ofNatF 2 : K) = F.one + F.one := by
      change (F.zero + F.one) + F.one = F.one + F.one; rw [zero_addF]
    rw [h2, right_distribF, one_mulF]
    generalize (hWeight (G.deg u + 1) (G.deg v + 1) : K) = H
    generalize lossU = U
    generalize lossV = V
    simp only [sub_eq_add_negF]
    have htwice : ∀ a b : K, ((a + a) + b) + b = (a + b) + (a + b) := by
      intro a b
      calc ((a + a) + b) + b
          = (a + (a + b)) + b := by rw [add_assocF a a b]
        _ = (a + (b + a)) + b := by rw [add_commF a b]
        _ = ((a + b) + a) + b := by rw [← add_assocF a b a]
        _ = (a + b) + (a + b) := by rw [add_assocF (a + b) a b]
    rw [htwice H (-U), htwice (H + -U) (-V)]
  change F.zero < twoASO G' - twoASO G
  rw [hdiff]
  apply mul_posF h2pos
  -- Bound lossU ≤ √(G.deg u + 1) / 2 and lossV ≤ √(G.deg v + 1) / 2
  have hloss_bound : ∀ a : Fin n,
      sumFin (fun w : Fin n =>
        if G.adj a w then hWeight (G.deg a) (G.deg w) - hWeight (G.deg a + 1) (G.deg w) else F.zero) ≤
      F.sqrt (ofNatF (G.deg a + 1)) / ofNatF 2 := by
    intro a
    by_cases hda : G.deg a = 0
    · have hall : ∀ w : Fin n, G.adj a w = false := (countFin_eq_zero_iff _).1 hda
      have hzero : sumFin (fun w : Fin n =>
          if G.adj a w then hWeight (G.deg a) (G.deg w) - hWeight (G.deg a + 1) (G.deg w) else F.zero) = F.zero := by
        calc _ = sumFin (fun _ : Fin n => (F.zero : K)) :=
              sumFin_congr _ _ (fun w => by simp [hall w])
          _ = F.zero := sumFin_zero
      rw [hzero]
      exact div_nonnegF (sqrt_nonnegF (ofNatF_nonneg _)) h2pos
    · have hda1 : 1 ≤ G.deg a := by omega
      have hterm : ∀ w : Fin n,
          (if G.adj a w then hWeight (G.deg a) (G.deg w) - hWeight (G.deg a + 1) (G.deg w) else F.zero) ≤
          (if G.adj a w then F.one / (ofNatF 2 * F.sqrt (ofNatF (G.deg a))) else F.zero) := by
        intro w
        cases hadj : G.adj a w
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_reflF _
        · simp only [↓reduceIte]
          have h3 : 3 ≤ G.deg a + G.deg w := hG a w hadj
          have hdw1 : 1 ≤ G.deg w := by
            have hwa : G.adj w a = true := by rw [G.symm]; exact hadj
            exact (countFin_pos_iff (fun z => G.adj w z)).2 ⟨a, hwa⟩
          exact h_step_loss_le hda1 hdw1 h3
      have hsum_le := sumFin_le _ _ hterm
      rw [sumFin_const_bool] at hsum_le
      -- G.deg a * (1 / (2 * √(G.deg a))) = √(G.deg a) / 2 ≤ √(G.deg a + 1) / 2
      have hsimp : ofNatF (G.deg a) * (F.one / (ofNatF 2 * F.sqrt (ofNatF (G.deg a)))) =
                   F.sqrt (ofNatF (G.deg a)) / ofNatF 2 := by
        have hsda_pos : F.zero < F.sqrt (ofNatF (G.deg a)) := sqrt_posF (ofNatF_pos hda1)
        have h2s_pos : F.zero < ofNatF 2 * F.sqrt (ofNatF (G.deg a)) := mul_posF h2pos hsda_pos
        rw [mul_div_assocF, mul_oneF]
        apply mul_right_cancelF (ne_of_gtF h2s_pos)
        rw [div_mul_cancelF (ne_of_gtF h2s_pos), div_mul_eq_mul_divF,
            ← mul_assocF (F.sqrt (ofNatF (G.deg a))) (ofNatF 2),
            mul_commF (F.sqrt (ofNatF (G.deg a))) (ofNatF 2),
            mul_assocF (ofNatF 2), sqrt_mul_selfF (ofNatF_nonneg (G.deg a)),
            mul_commF (ofNatF 2), mul_div_cancelF (ne_of_gtF h2pos)]
      have hda_eq : countFin (fun w => G.adj a w) = G.deg a := rfl
      rw [hda_eq, hsimp] at hsum_le
      have hmono : F.sqrt (ofNatF (G.deg a)) / ofNatF 2 ≤ F.sqrt (ofNatF (G.deg a + 1)) / ofNatF 2 :=
        div_le_div_of_nonneg_rightF (sqrt_le_sqrtF (ofNatF_nonneg _) (ofNatF_le (by omega))) h2pos
      exact le_transF hsum_le hmono
  have hU := hloss_bound u
  have hV := hloss_bound v
  have hsum_loss : lossU + lossV ≤ (F.sqrt (ofNatF (G.deg u + 1)) + F.sqrt (ofNatF (G.deg v + 1))) / ofNatF 2 := by
    rw [← div_add_div_sameF]
    exact add_le_addF hU hV
  have hnew := h_new_edge_gt (K := K) hdeg
  have hlt : lossU + lossV < hWeight (G.deg u + 1) (G.deg v + 1) :=
    lt_of_le_of_ltF hsum_loss hnew
  have hrearr : hWeight (G.deg u + 1) (G.deg v + 1) - lossU - lossV =
                hWeight (G.deg u + 1) (G.deg v + 1) - (lossU + lossV) := by
    rw [sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF, neg_addF, add_assocF]
  rw [hrearr]
  exact sub_posF.2 hlt

/-! ## Section 5: Multipartite Graphs, Balancing Monotonicity, and Conjecture 4.1 -/

theorem ofNatF_inj {m n : Nat} (h : (ofNatF m : K) = ofNatF n) : m = n := by
  by_cases hlt : m < n
  · exact absurd h (ne_of_ltF (ofNatF_lt (K := K) hlt))
  · by_cases hgt : n < m
    · exact absurd h.symm (ne_of_ltF (ofNatF_lt (K := K) hgt))
    · omega

theorem sumFin_fiber {n k : Nat} (col : Fin n → Fin k) (f : Fin k → K) :
    sumFin (fun u : Fin n => f (col u)) =
    sumFin (fun i : Fin k => ofNatF (countFin (fun u : Fin n => decide (col u = i))) * f i) := by
  calc sumFin (fun u : Fin n => f (col u))
      = sumFin (fun u : Fin n => sumFin (fun i : Fin k => if col u = i then f i else F.zero)) := by
        apply sumFin_congr; intro u
        have h := sumFin_single (K := K) (col u) (f (col u))
        rw [← h]
        apply sumFin_congr; intro i
        by_cases heq : i = col u
        · subst heq; simp
        · have hne : col u ≠ i := fun h' => heq h'.symm
          simp [heq, hne]
    _ = sumFin (fun i : Fin k => sumFin (fun u : Fin n => if decide (col u = i) then f i else F.zero)) := by
        rw [sumFin_swap]
        apply sumFin_congr; intro i
        apply sumFin_congr; intro u
        simp
    _ = sumFin (fun i : Fin k => ofNatF (countFin (fun u : Fin n => decide (col u = i))) * f i) := by
        apply sumFin_congr; intro i
        exact sumFin_const_bool (fun u : Fin n => decide (col u = i)) (f i)

theorem hWeight_diag {d : Nat} (hd : 2 ≤ d) :
    (hWeight d d : K) = ofNatF d / F.sqrt (ofNatF (d - 1)) := by
  have hsum : 3 ≤ d + d := by omega
  rw [hWeight_eq hsum]
  have hd1_pos : F.zero < (ofNatF (d - 1) : K) := ofNatF_pos (by omega)
  have hsd1_pos : F.zero < F.sqrt (ofNatF (d - 1) : K) := sqrt_posF hd1_pos
  have hrhs_nn : F.zero ≤ (ofNatF d : K) / F.sqrt (ofNatF (d - 1)) :=
    div_nonnegF (ofNatF_nonneg d) hsd1_pos
  apply sqrt_uniqueF hrhs_nn
  rw [div_mul_divF _ _ _ _ (ne_of_gtF hsd1_pos) (ne_of_gtF hsd1_pos),
      sqrt_mul_selfF (le_of_ltF hd1_pos)]
  have h2pos : F.zero < (ofNatF 2 : K) := ofNatF_pos (by omega)
  have hnum : (ofNatF (d * d + d * d) : K) = ofNatF 2 * (ofNatF d * ofNatF d) := by
    rw [← ofNatF_mul d d, ← ofNatF_mul 2 (d * d)]
    have : d * d + d * d = 2 * (d * d) := by omega
    rw [this]
  have hden : (ofNatF (d + d - 2) : K) = ofNatF 2 * ofNatF (d - 1) := by
    rw [← ofNatF_mul 2 (d - 1)]
    have : d + d - 2 = 2 * (d - 1) := by omega
    rw [this]
  rw [hnum, hden]
  have h2d1_ne : (ofNatF 2 : K) * ofNatF (d - 1) ≠ F.zero := ne_of_gtF (mul_posF h2pos hd1_pos)
  apply mul_right_cancelF h2d1_ne
  rw [div_mul_cancelF h2d1_ne, div_mul_eq_mul_divF, mul_commF (ofNatF 2 : K) (ofNatF (d - 1)),
      ← mul_assocF (ofNatF d * ofNatF d), mul_commF (ofNatF d * ofNatF d * ofNatF (d - 1)) (ofNatF 2),
      ← mul_div_assocF (ofNatF 2), mul_div_cancelF (ne_of_gtF hd1_pos)]

end FieldTheory

/-! ### Graph-Theoretic Definitions for Multipartite and Turán Graphs -/

theorem sumFinNatAux_congr {m : Nat} (f g : ∀ i, i < m → Nat) (h : ∀ i hi, f i hi = g i hi) :
    sumFinNatAux m f = sumFinNatAux m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinNatAux]
    rw [ih _ _ (fun i hi => h i _), h k _]

theorem sumFinNat_congr {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i = g i) :
    sumFinNat f = sumFinNat g :=
  sumFinNatAux_congr _ _ (fun i hi => h ⟨i, hi⟩)

theorem sumFinNatAux_zero (m : Nat) : sumFinNatAux m (fun _ _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [sumFinNatAux, ih]

theorem sumFinNat_zero {n : Nat} : sumFinNat (fun _ : Fin n => 0) = 0 :=
  sumFinNatAux_zero n

theorem sumFinNatAux_add {m : Nat} (f g : ∀ i, i < m → Nat) :
    sumFinNatAux m (fun i hi => f i hi + g i hi) = sumFinNatAux m f + sumFinNatAux m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinNatAux]
    rw [ih]; omega

theorem sumFinNat_add {n : Nat} (f g : Fin n → Nat) :
    sumFinNat (fun i => f i + g i) = sumFinNat f + sumFinNat g :=
  sumFinNatAux_add _ _

theorem sumFinNatAux_le {m : Nat} (f g : ∀ i, i < m → Nat) (h : ∀ i hi, f i hi ≤ g i hi) :
    sumFinNatAux m f ≤ sumFinNatAux m g := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumFinNatAux]
    exact Nat.add_le_add (ih _ _ (fun i hi => h i _)) (h k _)

theorem sumFinNat_le {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    sumFinNat f ≤ sumFinNat g :=
  sumFinNatAux_le _ _ (fun i hi => h ⟨i, hi⟩)

theorem sumFinNatAux_single {m : Nat} (idx : Nat) (hidx : idx < m) (v : Nat) :
    sumFinNatAux m (fun i _ => if i = idx then v else 0) = v := by
  induction m with
  | zero => omega
  | succ k ih =>
    simp only [sumFinNatAux]
    by_cases heq : k = idx
    · subst heq
      have h0 : sumFinNatAux k (fun i _ => if i = k then v else 0) = 0 := by
        calc sumFinNatAux k (fun i _ => if i = k then v else 0)
            = sumFinNatAux k (fun _ _ => 0) :=
              sumFinNatAux_congr _ _ (fun i hi => by simp [Nat.ne_of_lt hi])
          _ = 0 := sumFinNatAux_zero k
      rw [h0]; simp
    · have hlt : idx < k := by omega
      simp [heq, ih hlt]

theorem sumFinNat_single {n : Nat} (j : Fin n) (v : Nat) :
    sumFinNat (fun i : Fin n => if i = j then v else 0) = v := by
  unfold sumFinNat
  have h : sumFinNatAux n (fun i hi => if (⟨i, hi⟩ : Fin n) = j then v else 0)
      = sumFinNatAux n (fun i _ => if i = j.val then v else 0) := by
    apply sumFinNatAux_congr; intro i hi
    split
    · next h2 =>
      have h1 : i = j.val := congrArg Fin.val h2
      simp [h1]
    · next h2 =>
      have h1 : i ≠ j.val := fun heq => h2 (Fin.ext heq)
      simp [h1]
  rw [h]
  exact sumFinNatAux_single j.val j.isLt v

theorem sumFinNat_ge_single {n : Nat} (f : Fin n → Nat) (j : Fin n) :
    f j ≤ sumFinNat f := by
  have hle : sumFinNat (fun i : Fin n => if i = j then f j else 0) ≤ sumFinNat f := by
    apply sumFinNat_le; intro i
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rwa [sumFinNat_single] at hle

theorem sumFinNat_ge_pair {n : Nat} (f : Fin n → Nat) {p q : Fin n} (hpq : p ≠ q) :
    f p + f q ≤ sumFinNat f := by
  have hle : sumFinNat (fun i : Fin n => (if i = p then f p else 0) + (if i = q then f q else 0)) ≤
      sumFinNat f := by
    apply sumFinNat_le; intro i
    by_cases hp : i = p
    · subst hp; simp [hpq]
    · by_cases hq : i = q
      · subst hq; simp [hp]
      · simp [hp, hq]
  rw [sumFinNat_add, sumFinNat_single, sumFinNat_single] at hle
  exact hle

theorem sumFinNat_update_sub {n : Nat} (f : Fin n → Nat) (j : Fin n) (v : Nat) :
    sumFinNat (fun i => if i = j then v else f i) + f j = sumFinNat f + v := by
  have h1 : sumFinNat (fun i => (if i = j then v else f i) + (if i = j then f j else 0)) =
      sumFinNat (fun i => f i + (if i = j then v else 0)) := by
    apply sumFinNat_congr; intro i
    by_cases h : i = j
    · subst h; simp; omega
    · simp [h]
  rw [sumFinNat_add, sumFinNat_add, sumFinNat_single, sumFinNat_single] at h1
  exact h1

theorem sumFinNat_const_boolAux {m : Nat} (p : ∀ i, i < m → Bool) (c : Nat) :
    sumFinNatAux m (fun i hi => if p i hi then c else 0) = countFinAux m p * c := by
  induction m with
  | zero => simp [sumFinNatAux, countFinAux]
  | succ k ih =>
    simp only [sumFinNatAux, countFinAux]
    rw [ih]
    cases hp : p k (Nat.lt_succ_self k)
    · simp
    · simp [Nat.add_mul]

theorem sumFinNat_const_bool {n : Nat} (p : Fin n → Bool) (c : Nat) :
    sumFinNat (fun i => if p i then c else 0) = countFin p * c :=
  sumFinNat_const_boolAux _ c

theorem sumFinNat_const {n : Nat} (c : Nat) :
    sumFinNat (fun _ : Fin n => c) = n * c := by
  have hc : ∀ m, countFinAux m (fun _ _ => true) = m := by
    intro m; induction m with
    | zero => rfl
    | succ k ih => simp only [countFinAux, ↓reduceIte, ih]
  have h := sumFinNat_const_boolAux (m := n) (fun _ _ => true) c
  simp only [↓reduceIte, hc] at h
  exact h

theorem sumFinNat_lt {n : Nat} (f g : Fin n → Nat) (hle : ∀ i, f i ≤ g i)
    (j : Fin n) (hlt : f j < g j) : sumFinNat f < sumFinNat g := by
  have hstep : sumFinNat f + g j = sumFinNat (fun i => if i = j then g j else f i) + f j :=
    (sumFinNat_update_sub f j (g j)).symm
  have hle2 : sumFinNat (fun i => if i = j then g j else f i) ≤ sumFinNat g := by
    apply sumFinNat_le; intro i
    by_cases h : i = j
    · subst h; simp
    · simp [h, hle i]
  omega

theorem sumFinNat_eq_zero_iff {n : Nat} (f : Fin n → Nat) :
    sumFinNat f = 0 ↔ ∀ i : Fin n, f i = 0 := by
  constructor
  · intro h0 i
    have := sumFinNat_ge_single f i
    omega
  · intro hall
    calc sumFinNat f = sumFinNat (fun _ : Fin n => 0) := sumFinNat_congr _ _ hall
      _ = 0 := sumFinNat_zero

theorem sumFinNat_swapAux {m₁ m₂ : Nat} (f : ∀ i, i < m₁ → ∀ j, j < m₂ → Nat) :
    sumFinNatAux m₁ (fun i hi => sumFinNatAux m₂ (fun j hj => f i hi j hj)) =
    sumFinNatAux m₂ (fun j hj => sumFinNatAux m₁ (fun i hi => f i hi j hj)) := by
  induction m₁ with
  | zero => simp only [sumFinNatAux]; rw [sumFinNatAux_zero]
  | succ k ih => simp only [sumFinNatAux]; rw [ih, ← sumFinNatAux_add]

theorem sumFinNat_swap {n₁ n₂ : Nat} (f : Fin n₁ → Fin n₂ → Nat) :
    sumFinNat (fun i => sumFinNat (fun j => f i j)) =
    sumFinNat (fun j => sumFinNat (fun i => f i j)) :=
  sumFinNat_swapAux _

/-- A graph `G` is `k`-partite if its vertices admit a proper `k`-coloring
    (empty color classes are allowed). -/
def IsKPartite {n : Nat} (k : Nat) (G : SimpleGraph n) : Prop :=
  ∃ col : Fin n → Fin k, ∀ u v : Fin n, G.adj u v = true → col u ≠ col v

/-- The complete `k`-partite graph induced by a coloring `col : Fin n → Fin k`. -/
def completePartite {n k : Nat} (col : Fin n → Fin k) : SimpleGraph n where
  adj u v := decide (col u ≠ col v)
  loopless u := by simp
  symm u v := by
    by_cases h : col u = col v
    · simp [h]
    · have h' : col v ≠ col u := fun heq => h heq.symm
      simp [h, h']

/-- The size of color class `i` under coloring `col`. -/
def partSize {n k : Nat} (col : Fin n → Fin k) (i : Fin k) : Nat :=
  countFin (fun u : Fin n => decide (col u = i))

/-- A part-size vector is balanced if any two parts differ in size by at most `1`. -/
def IsBalanced {k : Nat} (s : Fin k → Nat) : Prop :=
  ∀ i j : Fin k, s i ≤ s j + 1

/-- A simple graph on `n` vertices is a `k`-partite Turán graph `T_n(k)` if it is
    complete `k`-partite with balanced part sizes (differing by at most `1`). -/
def IsTuranGraph {n : Nat} (k : Nat) (G : SimpleGraph n) : Prop :=
  ∃ col : Fin n → Fin k, G = completePartite col ∧ IsBalanced (partSize col)

/-- Canonical Turán coloring `i ↦ i mod k`. -/
def turanColoring (n k : Nat) (hk : 0 < k) : Fin n → Fin k :=
  fun i => ⟨i.val % k, Nat.mod_lt i.val hk⟩

/-- Canonical Turán graph `T_n(k)`. -/
def turanGraph (n k : Nat) (hk : 0 < k) : SimpleGraph n :=
  completePartite (turanColoring n k hk)

theorem partSize_turanColoring (n k : Nat) (hk : 0 < k) (j : Fin k) :
    partSize (turanColoring n k hk) j = n / k + if j.val < n % k then 1 else 0 := by
  unfold partSize countFin turanColoring
  have haux : ∀ m : Nat,
      countFinAux m (fun i _ => decide ((⟨i % k, Nat.mod_lt i hk⟩ : Fin k) = j)) =
      m / k + if j.val < m % k then 1 else 0 := by
    intro m
    induction m with
    | zero => simp [countFinAux]
    | succ r ih =>
      simp only [countFinAux, ih]
      have hite : (if decide ((⟨r % k, Nat.mod_lt r hk⟩ : Fin k) = j) = true then 1 else 0) =
                  (if r % k = j.val then 1 else 0) := by
        by_cases h : r % k = j.val
        · have heq : (⟨r % k, Nat.mod_lt r hk⟩ : Fin k) = j := Fin.ext h
          rw [ite_eq_left_iff.2 (fun h' => absurd (decide_eq_true heq) h'),
              ite_eq_left_iff.2 (fun h' => absurd h h')]
        · have hne : (⟨r % k, Nat.mod_lt r hk⟩ : Fin k) ≠ j := fun heq => h (congrArg Fin.val heq)
          simp [h, hne]
      rw [hite]
      have hdiv := Nat.div_add_mod r k
      have hmod_lt : r % k < k := Nat.mod_lt r hk
      by_cases hwrap : r % k + 1 = k
      · have hmul_succ : k * (r / k + 1) = k * (r / k) + k := Nat.mul_succ _ _
        have hsucc_div : (r + 1) / k = r / k + 1 := by
          have h1 : r + 1 = k * (r / k + 1) := by omega
          rw [h1, Nat.mul_div_right _ hk]
        have hsucc_mod : (r + 1) % k = 0 := by
          have h1 : r + 1 = k * (r / k + 1) := by omega
          rw [h1, Nat.mul_mod_right]
        rw [hsucc_div, hsucc_mod]
        have hjlt : j.val < k := j.isLt
        by_cases heq : r % k = j.val
        · simp only [heq, ↓reduceIte]
          have : ¬ (j.val < j.val) := Nat.lt_irrefl _
          have : ¬ (j.val < 0) := by omega
          simp [*]
        · have hlt' : j.val < r % k := by omega
          have h0 : ¬ (j.val < 0) := by omega
          simp [heq, hlt', h0]
      · have hlt_k : r % k + 1 < k := by omega
        have hsucc_div : (r + 1) / k = r / k := by
          have h1 : r + 1 = k * (r / k) + (r % k + 1) := by omega
          conv => lhs; rw [h1]
          rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hlt_k, Nat.add_zero]
        have hsucc_mod : (r + 1) % k = r % k + 1 := by
          have h1 : r + 1 = k * (r / k) + (r % k + 1) := by omega
          conv => lhs; rw [h1]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_k]
        rw [hsucc_div, hsucc_mod]
        by_cases heq : r % k = j.val
        · simp [heq]
        · by_cases hlt1 : j.val < r % k
          · have h2 : j.val < r % k + 1 := by omega
            simp [heq, hlt1, h2]
          · have h2 : ¬ (j.val < r % k + 1) := by omega
            simp [heq, hlt1, h2]
  exact haux n

theorem turanGraph_isTuran (n k : Nat) (hk : 0 < k) :
    IsTuranGraph k (turanGraph n k hk) := by
  refine ⟨turanColoring n k hk, rfl, fun i j => ?_⟩
  rw [partSize_turanColoring n k hk i, partSize_turanColoring n k hk j]
  split <;> split <;> omega

theorem sumFinNat_partSize {n k : Nat} (col : Fin n → Fin k) :
    sumFinNat (partSize col) = n := by
  have h1 : sumFinNat (fun u : Fin n => sumFinNat (fun i : Fin k => if col u = i then 1 else 0)) =
      sumFinNat (fun _ : Fin n => 1) := by
    apply sumFinNat_congr; intro u
    have hs := sumFinNat_single (col u) 1
    calc sumFinNat (fun i : Fin k => if col u = i then 1 else 0)
        = sumFinNat (fun i : Fin k => if i = col u then 1 else 0) := by
          apply sumFinNat_congr; intro i
          by_cases h : i = col u
          · subst h; simp
          · have h' : col u ≠ i := fun heq => h heq.symm
            simp [h, h']
      _ = 1 := hs
  rw [sumFinNat_swap] at h1
  have h2 : sumFinNat (fun i : Fin k => sumFinNat (fun u : Fin n => if col u = i then 1 else 0)) =
      sumFinNat (partSize col) := by
    apply sumFinNat_congr; intro i
    unfold partSize
    have hc := sumFinNat_const_bool (fun u : Fin n => decide (col u = i)) 1
    simp only [Nat.mul_one] at hc
    rw [← hc]; apply sumFinNat_congr; intro u; simp
  rw [h2, sumFinNat_const, Nat.mul_one] at h1
  exact h1

theorem deg_completePartite {n k : Nat} (col : Fin n → Fin k) (u : Fin n) :
    (completePartite col).deg u = n - partSize col (col u) := by
  have hcomp := countFin_add_compl (fun v : Fin n => decide (col u = col v))
  have h1 : countFin (fun v : Fin n => !decide (col u = col v)) = (completePartite col).deg u := by
    unfold SimpleGraph.deg completePartite
    apply countFin_congr; intro v
    by_cases h : col u = col v <;> simp [h]
  have h2 : countFin (fun v : Fin n => decide (col u = col v)) = partSize col (col u) := by
    unfold partSize
    apply countFin_congr; intro v
    by_cases h : col u = col v
    · simp [h]
    · have h' : col v ≠ col u := fun heq => h heq.symm
      simp [h, h']
  rw [h1, h2] at hcomp
  omega

theorem completePartite_noIsolatedEdge {n k : Nat} (hn : 3 ≤ n) (col : Fin n → Fin k) :
    (completePartite col).NoIsolatedEdge := by
  intro u v huv
  have hne : col u ≠ col v := by
    simp only [completePartite, decide_eq_true_eq] at huv
    exact huv
  rw [deg_completePartite, deg_completePartite]
  have hpair := sumFinNat_ge_pair (partSize col) hne
  rw [sumFinNat_partSize] at hpair
  omega

theorem balanced_partSize_spec {k : Nat} (hk : 0 < k) (n : Nat) (s : Fin k → Nat)
    (hsum : sumFinNat s = n) (hbal : IsBalanced s) :
    (∀ i : Fin k, s i = n / k ∨ s i = n / k + 1) ∧
    countFin (fun i : Fin k => decide (s i = n / k + 1)) = n % k ∧
    countFin (fun i : Fin k => decide (s i = n / k)) = k - n % k := by
  have hdiv := Nat.div_add_mod n k
  have hmod_lt : n % k < k := Nat.mod_lt n hk
  have hvals : ∀ i : Fin k, s i = n / k ∨ s i = n / k + 1 := by
    intro i
    by_cases hhi : n / k + 2 ≤ s i
    · have hall : ∀ j : Fin k, n / k + 1 ≤ s j := fun j => by have := hbal i j; omega
      have hle : sumFinNat (fun _ : Fin k => n / k + 1) ≤ sumFinNat s := sumFinNat_le _ _ hall
      rw [sumFinNat_const, hsum] at hle
      have : k * (n / k + 1) = k * (n / k) + k := Nat.mul_succ _ _
      omega
    · by_cases hlo : s i + 1 ≤ n / k
      · have hall : ∀ j : Fin k, s j ≤ n / k := fun j => by have := hbal j i; omega
        have hlt : sumFinNat s < sumFinNat (fun _ : Fin k => n / k) :=
          sumFinNat_lt s (fun _ => n / k) hall i (by omega)
        rw [sumFinNat_const, hsum] at hlt
        omega
      · omega
  have hsplit : ∀ i : Fin k, s i = n / k + (if decide (s i = n / k + 1) then 1 else 0) := by
    intro i
    rcases hvals i with h0 | h1
    · simp [h0]
    · simp [h1]
  have hsum_eq : sumFinNat s = k * (n / k) + countFin (fun i : Fin k => decide (s i = n / k + 1)) := by
    calc sumFinNat s
        = sumFinNat (fun i : Fin k => n / k + (if decide (s i = n / k + 1) then 1 else 0)) :=
          sumFinNat_congr _ _ hsplit
      _ = sumFinNat (fun _ : Fin k => n / k) +
          sumFinNat (fun i : Fin k => if decide (s i = n / k + 1) then 1 else 0) :=
          sumFinNat_add _ _
      _ = k * (n / k) + countFin (fun i : Fin k => decide (s i = n / k + 1)) := by
          rw [sumFinNat_const, sumFinNat_const_bool, Nat.mul_one]
  have hcnt1 : countFin (fun i : Fin k => decide (s i = n / k + 1)) = n % k := by omega
  have hcomp := countFin_add_compl (fun i : Fin k => decide (s i = n / k + 1))
  have hcompl_eq : countFin (fun i : Fin k => !decide (s i = n / k + 1)) =
      countFin (fun i : Fin k => decide (s i = n / k)) := by
    apply countFin_congr; intro i
    rcases hvals i with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  rw [hcnt1, hcompl_eq] at hcomp
  exact ⟨hvals, hcnt1, by omega⟩

theorem turan_hasEdge {n k : Nat} (hn : 3 ≤ n) (hk : 2 ≤ k) {T : SimpleGraph n}
    (hT : IsTuranGraph k T) : T.HasEdge := by
  rcases hT with ⟨col, rfl, hbal⟩
  let u0 : Fin n := ⟨0, by omega⟩
  have hsz_lt : partSize col (col u0) < n := by
    have ⟨q, hq⟩ : ∃ q : Fin k, q ≠ col u0 := by
      by_cases h0 : (⟨0, by omega⟩ : Fin k) = col u0
      · refine ⟨⟨1, by omega⟩, fun heq => ?_⟩
        rw [← h0] at heq
        have hval := congrArg Fin.val heq
        dsimp at hval; omega
      · exact ⟨⟨0, by omega⟩, h0⟩
    have h1 := hbal (col u0) q
    have hpair := sumFinNat_ge_pair (partSize col) hq.symm
    rw [sumFinNat_partSize] at hpair
    omega
  have hdeg_pos : 0 < (completePartite col).deg u0 := by
    rw [deg_completePartite]; omega
  obtain ⟨v0, hv0⟩ := (countFin_pos_iff (fun v => (completePartite col).adj u0 v)).1 hdeg_pos
  exact ⟨u0, v0, hv0⟩

/-- Subgraph relation between two simple graphs on `Fin n`. -/
def Subgraph {n : Nat} (G H : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, G.adj u v = true → H.adj u v = true

/-- Number of ordered adjacent pairs in `H` that are absent in `G`. -/
def missingEdgeCount {n : Nat} (G H : SimpleGraph n) : Nat :=
  sumFinNat (fun u : Fin n => countFin (fun v : Fin n => H.adj u v && !G.adj u v))

theorem missingEdgeCount_addEdge_lt {n : Nat} {G H : SimpleGraph n}
    (u v : Fin n) (huv : u ≠ v) (hno : G.adj u v = false) (hH : H.adj u v = true) :
    missingEdgeCount (G.addEdge u v huv) H < missingEdgeCount G H := by
  unfold missingEdgeCount
  apply sumFinNat_lt _ _ (fun x => ?_) u
  · have hle : ∀ y : Fin n,
        (H.adj u y && !(G.addEdge u v huv).adj u y) = true →
        (H.adj u y && !G.adj u y) = true := by
      intro y hy
      rw [SimpleGraph.addEdge_adj_eq] at hy
      cases hHy : H.adj u y <;> cases hGy : G.adj u y <;> simp_all
    have hrow_eq : countFin (fun y : Fin n => H.adj u y && !(G.addEdge u v huv).adj u y) ≤
        countFin (fun y : Fin n => if y = v then false else H.adj u y && !G.adj u y) := by
      apply countFin_le; intro y hy
      by_cases hyv : y = v
      · subst hyv
        rw [SimpleGraph.addEdge_adj_eq] at hy
        simp at hy
      · simp only [hyv, ↓reduceIte]
        exact hle y hy
    have htrue : (H.adj u v && !G.adj u v) = true := by simp [hH, hno]
    have hdrop := countFin_update_false (fun y : Fin n => H.adj u y && !G.adj u y) v htrue
    omega
  · apply countFin_le; intro y hy
    rw [SimpleGraph.addEdge_adj_eq] at hy
    cases hHx : H.adj x y <;> cases hGx : G.adj x y <;> simp_all

/-- Squared-part-size potential `Φ(s) = ∑_i s_i²`, strictly decreasing under balancing. -/
def balancePotential {k : Nat} (s : Fin k → Nat) : Nat :=
  sumFinNat (fun i : Fin k => s i * s i)

theorem exists_unbalanced_pair {k : Nat} {s : Fin k → Nat} (h : ¬ IsBalanced s) :
    ∃ p q : Fin k, s q + 2 ≤ s p := by
  apply Classical.byContradiction
  intro hno
  apply h
  intro i j
  have hnot : ¬ (s j + 2 ≤ s i) := fun h2 => hno ⟨i, j, h2⟩
  omega

theorem balanceColoring_props {n k : Nat} (col : Fin n → Fin k) {p q : Fin k} (hpq : p ≠ q)
    {v : Fin n} (hv : col v = p) :
    let col' : Fin n → Fin k := fun u => if u = v then q else col u
    partSize col' p = partSize col p - 1 ∧
    partSize col' q = partSize col q + 1 ∧
    (∀ i : Fin k, i ≠ p → i ≠ q → partSize col' i = partSize col i) := by
  intro col'
  refine ⟨?_, ?_, ?_⟩
  · unfold partSize
    have h1 : countFin (fun u : Fin n => decide (col' u = p)) =
        countFin (fun u : Fin n => if u = v then false else decide (col u = p)) := by
      apply countFin_congr; intro u
      by_cases huv : u = v
      · subst huv; simp [col', hpq.symm]
      · simp [col', huv]
    rw [h1]
    have h2 := countFin_update_false (fun u : Fin n => decide (col u = p)) v (by simp [hv])
    omega
  · unfold partSize
    have h1 : countFin (fun u : Fin n => decide (col' u = q)) =
        countFin (fun u : Fin n => if u = v then true else decide (col u = q)) := by
      apply countFin_congr; intro u
      by_cases huv : u = v
      · subst huv; simp [col']
      · simp [col', huv]
    rw [h1]
    exact countFin_update_true (fun u : Fin n => decide (col u = q)) v (by simp [hv, hpq])
  · intro i hip hiq
    unfold partSize
    apply countFin_congr; intro u
    by_cases huv : u = v
    · subst huv; simp [col', hv, hip.symm, hiq.symm]
    · simp [col', huv]

theorem balancePotential_lt {k : Nat} (s s' : Fin k → Nat) {p q : Fin k} (hpq : p ≠ q)
    (hab : s q + 2 ≤ s p)
    (hp : s' p = s p - 1) (hq : s' q = s q + 1)
    (hother : ∀ i : Fin k, i ≠ p → i ≠ q → s' i = s i) :
    balancePotential s' < balancePotential s := by
  unfold balancePotential
  let a := s p
  let b := s q
  have h1 : sumFinNat (fun i : Fin k => s' i * s' i) + (a * a + b * b) =
      sumFinNat (fun i : Fin k => s i * s i) + ((a - 1) * (a - 1) + (b + 1) * (b + 1)) := by
    have hpoint : ∀ i : Fin k,
        s' i * s' i + (if i = p then a * a else 0) + (if i = q then b * b else 0) =
        s i * s i + (if i = p then (a - 1) * (a - 1) else 0) + (if i = q then (b + 1) * (b + 1) else 0) := by
      intro i
      by_cases hip : i = p
      · subst hip; simp [hp, hpq, a]; omega
      · by_cases hiq : i = q
        · subst hiq; simp [hq, hip, b]; omega
        · simp [hip, hiq, hother i hip hiq]
    have hsum := sumFinNat_congr _ _ hpoint
    simp only [sumFinNat_add, sumFinNat_single] at hsum
    omega
  have hdrop : (a - 1) * (a - 1) + (b + 1) * (b + 1) < a * a + b * b := by
    have ha1 : ((a - 1 : Nat) : Int) = (a : Int) - 1 := by omega
    have hdiff : ((a : Int) * (a : Int) + (b : Int) * (b : Int)) -
        (((a - 1 : Nat) : Int) * ((a - 1 : Nat) : Int) + ((b : Int) + 1) * ((b : Int) + 1)) =
        2 * ((a : Int) - (b : Int) - 1) := by
      rw [ha1]; grind
    have hpos : (0 : Int) < 2 * ((a : Int) - (b : Int) - 1) := by omega
    have hltI : (((a - 1) * (a - 1) + (b + 1) * (b + 1) : Nat) : Int) <
        ((a * a + b * b : Nat) : Int) := by
      have e1 : (((a - 1) * (a - 1) + (b + 1) * (b + 1) : Nat) : Int) =
          ((a - 1 : Nat) : Int) * ((a - 1 : Nat) : Int) + ((b : Int) + 1) * ((b : Int) + 1) := by grind
      have e2 : ((a * a + b * b : Nat) : Int) = (a : Int) * (a : Int) + (b : Int) * (b : Int) := by grind
      omega
    exact Int.ofNat_lt.1 hltI
  omega

/-- Binomial coefficient `m choose 2 = m * (m - 1) / 2`. -/
def choose2 (m : Nat) : Nat := m * (m - 1) / 2

theorem two_mul_choose2 (m : Nat) : 2 * choose2 m = m * (m - 1) := by
  unfold choose2
  have heven : 2 ∣ m * (m - 1) := by
    by_cases h : m % 2 = 0
    · exact ⟨(m / 2) * (m - 1), by
        have hm : m = 2 * (m / 2) := by omega
        calc m * (m - 1) = (2 * (m / 2)) * (m - 1) := by rw [← hm]
          _ = 2 * ((m / 2) * (m - 1)) := Nat.mul_assoc _ _ _⟩
    · exact ⟨m * ((m - 1) / 2), by
        have hm1 : m - 1 = 2 * ((m - 1) / 2) := by omega
        calc m * (m - 1) = m * (2 * ((m - 1) / 2)) := by rw [← hm1]
          _ = 2 * (m * ((m - 1) / 2)) := by grind⟩
  exact Nat.mul_div_cancel' heven

/-! ### Field-Valued Partite ASO, Balancing, Turán Formula, and Main Theorem -/

section MainTheorem

variable {K : Type} [F : OrdSqrtField K]

theorem aso_eq_zero_of_no_edge {n : Nat} (G : SimpleGraph n) (hno : ¬ G.HasEdge) :
    (ASO G : K) = F.zero := by
  unfold ASO twoASO
  have hall : ∀ x y : Fin n, G.adj x y = false := by
    intro x y
    cases h : G.adj x y
    · rfl
    · exact absurd ⟨x, y, h⟩ hno
  have hsum : sumFin (fun x : Fin n => sumFin (fun y : Fin n =>
      if G.adj x y then (hWeight (G.deg x) (G.deg y) : K) else F.zero)) = F.zero := by
    calc _ = sumFin (fun _ : Fin n => (F.zero : K)) := by
            apply sumFin_congr; intro x
            calc _ = sumFin (fun _ : Fin n => (F.zero : K)) :=
                  sumFin_congr _ _ (fun y => by simp [hall x y])
              _ = F.zero := sumFin_zero
      _ = F.zero := sumFin_zero
  rw [hsum, zero_divF]

theorem aso_pos_of_hasEdge {n : Nat} (G : SimpleGraph n) (hG : G.NoIsolatedEdge)
    (hedge : G.HasEdge) : F.zero < (ASO G : K) := by
  rcases hedge with ⟨u, v, huv⟩
  have h2pos : F.zero < (ofNatF 2 : K) := ofNatF_pos (by omega)
  unfold ASO
  apply div_posF _ h2pos
  unfold twoASO
  have hnonneg : ∀ x y : Fin n,
      F.zero ≤ (if G.adj x y then (hWeight (G.deg x) (G.deg y) : K) else F.zero) := by
    intro x y
    cases h : G.adj x y
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_reflF _
    · simp only [↓reduceIte]
      exact le_of_ltF (hWeight_pos (hG x y h))
  have hrow_nn : ∀ x : Fin n,
      F.zero ≤ sumFin (fun y : Fin n =>
        if G.adj x y then (hWeight (G.deg x) (G.deg y) : K) else F.zero) :=
    fun x => sumFin_nonneg _ (hnonneg x)
  have hrow_pos : F.zero < sumFin (fun y : Fin n =>
      if G.adj u y then (hWeight (G.deg u) (G.deg y) : K) else F.zero) := by
    have hlt := sumFin_lt (fun _ : Fin n => (F.zero : K))
      (fun y : Fin n => if G.adj u y then (hWeight (G.deg u) (G.deg y) : K) else F.zero)
      (hnonneg u) v (by simp only [huv, ↓reduceIte]; exact hWeight_pos (hG u v huv))
    rwa [sumFin_zero] at hlt
  have hlt2 := sumFin_lt (fun _ : Fin n => (F.zero : K))
    (fun x : Fin n => sumFin (fun y : Fin n =>
      if G.adj x y then (hWeight (G.deg x) (G.deg y) : K) else F.zero))
    hrow_nn u hrow_pos
  rwa [sumFin_zero] at hlt2

/-- Any proper subgraph `G ⊊ completePartite col` with no isolated edge and at least
    one edge has strictly smaller `ASO` than `completePartite col`. -/
theorem aso_lt_completePartite_of_proper_subgraph {n k : Nat} (col : Fin n → Fin k)
    (G : SimpleGraph n) (hG : G.NoIsolatedEdge) (hedge : G.HasEdge)
    (hsub : Subgraph G (completePartite col)) (hne : G ≠ completePartite col) :
    (ASO G : K) < ASO (completePartite col) := by
  have hind : ∀ m : Nat, ∀ G : SimpleGraph n,
      missingEdgeCount G (completePartite col) = m →
      G.NoIsolatedEdge → G.HasEdge → Subgraph G (completePartite col) →
      G ≠ completePartite col → (ASO G : K) < ASO (completePartite col) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro G hm hG hedge hsub hne
      let H := completePartite col
      -- Find a missing edge (u0, v0) in H \ G
      have hex_miss : ∃ u0 v0 : Fin n, H.adj u0 v0 = true ∧ G.adj u0 v0 = false := by
        apply Classical.byContradiction
        intro hnone
        apply hne
        apply SimpleGraph.ext; intro x y
        cases hGx : G.adj x y
        · cases hHx : H.adj x y
          · rfl
          · exact absurd ⟨x, y, hHx, hGx⟩ hnone
        · exact (hsub x y hGx).symm
      rcases hex_miss with ⟨u0, v0, hH0, hG0⟩
      rcases hedge with ⟨x0, y0, hxy0⟩
      have hHxy0 : H.adj x0 y0 = true := hsub x0 y0 hxy0
      have hcol_xy0 : col x0 ≠ col y0 := by
        simp only [H, completePartite, decide_eq_true_eq] at hHxy0
        exact hHxy0
      have hdx0 : 1 ≤ G.deg x0 := (countFin_pos_iff (fun z => G.adj x0 z)).2 ⟨y0, hxy0⟩
      have hdy0 : 1 ≤ G.deg y0 :=
        (countFin_pos_iff (fun z => G.adj y0 z)).2 ⟨x0, by rw [G.symm]; exact hxy0⟩
      -- Pick a missing edge (u, v) of H \ G with deg_G(u) + deg_G(v) ≥ 1
      have hpick : ∃ u v : Fin n, u ≠ v ∧ H.adj u v = true ∧ G.adj u v = false ∧
          1 ≤ G.deg u + G.deg v := by
        by_cases hd : 1 ≤ G.deg u0 + G.deg v0
        · have huv0 : u0 ≠ v0 := by
            intro heq; subst heq; rw [H.loopless] at hH0; cases hH0
          exact ⟨u0, v0, huv0, hH0, hG0, hd⟩
        · have hdu0 : G.deg u0 = 0 := by omega
          have hno_u0 : ∀ z : Fin n, G.adj u0 z = false :=
            (countFin_eq_zero_iff (fun z => G.adj u0 z)).1 hdu0
          by_cases hcx : col u0 ≠ col x0
          · have hne_ux : u0 ≠ x0 := fun heq => hcx (congrArg col heq)
            have hHux : H.adj u0 x0 = true := by simp [H, completePartite, hcx]
            exact ⟨u0, x0, hne_ux, hHux, hno_u0 x0, by omega⟩
          · have hcy : col u0 ≠ col y0 := by
              intro heq; apply hcol_xy0
              have : col u0 = col x0 := Classical.byContradiction hcx
              rw [← this, heq]
            have hne_uy : u0 ≠ y0 := fun heq => hcy (congrArg col heq)
            have hHuy : H.adj u0 y0 = true := by simp [H, completePartite, hcy]
            exact ⟨u0, y0, hne_uy, hHuy, hno_u0 y0, by omega⟩
      rcases hpick with ⟨u, v, huv, hHuv, hGuv, hdeg_uv⟩
      let G' := G.addEdge u v huv
      have hstep : (ASO G : K) < ASO G' := aso_add_edge_strict G hG u v huv hGuv hdeg_uv
      have hG'_noiso : G'.NoIsolatedEdge := G.noIsolatedEdge_addEdge hG u v huv hGuv hdeg_uv
      have hG'_edge : G'.HasEdge := ⟨u, v, by simp [G', SimpleGraph.addEdge_adj_eq]⟩
      have hG'_sub : Subgraph G' H := by
        intro x y hxy
        rw [SimpleGraph.addEdge_adj_eq] at hxy
        by_cases h1 : G.adj x y = true
        · exact hsub x y h1
        · have h1f : G.adj x y = false := by cases h : G.adj x y <;> simp_all
          rw [h1f] at hxy
          by_cases h2 : x = u ∧ y = v
          · rcases h2 with ⟨rfl, rfl⟩; exact hHuv
          · by_cases h3 : x = v ∧ y = u
            · rcases h3 with ⟨rfl, rfl⟩; rw [H.symm]; exact hHuv
            · exfalso
              by_cases hxu : x = u <;> by_cases hyv : y = v <;>
                by_cases hxv : x = v <;> by_cases hyu : y = u <;> simp_all
      by_cases heq : G' = H
      · rw [heq] at hstep; exact hstep
      · have hmlt : missingEdgeCount G' H < m := by
          rw [← hm]
          exact missingEdgeCount_addEdge_lt u v huv hGuv hHuv
        exact lt_transF hstep (ih (missingEdgeCount G' H) hmlt G' rfl hG'_noiso hG'_edge hG'_sub heq)
  exact hind (missingEdgeCount G (completePartite col)) G rfl hG hedge hsub hne

/-- Twice the Augmented Sombor index of a complete `k`-partite graph with part sizes `s`. -/
def twoPartiteASO {k : Nat} (n : Nat) (s : Fin k → Nat) : K :=
  sumFin (fun i : Fin k => sumFin (fun j : Fin k =>
    if i ≠ j then ofNatF (s i * s j) * hWeight (n - s i) (n - s j) else F.zero))

/-- Augmented Sombor index of a complete `k`-partite graph with part sizes `s`. -/
def partiteASO {k : Nat} (n : Nat) (s : Fin k → Nat) : K :=
  twoPartiteASO n s / ofNatF 2

theorem twoASO_completePartite {n k : Nat} (col : Fin n → Fin k) :
    (twoASO (completePartite col) : K) = twoPartiteASO n (partSize col) := by
  unfold twoASO twoPartiteASO
  have hinner : ∀ u : Fin n,
      sumFin (fun v : Fin n =>
        if (completePartite col).adj u v then
          (hWeight ((completePartite col).deg u) ((completePartite col).deg v) : K)
        else F.zero) =
      sumFin (fun j : Fin k =>
        ofNatF (partSize col j) *
          (if col u ≠ j then hWeight (n - partSize col (col u)) (n - partSize col j) else F.zero)) := by
    intro u
    have hrew : sumFin (fun v : Fin n =>
        if (completePartite col).adj u v then
          (hWeight ((completePartite col).deg u) ((completePartite col).deg v) : K)
        else F.zero) =
        sumFin (fun v : Fin n =>
          (fun j : Fin k =>
            if col u ≠ j then hWeight (n - partSize col (col u)) (n - partSize col j) else F.zero) (col v)) := by
      apply sumFin_congr; intro v
      rw [deg_completePartite col u, deg_completePartite col v]
      simp only [completePartite, decide_eq_true_eq]
    rw [hrew]
    exact sumFin_fiber (K := K) col (fun j : Fin k =>
      if col u ≠ j then hWeight (n - partSize col (col u)) (n - partSize col j) else F.zero)
  rw [sumFin_congr _ _ hinner]
  rw [sumFin_fiber (K := K) col (fun i : Fin k => sumFin (fun j : Fin k =>
    ofNatF (partSize col j) *
      (if i ≠ j then hWeight (n - partSize col i) (n - partSize col j) else F.zero)))]
  apply sumFin_congr; intro i
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro j
  by_cases hij : i ≠ j
  · simp [hij]
    rw [← mul_assocF, ofNatF_mul]
    rfl
  · simp [hij, mul_zeroF]

theorem ASO_completePartite {n k : Nat} (col : Fin n → Fin k) :
    (ASO (completePartite col) : K) = partiteASO n (partSize col) := by
  unfold ASO partiteASO
  rw [twoASO_completePartite]

/-- Algebraic balancing step for positive part sizes `1 ≤ b`, `b + 2 ≤ a`:
    moving one vertex from part `p` (size `a`) to part `q` (size `b`) strictly increases
    `partiteASO`. -/
theorem partiteASO_balance_lt {k : Nat} (n : Nat) (s s' : Fin k → Nat)
    (hsum : sumFinNat s = n) {p q : Fin k} (hpq : p ≠ q)
    (hb : 1 ≤ s q) (hab : s q + 2 ≤ s p)
    (hp : s' p = s p - 1) (hq : s' q = s q + 1)
    (hother : ∀ i : Fin k, i ≠ p → i ≠ q → s' i = s i) :
    (partiteASO n s : K) < partiteASO n s' := by
  have h2pos : F.zero < (ofNatF 2 : K) := ofNatF_pos (by omega)
  unfold partiteASO
  apply div_lt_div_of_pos_rightF _ h2pos
  rw [← sub_posF]
  let a := s p
  let b := s q
  have hsum_ab : a + b ≤ n := by
    have hpair := sumFinNat_ge_pair s hpq
    omega
  let dA : K :=
    ofNatF ((a - 1) * (b + 1)) * hWeight (n - a + 1) (n - b - 1) -
    ofNatF (a * b) * hWeight (n - a) (n - b)
  let lossTerm : Fin k → K := fun i =>
    if i ≠ p ∧ i ≠ q then
      ofNatF (s i) * ((gTerm n (s i) a - gTerm n (s i) (a - 1)) -
                      (gTerm n (s i) (b + 1) - gTerm n (s i) b))
    else F.zero
  let dB : K := sumFin lossTerm
  -- Exact identity: twoPartiteASO n s' - twoPartiteASO n s = 2 * (dA - dB)
  have hdiff : (twoPartiteASO n s' : K) - twoPartiteASO n s = ofNatF 2 * (dA - dB) := by
    unfold twoPartiteASO
    rw [← sumFin_sub]
    have hcell : ∀ i j : Fin k,
        (if i ≠ j then ofNatF (s' i * s' j) * hWeight (n - s' i) (n - s' j) else F.zero) -
        (if i ≠ j then ofNatF (s i * s j) * hWeight (n - s i) (n - s j) else F.zero) =
        (if i = p ∧ j = q then dA else F.zero) +
        (if i = q ∧ j = p then dA else F.zero) +
        (if i = p ∧ (j ≠ p ∧ j ≠ q) then
            ofNatF (s j) * (gTerm n (s j) (a - 1) - gTerm n (s j) a) else F.zero) +
        (if i = q ∧ (j ≠ p ∧ j ≠ q) then
            ofNatF (s j) * (gTerm n (s j) (b + 1) - gTerm n (s j) b) else F.zero) +
        (if (i ≠ p ∧ i ≠ q) ∧ j = p then
            ofNatF (s i) * (gTerm n (s i) (a - 1) - gTerm n (s i) a) else F.zero) +
        (if (i ≠ p ∧ i ≠ q) ∧ j = q then
            ofNatF (s i) * (gTerm n (s i) (b + 1) - gTerm n (s i) b) else F.zero) := by
      intro i j
      have hna1 : n - (a - 1) = n - a + 1 := by omega
      have hnb1 : n - (b + 1) = n - b - 1 := by omega
      by_cases hip : i = p
      · subst hip
        by_cases hjq : j = q
        · subst hjq
          simp [hpq, hp, hq, hna1, hnb1, add_zeroF, dA, a, b]
        · by_cases hjp : j = i
          · subst hjp; simp [hpq, sub_selfF, add_zeroF]
          · have hjs : s' j = s j := hother j hjp hjq
            have hne : i ≠ j := fun h => hjp h.symm
            simp [hne, hjp, hjq, hp, hjs, hpq, add_zeroF, zero_addF]
            unfold gTerm
            rw [ofNatF_mul (a - 1) (s j), ofNatF_mul a (s j),
                mul_commF (ofNatF (a - 1) : K) (ofNatF (s j)),
                mul_commF (ofNatF a : K) (ofNatF (s j)),
                mul_assocF (ofNatF (s j)), mul_assocF (ofNatF (s j)),
                hWeight_comm (n - (a - 1)) (n - s j), hWeight_comm (n - a) (n - s j),
                ← mul_subF]
      · by_cases hiq : i = q
        · subst hiq
          by_cases hjp : j = p
          · subst hjp
            have hqp : i ≠ j := hpq.symm
            simp [hqp, hp, hq, hna1, hnb1, add_zeroF, zero_addF, dA, a, b]
            have hm1 : (b + 1) * (a - 1) = (a - 1) * (b + 1) := Nat.mul_comm _ _
            have hm2 : b * a = a * b := Nat.mul_comm _ _
            rw [hm1, hm2, hWeight_comm (n - b - 1) (n - a + 1), hWeight_comm (n - b) (n - a)]
          · by_cases hjq : j = i
            · subst hjq; simp [hpq.symm, sub_selfF, add_zeroF]
            · have hjs : s' j = s j := hother j hjp hjq
              have hne : i ≠ j := fun h => hjq h.symm
              simp [hne, hjp, hjq, hq, hjs, hpq.symm, add_zeroF, zero_addF]
              unfold gTerm
              rw [ofNatF_mul (b + 1) (s j), ofNatF_mul b (s j),
                  mul_commF (ofNatF (b + 1) : K) (ofNatF (s j)),
                  mul_commF (ofNatF b : K) (ofNatF (s j)),
                  mul_assocF (ofNatF (s j)), mul_assocF (ofNatF (s j)),
                  hWeight_comm (n - (b + 1)) (n - s j), hWeight_comm (n - b) (n - s j),
                  ← mul_subF]
        · -- i ≠ p and i ≠ q
          have his : s' i = s i := hother i hip hiq
          by_cases hjp : j = p
          · subst hjp
            simp [hip, hiq, hp, his, hpq, add_zeroF, zero_addF]
            unfold gTerm
            rw [ofNatF_mul (s i) (a - 1), ofNatF_mul (s i) a,
                mul_assocF (ofNatF (s i)), mul_assocF (ofNatF (s i)),
                hWeight_comm (n - s i) (n - (a - 1)), hWeight_comm (n - s i) (n - a),
                ← mul_subF]
          · by_cases hjq : j = q
            · subst hjq
              simp [hip, hiq, hq, his, hpq.symm, add_zeroF, zero_addF]
              unfold gTerm
              rw [ofNatF_mul (s i) (b + 1), ofNatF_mul (s i) b,
                  mul_assocF (ofNatF (s i)), mul_assocF (ofNatF (s i)),
                  hWeight_comm (n - s i) (n - (b + 1)), hWeight_comm (n - s i) (n - b),
                  ← mul_subF]
            · have hjs : s' j = s j := hother j hjp hjq
              simp [hip, hiq, hjp, hjq, his, hjs, sub_selfF, add_zeroF]
    have hsum_eq :
        sumFin (fun i : Fin k =>
          sumFin (fun j : Fin k =>
            if i ≠ j then ofNatF (s' i * s' j) * hWeight (n - s' i) (n - s' j) else F.zero) -
          sumFin (fun j : Fin k =>
            if i ≠ j then ofNatF (s i * s j) * hWeight (n - s i) (n - s j) else F.zero)) =
        sumFin (fun i : Fin k => sumFin (fun j : Fin k =>
          (if i = p ∧ j = q then dA else F.zero) +
          (if i = q ∧ j = p then dA else F.zero) +
          (if i = p ∧ (j ≠ p ∧ j ≠ q) then
              ofNatF (s j) * (gTerm n (s j) (a - 1) - gTerm n (s j) a) else F.zero) +
          (if i = q ∧ (j ≠ p ∧ j ≠ q) then
              ofNatF (s j) * (gTerm n (s j) (b + 1) - gTerm n (s j) b) else F.zero) +
          (if (i ≠ p ∧ i ≠ q) ∧ j = p then
              ofNatF (s i) * (gTerm n (s i) (a - 1) - gTerm n (s i) a) else F.zero) +
          (if (i ≠ p ∧ i ≠ q) ∧ j = q then
              ofNatF (s i) * (gTerm n (s i) (b + 1) - gTerm n (s i) b) else F.zero))) := by
      apply sumFin_congr; intro i
      rw [← sumFin_sub]
      exact sumFin_congr _ _ (fun j => hcell i j)
    rw [hsum_eq]
    simp only [sumFin_add]
    have hs1 : sumFin (fun i : Fin k => sumFin (fun j : Fin k =>
        if i = p ∧ j = q then dA else F.zero)) = dA := by
      have h1 : sumFin (fun i : Fin k => sumFin (fun j : Fin k =>
          if i = p ∧ j = q then dA else F.zero)) =
          sumFin (fun i : Fin k => if i = p then dA else F.zero) := by
        apply sumFin_congr; intro i
        by_cases h : i = p
        · subst h; simpa using sumFin_single q dA
        · simp [h, sumFin_zero]
      rw [h1, sumFin_single]
    have hs2 : sumFin (fun i : Fin k => sumFin (fun j : Fin k =>
        if i = q ∧ j = p then dA else F.zero)) = dA := by
      have h1 : sumFin (fun i : Fin k => sumFin (fun j : Fin k =>
          if i = q ∧ j = p then dA else F.zero)) =
          sumFin (fun i : Fin k => if i = q then dA else F.zero) := by
        apply sumFin_congr; intro i
        by_cases h : i = q
        · subst h; simpa using sumFin_single p dA
        · simp [h, sumFin_zero]
      rw [h1, sumFin_single]
    let S1 : K := sumFin (fun j : Fin k =>
      if j ≠ p ∧ j ≠ q then ofNatF (s j) * (gTerm n (s j) (a - 1) - gTerm n (s j) a) else F.zero)
    let S2 : K := sumFin (fun j : Fin k =>
      if j ≠ p ∧ j ≠ q then ofNatF (s j) * (gTerm n (s j) (b + 1) - gTerm n (s j) b) else F.zero)
    have hs3 : sumFin (fun i : Fin k => sumFin (fun j : Fin k =>
        if i = p ∧ (j ≠ p ∧ j ≠ q) then
          ofNatF (s j) * (gTerm n (s j) (a - 1) - gTerm n (s j) a) else F.zero)) = S1 := by
      have h1 : sumFin (fun i : Fin k => sumFin (fun j : Fin k =>
          if i = p ∧ (j ≠ p ∧ j ≠ q) then
            ofNatF (s j) * (gTerm n (s j) (a - 1) - gTerm n (s j) a) else F.zero)) =
          sumFin (fun i : Fin k => if i = p then S1 else F.zero) := by
        apply sumFin_congr; intro i
        by_cases h : i = p
        · subst h; simp [S1]
        · simp [h, sumFin_zero]
      rw [h1, sumFin_single]
    have hs4 : sumFin (fun i : Fin k => sumFin (fun j : Fin k =>
        if i = q ∧ (j ≠ p ∧ j ≠ q) then
          ofNatF (s j) * (gTerm n (s j) (b + 1) - gTerm n (s j) b) else F.zero)) = S2 := by
      have h1 : sumFin (fun i : Fin k => sumFin (fun j : Fin k =>
          if i = q ∧ (j ≠ p ∧ j ≠ q) then
            ofNatF (s j) * (gTerm n (s j) (b + 1) - gTerm n (s j) b) else F.zero)) =
          sumFin (fun i : Fin k => if i = q then S2 else F.zero) := by
        apply sumFin_congr; intro i
        by_cases h : i = q
        · subst h; simp [S2]
        · simp [h, sumFin_zero]
      rw [h1, sumFin_single]
    have hs5 : sumFin (fun i : Fin k => sumFin (fun j : Fin k =>
        if (i ≠ p ∧ i ≠ q) ∧ j = p then
          ofNatF (s i) * (gTerm n (s i) (a - 1) - gTerm n (s i) a) else F.zero)) = S1 := by
      rw [sumFin_swap]
      have hcongr : sumFin (fun j : Fin k => sumFin (fun i : Fin k =>
          if (i ≠ p ∧ i ≠ q) ∧ j = p then
            ofNatF (s i) * (gTerm n (s i) (a - 1) - gTerm n (s i) a) else F.zero)) =
          sumFin (fun j : Fin k => sumFin (fun i : Fin k =>
          if j = p ∧ (i ≠ p ∧ i ≠ q) then
            ofNatF (s i) * (gTerm n (s i) (a - 1) - gTerm n (s i) a) else F.zero)) := by
        apply sumFin_congr; intro j; apply sumFin_congr; intro i
        by_cases h1 : j = p <;> by_cases h2 : i ≠ p ∧ i ≠ q <;> simp [h1, h2]
      rw [hcongr]; exact hs3
    have hs6 : sumFin (fun i : Fin k => sumFin (fun j : Fin k =>
        if (i ≠ p ∧ i ≠ q) ∧ j = q then
          ofNatF (s i) * (gTerm n (s i) (b + 1) - gTerm n (s i) b) else F.zero)) = S2 := by
      rw [sumFin_swap]
      have hcongr : sumFin (fun j : Fin k => sumFin (fun i : Fin k =>
          if (i ≠ p ∧ i ≠ q) ∧ j = q then
            ofNatF (s i) * (gTerm n (s i) (b + 1) - gTerm n (s i) b) else F.zero)) =
          sumFin (fun j : Fin k => sumFin (fun i : Fin k =>
          if j = q ∧ (i ≠ p ∧ i ≠ q) then
            ofNatF (s i) * (gTerm n (s i) (b + 1) - gTerm n (s i) b) else F.zero)) := by
        apply sumFin_congr; intro j; apply sumFin_congr; intro i
        by_cases h1 : j = q <;> by_cases h2 : i ≠ p ∧ i ≠ q <;> simp [h1, h2]
      rw [hcongr]; exact hs4
    rw [hs1, hs2, hs3, hs4, hs5, hs6]
    have hS12 : S1 + S2 = -dB := by
      dsimp only [S1, S2, dB, lossTerm]
      rw [← sumFin_add]
      have hneg : -sumFin (fun i : Fin k =>
          if i ≠ p ∧ i ≠ q then
            ofNatF (s i) * ((gTerm n (s i) a - gTerm n (s i) (a - 1)) -
                            (gTerm n (s i) (b + 1) - gTerm n (s i) b))
          else F.zero) =
          sumFin (fun i : Fin k =>
          -(if i ≠ p ∧ i ≠ q then
            ofNatF (s i) * ((gTerm n (s i) a - gTerm n (s i) (a - 1)) -
                            (gTerm n (s i) (b + 1) - gTerm n (s i) b))
          else F.zero)) := by
        let g : Fin k → K := fun i =>
          if i ≠ p ∧ i ≠ q then
            ofNatF (s i) * ((gTerm n (s i) a - gTerm n (s i) (a - 1)) -
                            (gTerm n (s i) (b + 1) - gTerm n (s i) b))
          else F.zero
        change -(sumFin g) = sumFin (fun i => -g i)
        calc -(sumFin g)
            = -(F.one * sumFin g) := by rw [one_mulF]
          _ = (-F.one) * sumFin g := (neg_mulF F.one (sumFin g)).symm
          _ = sumFin (fun i => (-F.one) * g i) := (sumFin_mul_left (-F.one) g).symm
          _ = sumFin (fun i => -g i) := sumFin_congr _ _ (fun i => by rw [neg_mulF, one_mulF])
      rw [hneg]
      apply sumFin_congr; intro i
      by_cases hi : i ≠ p ∧ i ≠ q
      · simp [hi]
        rw [← left_distribF, ← mul_negF]
        congr 1
        generalize (gTerm n (s i) a : K) = ga
        generalize (gTerm n (s i) (a - 1) : K) = ga1
        generalize (gTerm n (s i) (b + 1) : K) = gb1
        generalize (gTerm n (s i) b : K) = gb
        rw [neg_subF, sub_eq_add_negF (gb1 - gb), neg_subF, add_commF (gb1 - gb)]
      · simp [hi, add_zeroF, neg_zeroF]
    have h2 : (ofNatF 2 : K) = F.one + F.one := by
      change (F.zero + F.one) + F.one = F.one + F.one; rw [zero_addF]
    rw [h2, right_distribF, one_mulF]
    have hrearr : ((((dA + dA) + S1) + S2) + S1) + S2 = (dA + (S1 + S2)) + (dA + (S1 + S2)) := by
      calc ((((dA + dA) + S1) + S2) + S1) + S2
          = (((dA + dA) + (S1 + S2)) + S1) + S2 := by rw [add_assocF (dA + dA) S1 S2]
        _ = ((dA + dA) + (S1 + S2)) + (S1 + S2) := by rw [add_assocF _ S1 S2]
        _ = (dA + (dA + (S1 + S2))) + (S1 + S2) := by rw [add_assocF dA dA (S1 + S2)]
        _ = (dA + ((S1 + S2) + dA)) + (S1 + S2) := by rw [add_commF dA (S1 + S2)]
        _ = ((dA + (S1 + S2)) + dA) + (S1 + S2) := by rw [← add_assocF dA (S1 + S2) dA]
        _ = (dA + (S1 + S2)) + (dA + (S1 + S2)) := by rw [add_assocF (dA + (S1 + S2)) dA (S1 + S2)]
    rw [hrearr, hS12, ← sub_eq_add_negF]
  rw [hdiff]
  apply mul_posF h2pos
  rw [sub_posF]
  let bound : K := ofNatF (a - b - 1) * F.sqrt (ofNatF n) / (ofNatF 2 * F.sqrt (ofNatF 2))
  have hdA_gt : bound < dA := deltaA_gt (K := K) hb hab hsum_ab
  have hbound_nn : F.zero ≤ bound :=
    div_nonnegF (mul_nonnegF (ofNatF_nonneg _) (sqrt_nonnegF (ofNatF_nonneg n)))
      (mul_posF h2pos (sqrt_posF h2pos))
  -- Compute R = n - a - b = ∑_{i ≠ p, q} s i
  let R : Nat := n - a - b
  have hR_sum : sumFinNat (fun i : Fin k => if i ≠ p ∧ i ≠ q then s i else 0) = R := by
    have hsplit : sumFinNat (fun i : Fin k => if i ≠ p ∧ i ≠ q then s i else 0) + a + b = n := by
      have h1 : sumFinNat (fun i : Fin k =>
          (if i ≠ p ∧ i ≠ q then s i else 0) + (if i = p then a else 0) + (if i = q then b else 0)) =
          sumFinNat s := by
        apply sumFinNat_congr; intro i
        by_cases hip : i = p
        · subst hip; simp [hpq, a]
        · by_cases hiq : i = q
          · subst hiq; simp [hip, b]
          · simp [hip, hiq]
      simp only [sumFinNat_add, sumFinNat_single] at h1
      omega
    omega
  have hdB_le : dB ≤ bound := by
    by_cases hR0 : R = 0
    · have hall0 : ∀ i : Fin k, i ≠ p ∧ i ≠ q → s i = 0 := by
        intro i hi
        have h0 := (sumFinNat_eq_zero_iff _).1 (by omega : sumFinNat (fun i : Fin k => if i ≠ p ∧ i ≠ q then s i else 0) = 0) i
        simp [hi] at h0; exact h0
      have hdB0 : dB = F.zero := by
        calc dB = sumFin (fun _ : Fin k => (F.zero : K)) := by
                apply sumFin_congr; intro i
                dsimp only [lossTerm]
                by_cases hi : i ≠ p ∧ i ≠ q
                · simp [hi, hall0 i hi, ofNatF_zero, zero_mulF]
                · simp [hi]
          _ = F.zero := sumFin_zero
      rw [hdB0]; exact hbound_nn
    · have hR_pos : 1 ≤ R := by omega
      have hR_posF : F.zero < (ofNatF R : K) := ofNatF_pos hR_pos
      have hterm_le : ∀ i : Fin k,
          lossTerm i ≤ (ofNatF (if i ≠ p ∧ i ≠ q then s i else 0) / ofNatF R) * bound := by
        intro i
        dsimp only [lossTerm]
        by_cases hi : i ≠ p ∧ i ≠ q
        · simp [hi]
          by_cases hci : s i = 0
          · rw [hci, ofNatF_zero, zero_mulF, zero_divF, zero_mulF]; exact le_reflF _
          · have hc1 : 1 ≤ s i := by omega
            have hcR : s i ≤ R := by
              have hge := sumFinNat_ge_single (fun j : Fin k => if j ≠ p ∧ j ≠ q then s j else 0) i
              rw [hR_sum] at hge
              simp [hi] at hge
              exact hge
            have hsingle := deltaB_single_le (K := K) (n := n) (a := a) (b := b) (c := s i)
              hb hab hc1 hcR (by omega)
            have hmul := mul_le_mul_of_nonneg_leftF hsingle (ofNatF_nonneg (s i))
            -- ofNatF (s i) * (ofNatF R * D) ≤ ofNatF (s i) * bound
            rw [← mul_assocF, mul_commF (ofNatF (s i) : K) (ofNatF R), mul_assocF] at hmul
            have hdiv := div_le_div_of_nonneg_rightF hmul hR_posF
            rw [mul_commF (ofNatF R : K), mul_div_cancelF (ne_of_gtF hR_posF),
                mul_commF (ofNatF (s i) : K) bound, ← mul_div_assocF,
                mul_commF bound (ofNatF (s i) / ofNatF R)] at hdiv
            exact hdiv
        · simp [hi, ofNatF_zero, zero_divF, zero_mulF]
          exact le_reflF _
      have hsum_le := sumFin_le _ _ hterm_le
      rw [sumFin_mul_right] at hsum_le
      have hsum_div : sumFin (fun i : Fin k =>
          (ofNatF (if i ≠ p ∧ i ≠ q then s i else 0) : K) / ofNatF R) = F.one := by
        have hrew : sumFin (fun i : Fin k =>
            (ofNatF (if i ≠ p ∧ i ≠ q then s i else 0) : K) / ofNatF R) =
            sumFin (fun i : Fin k => (ofNatF (if i ≠ p ∧ i ≠ q then s i else 0) : K)) / ofNatF R := by
          simp only [div_eq_mul_invF, sumFin_mul_right]
        rw [hrew, sumFin_ofNat_eq, hR_sum, div_eq_mul_invF, mul_inv_cancelF _ (ne_of_gtF hR_posF)]
      rw [hsum_div, one_mulF] at hsum_le
      exact hsum_le
  exact lt_of_le_of_ltF hdB_le hdA_gt

/-- One balancing step on a complete `k`-partite graph (`n ≥ 3`):
    whenever two color classes differ by at least `2`, moving one vertex from the larger
    class to the smaller strictly increases `ASO` and strictly decreases `balancePotential`. -/
theorem aso_completePartite_balance_step {n k : Nat} (hn : 3 ≤ n)
    (col : Fin n → Fin k) {p q : Fin k} (hab : partSize col q + 2 ≤ partSize col p) :
    ∃ col' : Fin n → Fin k,
      (ASO (completePartite col) : K) < ASO (completePartite col') ∧
      balancePotential (partSize col') < balancePotential (partSize col) := by
  have hpq : p ≠ q := by intro heq; subst heq; omega
  have hp_pos : 0 < partSize col p := by omega
  obtain ⟨v, hv_dec⟩ := (countFin_pos_iff (fun u : Fin n => decide (col u = p))).1 hp_pos
  have hv : col v = p := of_decide_eq_true hv_dec
  let col' : Fin n → Fin k := fun u => if u = v then q else col u
  have ⟨hp', hq', hother'⟩ := balanceColoring_props col hpq hv
  have hpot : balancePotential (partSize col') < balancePotential (partSize col) :=
    balancePotential_lt (partSize col) (partSize col') hpq hab hp' hq' hother'
  refine ⟨col', ?_, hpot⟩
  by_cases hb0 : partSize col q = 0
  · -- Empty target part `b = 0`: `completePartite col` is a strict subgraph of `completePartite col'`
    have hno_q : ∀ u : Fin n, col u ≠ q := by
      intro u heq
      have hall := (countFin_eq_zero_iff (fun u : Fin n => decide (col u = q))).1 hb0 u
      simp [heq] at hall
    have hsub : Subgraph (completePartite col) (completePartite col') := by
      intro x y hxy
      simp only [completePartite, decide_eq_true_eq] at hxy ⊢
      by_cases hxv : x = v
      · subst hxv
        by_cases hyv : y = x
        · subst hyv; exact absurd rfl hxy
        · simp only [col', ↓reduceIte, hyv]
          exact (hno_q y).symm
      · by_cases hyv : y = v
        · subst hyv
          simp only [col', hxv, ↓reduceIte]
          exact hno_q x
        · simp only [col', hxv, hyv, ↓reduceIte]
          exact hxy
    -- Pick a second vertex w ≠ v in part p (exists since partSize col p ≥ 2)
    have hex_w : ∃ w : Fin n, w ≠ v ∧ col w = p := by
      have hcnt' : 0 < countFin (fun u : Fin n => if u = v then false else decide (col u = p)) := by
        have hdrop := countFin_update_false (fun u : Fin n => decide (col u = p)) v hv_dec
        have hp2 : 2 ≤ partSize col p := by omega
        unfold partSize at hp2
        omega
      obtain ⟨w, hw⟩ := (countFin_pos_iff _).1 hcnt'
      by_cases hwv : w = v
      · subst hwv; simp at hw
      · simp only [hwv, ↓reduceIte, decide_eq_true_eq] at hw
        exact ⟨w, hwv, hw⟩
    rcases hex_w with ⟨w, hwv, hwp⟩
    have hne : completePartite col ≠ completePartite col' := by
      intro heq
      have hadj : (completePartite col).adj v w = (completePartite col').adj v w :=
        congrArg (fun G => G.adj v w) heq
      simp only [completePartite, col', hv, hwp, hwv, ↓reduceIte, ne_eq, not_true_eq_false,
                 decide_false, hpq.symm, not_false_eq_true, decide_true] at hadj
      cases hadj
    by_cases hedge : (completePartite col).HasEdge
    · exact aso_lt_completePartite_of_proper_subgraph col' (completePartite col)
        (completePartite_noIsolatedEdge hn col) hedge hsub hne
    · rw [aso_eq_zero_of_no_edge (completePartite col) hedge]
      have hedge' : (completePartite col').HasEdge :=
        ⟨v, w, by simp [completePartite, col', hwv, hwp, hpq.symm]⟩
      exact aso_pos_of_hasEdge (completePartite col') (completePartite_noIsolatedEdge hn col') hedge'
  · -- Positive target part `b ≥ 1`: apply `partiteASO_balance_lt`
    rw [ASO_completePartite, ASO_completePartite]
    exact partiteASO_balance_lt n (partSize col) (partSize col') (sumFinNat_partSize col)
      hpq (by omega) hab hp' hq' hother'

/-- The corrected exact closed-form formula for `ASO(T_n(k))` in terms of `q = n / k`
    and `r = n % k`:
    ```
    r(k-r)(q+1)q · √(((n-q-1)² + (n-q)²) / (2n - 2q - 3))
      + C(r, 2)(q+1)² · (n - q - 1) / √(n - q - 2)
      + C(k-r, 2)q²   · (n - q)     / √(n - q - 1)
    ```
    (Note: Xu–Das–Bera's original Conjecture 4.1 displayed `n - 2` instead of
    `2n - 2q - 3` in the first denominator and omitted the square root on
    `n - q - 1` in the third term.) -/
def turanASOFormula (n k : Nat) : K :=
  let q := n / k
  let r := n % k
  ofNatF (r * (k - r) * (q + 1) * q) *
    F.sqrt (ofNatF ((n - (q + 1)) * (n - (q + 1)) + (n - q) * (n - q)) /
            ofNatF (2 * n - 2 * q - 3)) +
  ofNatF (choose2 r * (q + 1) * (q + 1)) *
    (ofNatF (n - (q + 1)) / F.sqrt (ofNatF (n - (q + 1) - 1))) +
  ofNatF (choose2 (k - r) * q * q) *
    (ofNatF (n - q) / F.sqrt (ofNatF (n - q - 1)))

/-- Exact closed-form evaluation of `ASO(T)` for any `k`-partite Turán graph `T` of order `n`. -/
theorem turan_aso_formula {n k : Nat} (hn : 3 ≤ n) (hk : 2 ≤ k) {T : SimpleGraph n}
    (hT : IsTuranGraph k T) :
    (ASO T : K) = turanASOFormula n k := by
  rcases hT with ⟨col, rfl, hbal⟩
  rw [ASO_completePartite]
  let s := partSize col
  let q := n / k
  let r := n % k
  have hk0 : 0 < k := by omega
  have hdiv : k * q + r = n := Nat.div_add_mod n k
  have hmod_lt : r < k := Nat.mod_lt n hk0
  have ⟨hvals, hcnt_hi, hcnt_lo⟩ := balanced_partSize_spec hk0 n s (sumFinNat_partSize col) hbal
  let isHi : Fin k → Bool := fun i => decide (s i = q + 1)
  have hisHi_false : ∀ i : Fin k, isHi i = false → s i = q := by
    intro i hf
    rcases hvals i with h0 | h1
    · exact h0
    · exfalso
      have htrue : isHi i = true := decide_eq_true h1
      rw [htrue] at hf; cases hf
  have hcnt_not_hi : countFin (fun i : Fin k => !isHi i) = k - r := by
    have hcomp := countFin_add_compl isHi
    rw [hcnt_hi] at hcomp; omega
  -- Evaluate twoPartiteASO n s by splitting into 4 cases of (isHi i, isHi j)
  let cHL : K := ofNatF ((q + 1) * q) * hWeight (n - (q + 1)) (n - q)
  let cHH : K := ofNatF ((q + 1) * (q + 1)) * hWeight (n - (q + 1)) (n - (q + 1))
  let cLL : K := ofNatF (q * q) * hWeight (n - q) (n - q)
  have htwo : (twoPartiteASO n s : K) =
      ofNatF (2 * (r * (k - r))) * cHL +
      ofNatF (2 * choose2 r) * cHH +
      ofNatF (2 * choose2 (k - r)) * cLL := by
    unfold twoPartiteASO
    have hcell : ∀ i j : Fin k,
        (if i ≠ j then ofNatF (s i * s j) * hWeight (n - s i) (n - s j) else F.zero) =
        (if isHi i && !isHi j then cHL else F.zero) +
        (if !isHi i && isHi j then cHL else F.zero) +
        (if isHi i && isHi j && decide (i ≠ j) then cHH else F.zero) +
        (if !isHi i && !isHi j && decide (i ≠ j) then cLL else F.zero) := by
      intro i j
      cases hi : isHi i <;> cases hj : isHi j
      · have hsi : s i = q := hisHi_false i hi
        have hsj : s j = q := hisHi_false j hj
        by_cases hij : i ≠ j
        · simp [hij, hsi, hsj, add_zeroF, zero_addF, cLL]
        · simp [hij, add_zeroF]
      · have hsi : s i = q := hisHi_false i hi
        have hsj : s j = q + 1 := of_decide_eq_true hj
        have hij : i ≠ j := by intro h; subst h; rw [hi] at hj; cases hj
        simp [hij, hsi, hsj, add_zeroF, zero_addF, cHL]
        rw [Nat.mul_comm q (q + 1), hWeight_comm (n - q) (n - (q + 1))]
      · have hsi : s i = q + 1 := of_decide_eq_true hi
        have hsj : s j = q := hisHi_false j hj
        have hij : i ≠ j := by intro h; subst h; rw [hi] at hj; cases hj
        simp [hij, hsi, hsj, add_zeroF, cHL]
      · have hsi : s i = q + 1 := of_decide_eq_true hi
        have hsj : s j = q + 1 := of_decide_eq_true hj
        by_cases hij : i ≠ j
        · simp [hij, hsi, hsj, add_zeroF, zero_addF, cHH]
        · simp [hij, add_zeroF]
    have hrew : sumFin (fun i : Fin k => sumFin (fun j : Fin k =>
        if i ≠ j then ofNatF (s i * s j) * hWeight (n - s i) (n - s j) else F.zero)) =
        sumFin (fun i : Fin k => sumFin (fun j : Fin k =>
          (if isHi i && !isHi j then cHL else F.zero) +
          (if !isHi i && isHi j then cHL else F.zero) +
          (if isHi i && isHi j && decide (i ≠ j) then cHH else F.zero) +
          (if !isHi i && !isHi j && decide (i ≠ j) then cLL else F.zero))) := by
      apply sumFin_congr; intro i; exact sumFin_congr _ _ (fun j => hcell i j)
    rw [hrew]
    simp only [sumFin_add]
    have hsum_HL1 : sumFin (fun i : Fin k => sumFin (fun j : Fin k =>
        if isHi i && !isHi j then cHL else F.zero)) = ofNatF (r * (k - r)) * cHL := by
      have h1 : ∀ i : Fin k, sumFin (fun j : Fin k =>
          if isHi i && !isHi j then cHL else F.zero) =
          if isHi i then ofNatF (k - r) * cHL else F.zero := by
        intro i; cases hi : isHi i
        · simp [sumFin_zero]
        · simp only [Bool.true_and, ↓reduceIte]
          rw [sumFin_const_bool (fun j => !isHi j) cHL, hcnt_not_hi]
      rw [sumFin_congr _ _ h1, sumFin_const_bool isHi _, hcnt_hi, ← mul_assocF, ← ofNatF_mul]
    have hsum_HL2 : sumFin (fun i : Fin k => sumFin (fun j : Fin k =>
        if !isHi i && isHi j then cHL else F.zero)) = ofNatF (r * (k - r)) * cHL := by
      rw [sumFin_swap]
      have h1 : sumFin (fun j : Fin k => sumFin (fun i : Fin k =>
          if !isHi i && isHi j then cHL else F.zero)) =
          sumFin (fun j : Fin k => sumFin (fun i : Fin k =>
          if isHi j && !isHi i then cHL else F.zero)) := by
        apply sumFin_congr; intro j; apply sumFin_congr; intro i
        rw [Bool.and_comm]
      rw [h1]; exact hsum_HL1
    have hsum_pair : ∀ (p : Fin k → Bool) (c : K),
        sumFin (fun i : Fin k => sumFin (fun j : Fin k =>
          if p i && p j && decide (i ≠ j) then c else F.zero)) =
        ofNatF (2 * choose2 (countFin p)) * c := by
      intro p c
      have h1 : ∀ i : Fin k, sumFin (fun j : Fin k =>
          if p i && p j && decide (i ≠ j) then c else F.zero) =
          if p i then ofNatF (countFin p - 1) * c else F.zero := by
        intro i; cases hpi : p i
        · simp [sumFin_zero]
        · simp only [Bool.true_and, ↓reduceIte]
          have h2 : sumFin (fun j : Fin k => if p j && decide (i ≠ j) then c else F.zero) =
              sumFin (fun j : Fin k => if (if j = i then false else p j) then c else F.zero) := by
            apply sumFin_congr; intro j
            by_cases hji : j = i
            · subst hji; simp
            · have hij : i ≠ j := fun h => hji h.symm
              simp [hji, hij]
          have hdrop := countFin_update_false p i hpi
          have hsub : countFin (fun j : Fin k => if j = i then false else p j) = countFin p - 1 := by omega
          rw [h2, sumFin_const_bool, hsub]
      rw [sumFin_congr _ _ h1, sumFin_const_bool p _, ← mul_assocF, ← ofNatF_mul, two_mul_choose2]
    rw [hsum_HL1, hsum_HL2, hsum_pair isHi cHH, hcnt_hi,
        hsum_pair (fun i => !isHi i) cLL, hcnt_not_hi]
    have h2hl : ofNatF (r * (k - r)) * cHL + ofNatF (r * (k - r)) * cHL =
        ofNatF (2 * (r * (k - r))) * cHL := by
      rw [← right_distribF, ← ofNatF_add]
      have : r * (k - r) + r * (k - r) = 2 * (r * (k - r)) := by omega
      rw [this]
    rw [h2hl]
  -- Divide by 2 and simplify each of the 3 terms
  unfold partiteASO turanASOFormula
  rw [htwo]
  have h2pos : F.zero < (ofNatF 2 : K) := ofNatF_pos (by omega)
  have hdiv2 : ∀ x y z : K,
      (ofNatF 2 * x + ofNatF 2 * y + ofNatF 2 * z) / ofNatF 2 = x + y + z := by
    intro x y z
    rw [← left_distribF, ← left_distribF, mul_commF (ofNatF 2 : K),
        mul_div_cancelF (ne_of_gtF h2pos)]
  simp only [ofNatF_mul 2, mul_assocF (ofNatF 2 : K)]
  rw [hdiv2]
  -- Match each of the 3 terms
  have ht1 : ofNatF (r * (k - r)) * cHL =
      ofNatF (r * (k - r) * (q + 1) * q) *
        F.sqrt (ofNatF ((n - (q + 1)) * (n - (q + 1)) + (n - q) * (n - q)) /
                ofNatF (2 * n - 2 * q - 3)) := by
    dsimp only [cHL]
    rw [← mul_assocF, ← ofNatF_mul, ← Nat.mul_assoc (r * (k - r)) (q + 1) q]
    by_cases hz : r * (k - r) * (q + 1) * q = 0
    · rw [hz, ofNatF_zero, zero_mulF, zero_mulF]
    · have hr1 : 1 ≤ r := by
        cases hr0 : r with
        | zero => simp [hr0] at hz
        | succ _ => omega
      have hkr1 : 1 ≤ k - r := by
        cases hkr0 : k - r with
        | zero => simp [hkr0] at hz
        | succ _ => omega
      have hq1 : 1 ≤ q := by
        cases hq0 : q with
        | zero => simp [hq0] at hz
        | succ _ => omega
      have hn_ge : 2 * q + 1 ≤ n := by
        have : 2 * q ≤ k * q := Nat.mul_le_mul_right q hk
        omega
      have hsum3 : 3 ≤ (n - (q + 1)) + (n - q) := by omega
      have hden : (n - (q + 1)) + (n - q) - 2 = 2 * n - 2 * q - 3 := by omega
      rw [hWeight_eq hsum3, hden]
  have ht2 : ofNatF (choose2 r) * cHH =
      ofNatF (choose2 r * (q + 1) * (q + 1)) *
        (ofNatF (n - (q + 1)) / F.sqrt (ofNatF (n - (q + 1) - 1))) := by
    dsimp only [cHH]
    rw [← mul_assocF, ← ofNatF_mul, ← Nat.mul_assoc (choose2 r) (q + 1) (q + 1)]
    by_cases hz : choose2 r = 0
    · rw [hz, Nat.zero_mul, Nat.zero_mul, ofNatF_zero, zero_mulF, zero_mulF]
    · have hr2 : 2 ≤ r := by
        apply Classical.byContradiction; intro h
        have hlt : r ≤ 1 := by omega
        have hcz : choose2 r = 0 := by
          unfold choose2
          have h0 : r - 1 = 0 := by omega
          rw [h0, Nat.mul_zero]
        exact hz hcz
      have hd2 : 2 ≤ n - (q + 1) := by
        by_cases hq0 : q = 0
        · omega
        · have : 2 * q ≤ k * q := Nat.mul_le_mul_right q hk
          omega
      rw [hWeight_diag hd2]
  have ht3 : ofNatF (choose2 (k - r)) * cLL =
      ofNatF (choose2 (k - r) * q * q) *
        (ofNatF (n - q) / F.sqrt (ofNatF (n - q - 1))) := by
    dsimp only [cLL]
    rw [← mul_assocF, ← ofNatF_mul, ← Nat.mul_assoc (choose2 (k - r)) q q]
    by_cases hz : choose2 (k - r) * q * q = 0
    · rw [hz, ofNatF_zero, zero_mulF, zero_mulF]
    · have hkr2 : 2 ≤ k - r := by
        apply Classical.byContradiction; intro h
        have hlt : k - r ≤ 1 := by omega
        have hcz : choose2 (k - r) = 0 := by
          unfold choose2
          have h0 : k - r - 1 = 0 := by omega
          rw [h0, Nat.mul_zero]
        simp [hcz] at hz
      have hq1 : 1 ≤ q := by
        cases hq0 : q with
        | zero => simp [hq0] at hz
        | succ _ => omega
      have hd2 : 2 ≤ n - q := by
        by_cases hk2 : k = 2
        · have hr0 : r = 0 := by omega
          have : n = 2 * q := by rw [hk2, hr0] at hdiv; omega
          omega
        · have hk3 : 3 ≤ k := by omega
          have : 3 * q ≤ k * q := Nat.mul_le_mul_right q hk3
          omega
      rw [hWeight_diag hd2]
  rw [ht1, ht2, ht3]

/-- Every complete `k`-partite graph on `n ≥ 3` vertices (`k ≥ 2`) satisfies
    `ASO(completePartite col) ≤ turanASOFormula n k`, with strict inequality unless
    `partSize col` is balanced. -/
theorem aso_completePartite_le_turan {n k : Nat} (hn : 3 ≤ n) (hk : 2 ≤ k)
    (col : Fin n → Fin k) :
    (ASO (completePartite col) : K) ≤ turanASOFormula n k ∧
    (¬ IsBalanced (partSize col) → (ASO (completePartite col) : K) < turanASOFormula n k) := by
  have hind : ∀ p : Nat, ∀ col : Fin n → Fin k,
      balancePotential (partSize col) = p →
      (ASO (completePartite col) : K) ≤ turanASOFormula n k ∧
      (¬ IsBalanced (partSize col) → (ASO (completePartite col) : K) < turanASOFormula n k) := by
    intro p
    induction p using Nat.strongRecOn with
    | ind p ih =>
      intro col hp
      by_cases hbal : IsBalanced (partSize col)
      · have heq : (ASO (completePartite col) : K) = turanASOFormula n k :=
          turan_aso_formula hn hk ⟨col, rfl, hbal⟩
        exact ⟨by rw [heq]; exact le_reflF _, fun h => absurd hbal h⟩
      · obtain ⟨aIdx, bIdx, hab⟩ := exists_unbalanced_pair hbal
        obtain ⟨col', hlt, hpot⟩ := aso_completePartite_balance_step (K := K) hn col hab
        rw [hp] at hpot
        have ⟨hle', _⟩ := ih (balancePotential (partSize col')) hpot col' rfl
        have hstrict : (ASO (completePartite col) : K) < turanASOFormula n k :=
          lt_of_lt_of_leF hlt hle'
        exact ⟨le_of_ltF hstrict, fun _ => hstrict⟩
  exact hind (balancePotential (partSize col)) col rfl

/-- **Main Theorem (Xu–Das–Bera Conjecture 4.1, arXiv:2606.26509):**
    For every `n ≥ 3`, `k ≥ 2`, every `k`-partite simple graph `G` of order `n`
    containing no isolated edge, and every `k`-partite Turán graph `T` of order `n`:
      1. `ASO(G) ≤ ASO(T)`, and
      2. `ASO(G) = ASO(T) ↔ IsTuranGraph k G`. -/
theorem xu_das_bera_conjecture_4_1 {n k : Nat} (hn : 3 ≤ n) (hk : 2 ≤ k)
    (G : SimpleGraph n) (hNoIso : G.NoIsolatedEdge) (hKPart : IsKPartite k G)
    (T : SimpleGraph n) (hT : IsTuranGraph k T) :
    (ASO G : K) ≤ ASO T ∧ ((ASO G : K) = ASO T ↔ IsTuranGraph k G) := by
  have hT_eq : (ASO T : K) = turanASOFormula n k := turan_aso_formula hn hk hT
  have hT_pos : F.zero < (ASO T : K) := by
    rcases hT with ⟨colT, rfl, hbalT⟩
    exact aso_pos_of_hasEdge (completePartite colT)
      (completePartite_noIsolatedEdge hn colT) (turan_hasEdge hn hk ⟨colT, rfl, hbalT⟩)
  rcases hKPart with ⟨col, hproper⟩
  let H := completePartite col
  have hsub : Subgraph G H := by
    intro u v huv
    simp only [H, completePartite, decide_eq_true_eq]
    exact hproper u v huv
  have ⟨hH_le, hH_strict⟩ := aso_completePartite_le_turan (K := K) hn hk col
  rw [← hT_eq] at hH_le hH_strict
  have hle : (ASO G : K) ≤ ASO T := by
    by_cases hedge : G.HasEdge
    · by_cases heq : G = H
      · rw [heq]; exact hH_le
      · exact le_of_ltF (lt_of_lt_of_leF
          (aso_lt_completePartite_of_proper_subgraph col G hNoIso hedge hsub heq) hH_le)
    · rw [aso_eq_zero_of_no_edge G hedge]
      exact le_of_ltF hT_pos
  refine ⟨hle, ⟨?_, ?_⟩⟩
  · intro hEq
    by_cases hedge : G.HasEdge
    · by_cases heq : G = H
      · by_cases hbal : IsBalanced (partSize col)
        · exact ⟨col, heq, hbal⟩
        · have hlt := hH_strict hbal
          change (ASO H : K) < ASO T at hlt
          rw [← heq, hEq] at hlt
          exact absurd hlt (lt_irreflF _)
      · have hlt := lt_of_lt_of_leF
          (aso_lt_completePartite_of_proper_subgraph col G hNoIso hedge hsub heq) hH_le
        rw [hEq] at hlt
        exact absurd hlt (lt_irreflF _)
    · rw [aso_eq_zero_of_no_edge G hedge] at hEq
      exact absurd hEq (ne_of_ltF hT_pos)
  · intro hG_turan
    rw [turan_aso_formula hn hk hG_turan, hT_eq]

/-- Explicit closed-form corollary of Conjecture 4.1 comparing `ASO(G)` directly against
    `turanASOFormula n k`. -/
theorem xu_das_bera_conjecture_4_1_explicit {n k : Nat} (hn : 3 ≤ n) (hk : 2 ≤ k)
    (G : SimpleGraph n) (hNoIso : G.NoIsolatedEdge) (hKPart : IsKPartite k G) :
    (ASO G : K) ≤ turanASOFormula n k ∧
    ((ASO G : K) = turanASOFormula n k ↔ IsTuranGraph k G) := by
  have hk0 : 0 < k := by omega
  have hT := turanGraph_isTuran n k hk0
  have hform := turan_aso_formula (K := K) hn hk hT
  rw [← hform]
  exact xu_das_bera_conjecture_4_1 hn hk G hNoIso hKPart (turanGraph n k hk0) hT

end MainTheorem

end ASOTuran


