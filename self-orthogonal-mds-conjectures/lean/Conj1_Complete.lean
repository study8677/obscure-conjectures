/-!
# Verified Algebraic Components and Concrete Disproofs for Conjecture 1
(Even `q ≥ 4`, `[q+2, 3]_q` Euclidean Self-Orthogonal MDS Codes)

Pure standalone Lean 4 (`v4.36.0`), zero Mathlib, zero `sorry`, zero `native_decide`.

This file provides a **partial formalization** supporting the classification in `PROOF.md`
for Conjecture 1 of Shu Liu, *"On Self-orthogonal MDS Codes"* (`arXiv:2611.30048v1`).
Specifically, it proves the following core algebraic results and concrete disproofs
directly in Lean 4 (while the full projective frame normalization for `q = 4, 8`,
connecting the finite Boolean checkers to arbitrary `[q+2, 3]_q` MDS matrices, and
constructing `TranslationHyperovalField` instances for every `m ≥ 5, m ≠ 6` are
carried out in `PROOF.md`):

1. **General Separating-Quadratic Obstruction (`regular_hyperoval_not_self_orthogonal`):**
   Over ANY field of characteristic 2, if a `3 × n` matrix `G` satisfies `G G^T = 0`,
   then every quadratic form `Q(X,Y,Z)` satisfies `∑_j Q(col_j) = 0`. Hence no scaling
   of a point set admitting a quadratic vanishing on `n - 1` points and nonzero on the
   remaining point can be Euclidean self-orthogonal.
2. **Concrete Disproof at `q = 16` (`conj1_disproof_q16`, minimal counterexample):**
   Explicit `3 × 18` generator matrix `G16` over `F_16 = F_2[x]/(x^4 + x + 1)`
   satisfying `G16 G16^T = 0` and all `C(18, 3) = 816` maximal minors nonzero.
3. **Concrete Disproof at `q = 64` (`conj1_disproof_q64`, exception `m = 6` to the
   translation-family construction):**
   Explicit `3 × 66` generator matrix `G64` over `F_64 = F_2[x]/(x^6 + x + 1)`
   satisfying `G64 G64^T = 0` and all `C(66, 3) = 45,760` maximal minors nonzero
   (via the formal slope-surjectivity-to-determinant proof `G64_mds`).
4. **Conditional Algebraic Proof of the Infinite Family (`exists_coprime_exp`,
   `thCol_mds`, `thCol_self_orthogonal`):**
   - `exists_coprime_exp`: every `m ≥ 5, m ≠ 6` admits `2 ≤ k ≤ m - 2` with `gcd(k, m) = 1`.
   - `thCol_mds` & `thCol_self_orthogonal`: given any `TranslationHyperovalField`
     instance (packaging `F_{2^m}`, Frobenius power `r = 2^k`, trace-1 `β`, and finite-field
     power sums), the explicit translation-hyperoval generator matrix `G` is both MDS
     and Euclidean self-orthogonal.
5. **Finite Separating-Quadratic Certificates for `q = 4` and `q = 8`
   (`q4_all_normalized_hyperovals_regular`, `q8_all_normalized_hyperovals_regular`):**
   Closed kernel computations verifying that every hyperoval among the enumerated
   `2! = 2` (for `q = 4`) and `6! = 720` (for `q = 8`) normalized bijections admits a
   separating quadratic vanishing on all but one point.
-/

namespace SelfOrthogonalMDS

/-! ## 1. Abstract Characteristic-2 Field & Regular Hyperoval Obstruction -/

class Char2Field (F : Type) [DecidableEq F] where
  zero : F
  one : F
  add : F → F → F
  mul : F → F → F
  inv : F → F
  add_comm : ∀ a b : F, add a b = add b a
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  zero_add : ∀ a : F, add zero a = a
  add_self : ∀ a : F, add a a = zero
  mul_comm : ∀ a b : F, mul a b = mul b a
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv : ∀ a : F, a ≠ zero → mul a (inv a) = one

section Char2Algebra

open Char2Field

variable {F : Type} [DecidableEq F] [Char2Field F]

def cPow (a : F) : Nat → F
  | 0 => one
  | n + 1 => mul (cPow a n) a

def cSum (l : List F) : F :=
  l.foldr add zero

def cSumFin {n : Nat} (g : Fin n → F) : F :=
  cSum ((List.finRange n).map g)

/-- Determinant of a 3×3 matrix with columns `c1, c2, c3 : Fin 3 → F` in characteristic 2. -/
def det3 (c1 c2 c3 : Fin 3 → F) : F :=
  add (add (mul (c1 0) (add (mul (c2 1) (c3 2)) (mul (c2 2) (c3 1))))
           (mul (c2 0) (add (mul (c1 1) (c3 2)) (mul (c1 2) (c3 1)))))
      (mul (c3 0) (add (mul (c1 1) (c2 2)) (mul (c1 2) (c2 1))))

/-- Homogeneous quadratic form `Q(x,y,z) = a x^2 + b y^2 + c z^2 + d xy + e xz + f yz`. -/
def evalQuad (q : Fin 6 → F) (col : Fin 3 → F) : F :=
  add (add (add (mul (q 0) (mul (col 0) (col 0)))
                (mul (q 1) (mul (col 1) (col 1))))
           (add (mul (q 2) (mul (col 2) (col 2)))
                (mul (q 3) (mul (col 0) (col 1)))))
      (add (mul (q 4) (mul (col 0) (col 2)))
           (mul (q 5) (mul (col 1) (col 2))))

theorem cAdd_zero (a : F) : add a zero = a := by
  rw [add_comm, zero_add]

theorem cMul_one (a : F) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem cRight_distrib (a b c : F) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem cAdd_left_cancel {a b c : F} (h : add a b = add a c) : b = c := by
  have h1 : add a (add a b) = add a (add a c) := congrArg (add a) h
  rw [← add_assoc, ← add_assoc, add_self, zero_add, zero_add] at h1
  exact h1

theorem cAdd_eq_zero_iff {a b : F} : add a b = zero ↔ a = b := by
  constructor
  · intro h
    have h1 : add a b = add a a := by rw [h, add_self]
    exact (cAdd_left_cancel h1).symm
  · intro h; subst h; exact add_self a

theorem cMul_zero (a : F) : mul a zero = zero := by
  have h : add (mul a zero) zero = add (mul a zero) (mul a zero) := by
    rw [cAdd_zero, ← left_distrib, cAdd_zero]
  exact (cAdd_left_cancel h).symm

theorem cZero_mul (a : F) : mul zero a = zero := by
  rw [mul_comm, cMul_zero]

theorem cInv_mul {a : F} (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm]; exact mul_inv a ha

theorem cMul_left_cancel {a b c : F} (ha : a ≠ zero) (h : mul a b = mul a c) : b = c := by
  have h1 : mul (inv a) (mul a b) = mul (inv a) (mul a c) := congrArg (mul (inv a)) h
  rw [← mul_assoc, ← mul_assoc, cInv_mul ha, one_mul, one_mul] at h1
  exact h1

theorem cMul_eq_zero_iff {a b : F} : mul a b = zero ↔ a = zero ∨ b = zero := by
  constructor
  · intro h
    by_cases ha : a = zero
    · exact Or.inl ha
    · right
      apply cMul_left_cancel ha
      rw [h, cMul_zero]
  · intro h
    rcases h with rfl | rfl
    · exact cZero_mul b
    · exact cMul_zero a

theorem cMul_ne_zero {a b : F} (ha : a ≠ zero) (hb : b ≠ zero) : mul a b ≠ zero := by
  intro h
  rcases cMul_eq_zero_iff.mp h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem cInv_ne_zero {a : F} (ha : a ≠ zero) : inv a ≠ zero := by
  intro h
  have h1 := mul_inv a ha
  rw [h, cMul_zero] at h1
  exact zero_ne_one h1

theorem cSum_cons (a : F) (l : List F) : cSum (a :: l) = add a (cSum l) := rfl

theorem cSum_map_add {α : Type} (l : List α) (g h : α → F) :
    cSum (l.map (fun x => add (g x) (h x))) = add (cSum (l.map g)) (cSum (l.map h)) := by
  induction l with
  | nil => simp [cSum, zero_add]
  | cons a t ih =>
    simp only [List.map_cons, cSum_cons, ih]
    calc
      add (add (g a) (h a)) (add (cSum (t.map g)) (cSum (t.map h)))
        = add (g a) (add (h a) (add (cSum (t.map g)) (cSum (t.map h)))) := add_assoc _ _ _
      _ = add (g a) (add (cSum (t.map g)) (add (h a) (cSum (t.map h)))) := by
            rw [← add_assoc (h a), add_comm (h a), add_assoc]
      _ = add (add (g a) (cSum (t.map g))) (add (h a) (cSum (t.map h))) := (add_assoc _ _ _).symm

theorem cSum_map_mul_left {α : Type} (l : List α) (c : F) (g : α → F) :
    cSum (l.map (fun x => mul c (g x))) = mul c (cSum (l.map g)) := by
  induction l with
  | nil => simp [cSum, cMul_zero]
  | cons a t ih =>
    simp only [List.map_cons, cSum_cons, ih, left_distrib]

theorem cSum_map_zero {α : Type} (l : List α) : cSum (l.map (fun _ => (zero : F))) = zero := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [cSum_cons, ih, zero_add]

theorem cSum_map_congr {α : Type} (l : List α) (g h : α → F) (heq : ∀ x ∈ l, g x = h x) :
    cSum (l.map g) = cSum (l.map h) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, cSum_cons]
    rw [heq a (List.mem_cons_self ..), ih (fun x hx => heq x (List.mem_cons_of_mem a hx))]

theorem cSum_map_single {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (x0 : α) (hx0 : x0 ∈ l) (g : α → F) (hrest : ∀ x ∈ l, x ≠ x0 → g x = zero) :
    cSum (l.map g) = g x0 := by
  induction l with
  | nil => cases hx0
  | cons a t ih =>
    have ⟨ha_not, ht_nd⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, cSum_cons]
    by_cases hax : a = x0
    · subst hax
      have ht0 : cSum (t.map g) = zero := by
        rw [cSum_map_congr t g (fun _ => zero)]
        · exact cSum_map_zero t
        · intro x hx
          have hne : x ≠ a := fun h => ha_not (h ▸ hx)
          exact hrest x (List.mem_cons_of_mem a hx) hne
      rw [ht0, cAdd_zero]
    · have ga0 : g a = zero := hrest a (List.mem_cons_self ..) hax
      rw [ga0, zero_add]
      rcases List.mem_cons.mp hx0 with rfl | hx0_t
      · exact absurd rfl hax
      · exact ih ht_nd hx0_t (fun x hx hne => hrest x (List.mem_cons_of_mem a hx) hne)

/-- **Lemma 1.1 (General Regular Hyperoval Obstruction):**
If a `3 × n` generator matrix `G` over a characteristic-2 field `F` is Euclidean
self-orthogonal (`G G^T = 0`), then for EVERY homogeneous quadratic polynomial `Q`,
`∑_{j} Q(col_j) = 0`. In particular, no conic `Q = 0` can pass through `n - 1`
columns of `G` while missing the remaining column `j0`. -/
theorem quad_sum_eq_zero_of_self_orthogonal {n : Nat} (G : Fin 3 → Fin n → F)
    (hso : ∀ r1 r2 : Fin 3, cSumFin (fun j => mul (G r1 j) (G r2 j)) = zero)
    (q : Fin 6 → F) :
    cSumFin (fun j => evalQuad q (fun r => G r j)) = zero := by
  unfold cSumFin evalQuad
  rw [cSum_map_add, cSum_map_add, cSum_map_add, cSum_map_add, cSum_map_add]
  rw [cSum_map_mul_left, cSum_map_mul_left, cSum_map_mul_left,
      cSum_map_mul_left, cSum_map_mul_left, cSum_map_mul_left]
  have h00 : cSum ((List.finRange n).map (fun j => mul (G 0 j) (G 0 j))) = zero := hso 0 0
  have h11 : cSum ((List.finRange n).map (fun j => mul (G 1 j) (G 1 j))) = zero := hso 1 1
  have h22 : cSum ((List.finRange n).map (fun j => mul (G 2 j) (G 2 j))) = zero := hso 2 2
  have h01 : cSum ((List.finRange n).map (fun j => mul (G 0 j) (G 1 j))) = zero := hso 0 1
  have h02 : cSum ((List.finRange n).map (fun j => mul (G 0 j) (G 2 j))) = zero := hso 0 2
  have h12 : cSum ((List.finRange n).map (fun j => mul (G 1 j) (G 2 j))) = zero := hso 1 2
  rw [h00, h11, h22, h01, h02, h12]
  simp only [cMul_zero, zero_add]

/-- Corollary: A conic passing through all columns except `j0` makes `G G^T = 0` impossible
for ANY nonzero column scalings `u : Fin n → F`. -/
theorem regular_hyperoval_not_self_orthogonal {n : Nat}
    (P : Fin n → Fin 3 → F) (u : Fin n → F) (hu : ∀ j, u j ≠ zero)
    (q : Fin 6 → F) (j0 : Fin n)
    (hvanish : ∀ j, j ≠ j0 → evalQuad q (P j) = zero)
    (hmiss : evalQuad q (P j0) ≠ zero)
    (hso : ∀ r1 r2 : Fin 3,
      cSumFin (fun j => mul (mul (u j) (P j r1)) (mul (u j) (P j r2))) = zero) :
    False := by
  let G : Fin 3 → Fin n → F := fun r j => mul (u j) (P j r)
  have hsum := quad_sum_eq_zero_of_self_orthogonal G hso q
  have hhom : ∀ (s : F) (col : Fin 3 → F),
      evalQuad q (fun r => mul s (col r)) = mul (mul s s) (evalQuad q col) := by
    intro s col
    unfold evalQuad
    have hterm : ∀ c x y : F,
        mul c (mul (mul s x) (mul s y)) = mul (mul s s) (mul c (mul x y)) := by
      intro c x y
      have hxy : mul (mul s x) (mul s y) = mul (mul s s) (mul x y) := by
        rw [mul_assoc, ← mul_assoc x s y, mul_comm x s, mul_assoc s x y, ← mul_assoc]
      rw [hxy, ← mul_assoc, mul_comm c (mul s s), mul_assoc]
    rw [hterm, hterm, hterm, hterm, hterm, hterm]
    rw [← left_distrib, ← left_distrib, ← left_distrib, ← left_distrib, ← left_distrib]
  have hsingle : cSumFin (fun j => evalQuad q (fun r => G r j)) =
                 evalQuad q (fun r => G r j0) := by
    unfold cSumFin
    apply cSum_map_single (List.finRange n) (List.nodup_finRange n) j0 (List.mem_finRange j0)
    intro j _ hne
    show evalQuad q (fun r => mul (u j) (P j r)) = zero
    rw [hhom (u j) (P j), hvanish j hne, cMul_zero]
  rw [hsingle] at hsum
  show False
  have hne : evalQuad q (fun r => mul (u j0) (P j0 r)) ≠ zero := by
    rw [hhom (u j0) (P j0)]
    exact cMul_ne_zero (cMul_ne_zero (hu j0) (hu j0)) hmiss
  exact hne hsum

/-- Scaling columns of a 3×3 matrix multiplies `det3` by `u1 * u2 * u3`. -/
theorem det3_scale (u1 u2 u3 : F) (c1 c2 c3 : Fin 3 → F) :
    det3 (fun r => mul u1 (c1 r)) (fun r => mul u2 (c2 r)) (fun r => mul u3 (c3 r)) =
    mul (mul (mul u1 u2) u3) (det3 c1 c2 c3) := by
  unfold det3
  have h3 : ∀ a b c : F, mul (mul u1 a) (mul (mul u2 b) (mul u3 c)) =
      mul (mul (mul u1 u2) u3) (mul a (mul b c)) := by
    intro a b c
    calc
      mul (mul u1 a) (mul (mul u2 b) (mul u3 c))
        = mul u1 (mul a (mul (mul u2 b) (mul u3 c))) := mul_assoc _ _ _
      _ = mul u1 (mul (mul u2 b) (mul a (mul u3 c))) := by
            rw [← mul_assoc a, mul_comm a (mul u2 b), mul_assoc]
      _ = mul (mul u1 u2) (mul b (mul a (mul u3 c))) := by
            rw [mul_assoc u2 b, ← mul_assoc u1 u2]
      _ = mul (mul u1 u2) (mul (mul u3 c) (mul a b)) := by
            congr 1
            rw [← mul_assoc b a, mul_comm b a, mul_comm (mul a b) (mul u3 c)]
      _ = mul (mul (mul u1 u2) u3) (mul c (mul a b)) := by
            rw [mul_assoc u3 c, ← mul_assoc (mul u1 u2) u3]
      _ = mul (mul (mul u1 u2) u3) (mul a (mul b c)) := by
            congr 1
            rw [mul_comm c (mul a b), mul_assoc]
  have h3b : ∀ a b c : F, mul (mul u2 b) (mul (mul u1 a) (mul u3 c)) =
      mul (mul (mul u1 u2) u3) (mul b (mul a c)) := by
    intro a b c
    calc
      mul (mul u2 b) (mul (mul u1 a) (mul u3 c))
        = mul (mul u1 a) (mul (mul u2 b) (mul u3 c)) := by
            rw [← mul_assoc, mul_comm (mul u2 b) (mul u1 a), mul_assoc]
      _ = mul (mul (mul u1 u2) u3) (mul a (mul b c)) := h3 a b c
      _ = mul (mul (mul u1 u2) u3) (mul b (mul a c)) := by
            congr 1; rw [← mul_assoc, mul_comm a b, mul_assoc]
  have h3c : ∀ a b c : F, mul (mul u3 c) (mul (mul u1 a) (mul u2 b)) =
      mul (mul (mul u1 u2) u3) (mul c (mul a b)) := by
    intro a b c
    calc
      mul (mul u3 c) (mul (mul u1 a) (mul u2 b))
        = mul (mul u1 a) (mul (mul u2 b) (mul u3 c)) := by
            rw [mul_comm (mul u3 c), mul_assoc]
      _ = mul (mul (mul u1 u2) u3) (mul a (mul b c)) := h3 a b c
      _ = mul (mul (mul u1 u2) u3) (mul c (mul a b)) := by
            congr 1; rw [mul_comm c (mul a b), mul_assoc]
  rw [left_distrib, left_distrib, left_distrib]
  rw [h3, h3, h3b, h3b, h3c, h3c]
  rw [← left_distrib, ← left_distrib, ← left_distrib, ← left_distrib,
      ← left_distrib, ← left_distrib, ← left_distrib, ← left_distrib]

end Char2Algebra

/-! ## 2. Number Theory Lemma for the Infinite Family (`m ≥ 5, m ≠ 6`) -/

private theorem gcd_two_of_odd (n : Nat) (hodd : n % 2 = 1) : Nat.gcd 2 n = 1 := by
  rw [Nat.gcd_rec, hodd]
  rfl

private theorem gcd_add_mul_two_left (k b : Nat) : Nat.gcd (k + 2 * b) b = Nat.gcd k b := by
  rw [Nat.gcd_comm, Nat.gcd_add_mul_right_right, Nat.gcd_comm]

/-- For every `m ≥ 5` with `m ≠ 6`, there exists `k` with `2 ≤ k ≤ m - 2` and `gcd(k, m) = 1`. -/
theorem exists_coprime_exp (m : Nat) (hm : m ≥ 5) (h6 : m ≠ 6) :
    ∃ k : Nat, 2 ≤ k ∧ k ≤ m - 2 ∧ Nat.gcd k m = 1 := by
  by_cases hodd : m % 2 = 1
  · exact ⟨2, Nat.le_refl 2, by omega, gcd_two_of_odd m hodd⟩
  · by_cases h4 : m % 4 = 0
    · let r := m / 4
      have hr : r ≥ 2 := by omega
      have hm_eq : m = 2 + 2 * (2 * r - 1) := by omega
      refine ⟨2 * r - 1, by omega, by omega, ?_⟩
      rw [Nat.gcd_comm, hm_eq, gcd_add_mul_two_left]
      exact gcd_two_of_odd (2 * r - 1) (by omega)
    · let r := (m - 2) / 4
      have hr : r ≥ 2 := by omega
      have hm_eq : m = 4 + 2 * (2 * r - 1) := by omega
      refine ⟨2 * r - 1, by omega, by omega, ?_⟩
      rw [Nat.gcd_comm, hm_eq, gcd_add_mul_two_left]
      have h2 : Nat.Coprime 2 (2 * r - 1) := gcd_two_of_odd (2 * r - 1) (by omega)
      exact Nat.Coprime.mul_left h2 h2

/-! ## 3. General Algebraic Infinite Family (`q = 2^m`, `m ≥ 5`, `m ≠ 6`) -/

/-- Axiomatic package capturing `F_{2^m}` with Frobenius power `r = 2^k`
(`2 ≤ k ≤ m - 2`, `gcd(k, m) = 1`) and a trace-1 element `β ∈ F_{2^m}`. -/
class TranslationHyperovalField (F : Type) [DecidableEq F] extends Char2Field F where
  elems : List F
  elems_nodup : elems.Nodup
  elems_complete : ∀ x : F, x ∈ elems
  r : Nat
  r_ge_4 : r ≥ 4
  two_r_le : 2 * r ≤ elems.length - 4
  frob_add : ∀ a b : F, cPow (add a b) r = add (cPow a r) (cPow b r)
  frob_mul : ∀ a b : F, cPow (mul a b) r = mul (cPow a r) (cPow b r)
  frob_one_iff : ∀ a : F, cPow a (r - 1) = one → a = one
  sqrt : F → F
  sqrt_sq : ∀ a : F, mul (sqrt a) (sqrt a) = a
  beta : F
  beta_no_root : ∀ u : F, add (add (cPow u r) u) beta ≠ zero
  pow_q_sub_one : ∀ a : F, a ≠ zero → cPow a (elems.length - 1) = one
  sum_one : cSum (elems.map (fun _ => one)) = zero
  sum_pow : ∀ e : Nat, 0 < e → e < 2 * (elems.length - 1) →
    cSum (elems.map (fun t => cPow t e)) = if e = elems.length - 1 then one else zero

section InfiniteFamily

open Char2Field TranslationHyperovalField

variable {F : Type} [DecidableEq F] [TranslationHyperovalField F]

theorem cPow_add (a : F) (m n : Nat) : cPow a (m + n) = mul (cPow a m) (cPow a n) := by
  induction n with
  | zero => simp [cPow, cMul_one]
  | succ k ih =>
    rw [← Nat.add_assoc]
    show mul (cPow a (m + k)) a = mul (cPow a m) (mul (cPow a k) a)
    rw [ih, mul_assoc]

theorem cPow_mul_exp (a : F) (m n : Nat) : cPow a (m * n) = cPow (cPow a m) n := by
  induction n with
  | zero => simp [cPow]
  | succ k ih =>
    rw [Nat.mul_succ, cPow_add, ih]
    rfl

theorem cPow_mul_distrib (a b : F) (n : Nat) : cPow (mul a b) n = mul (cPow a n) (cPow b n) := by
  induction n with
  | zero => simp [cPow, one_mul]
  | succ k ih =>
    show mul (cPow (mul a b) k) (mul a b) = mul (mul (cPow a k) a) (mul (cPow b k) b)
    rw [ih]
    rw [mul_assoc, ← mul_assoc (cPow b k) a b, mul_comm (cPow b k) a,
        mul_assoc a (cPow b k) b, ← mul_assoc]

theorem cPow_ne_zero {a : F} (ha : a ≠ zero) (n : Nat) : cPow a n ≠ zero := by
  induction n with
  | zero => exact fun h => zero_ne_one h.symm
  | succ k ih => exact cMul_ne_zero ih ha

theorem cPow_zero_pos {n : Nat} (hn : n > 0) : cPow (zero : F) n = zero := by
  cases n with
  | zero => cases hn
  | succ k => exact cMul_zero _

theorem cPow_inv_eq {a : F} (ha : a ≠ zero) (e : Nat) (he : e ≤ (elems (F := F)).length - 1) :
    cPow (inv a) e = cPow a ((elems (F := F)).length - 1 - e) := by
  apply cMul_left_cancel (cPow_ne_zero ha e)
  rw [← cPow_mul_distrib, mul_inv a ha]
  have h1 : ∀ n : Nat, cPow (one : F) n = one := by
    intro n; induction n with
    | zero => rfl
    | succ k ih => show mul (cPow one k) one = one; rw [ih, one_mul]
  rw [h1, ← cPow_add]
  have hexp : e + ((elems (F := F)).length - 1 - e) = (elems (F := F)).length - 1 := by omega
  rw [hexp, pow_q_sub_one a ha]

/-- Explicit closed-form weights `w(t)` for `t ∈ F`:
`w(0) = β`, and `w(t) = (t^2)^{-r} + (t^2)^{-1} + β` for `t ≠ 0`. -/
def thWeight (t : F) : F :=
  if t = zero then beta
  else add (add (cPow (inv (mul t t)) (r (F := F))) (inv (mul t t))) beta

def thU (t : F) : F := sqrt (thWeight t)

theorem thWeight_ne_zero (t : F) : thWeight t ≠ zero := by
  unfold thWeight
  by_cases ht : t = zero
  · simp only [ht, ↓reduceIte]
    have h0 := beta_no_root (F := F) zero
    have hrpos : r (F := F) > 0 := by have := r_ge_4 (F := F); omega
    rw [cPow_zero_pos hrpos, zero_add, zero_add] at h0
    exact h0
  · simp only [ht, ↓reduceIte]
    exact beta_no_root (inv (mul t t))

theorem thU_ne_zero (t : F) : thU t ≠ zero := by
  intro h
  have hsq := sqrt_sq (thWeight t)
  change mul (thU t) (thU t) = thWeight t at hsq
  rw [h, cZero_mul] at hsq
  exact thWeight_ne_zero t hsq.symm

/-- `w(t)` agrees pointwise on ALL `t ∈ F` with the polynomial
`t^{q-1-2r} + t^{q-3} + β`. -/
theorem thWeight_eq_poly (t : F) :
    thWeight t = add (add (cPow t ((elems (F := F)).length - 1 - 2 * r (F := F)))
                          (cPow t ((elems (F := F)).length - 3))) beta := by
  have hr4 : r (F := F) ≥ 4 := r_ge_4
  have h2r : 2 * r (F := F) ≤ (elems (F := F)).length - 4 := two_r_le
  unfold thWeight
  by_cases ht : t = zero
  · subst ht
    simp only [↓reduceIte]
    have hp1 : (elems (F := F)).length - 1 - 2 * r (F := F) > 0 := by omega
    have hp2 : (elems (F := F)).length - 3 > 0 := by omega
    rw [cPow_zero_pos hp1, cPow_zero_pos hp2, zero_add, zero_add]
  · simp only [ht, ↓reduceIte]
    have ht2 : mul t t = cPow t 2 := by simp [cPow, one_mul]
    have hinv2 : inv (mul t t) = cPow (inv t) 2 := by
      apply cMul_left_cancel (cMul_ne_zero ht ht)
      rw [mul_inv _ (cMul_ne_zero ht ht), ht2, ← cPow_mul_distrib, mul_inv t ht]
      simp [cPow, one_mul]
    rw [hinv2, ← cPow_mul_exp, cPow_inv_eq ht (2 * r (F := F)) (by omega),
        cPow_inv_eq ht 2 (by omega)]
    have hsub : (elems (F := F)).length - 1 - 2 = (elems (F := F)).length - 3 := by omega
    rw [hsub]

/-- Column index of the `[q+2, 3]` translation hyperoval code:
`inl t` for `t ∈ F`, `inr true` for `(0, 1, 0)`, `inr false` for `(0, 0, 1)`. -/
def thCol (idx : Sum F Bool) (row : Fin 3) : F :=
  match idx with
  | Sum.inl t =>
    match row with
    | ⟨0, _⟩ => thU t
    | ⟨1, _⟩ => mul (thU t) t
    | ⟨2, _⟩ => mul (thU t) (cPow t (r (F := F)))
  | Sum.inr true =>
    match row with
    | ⟨0, _⟩ => zero
    | ⟨1, _⟩ => one
    | ⟨2, _⟩ => zero
  | Sum.inr false =>
    match row with
    | ⟨0, _⟩ => zero
    | ⟨1, _⟩ => zero
    | ⟨2, _⟩ => one

/-- Full list of `q + 2` column indices. -/
def thIndices (F : Type) [DecidableEq F] [TranslationHyperovalField F] : List (Sum F Bool) :=
  (elems (F := F)).map Sum.inl ++ [Sum.inr true, Sum.inr false]

/-- **Theorem 1.5a (MDS Property of the Translation Hyperoval Code):**
Every 3 distinct columns of `thCol` have nonzero 3×3 determinant! -/
theorem thCol_mds (i j k : Sum F Bool) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    det3 (thCol i) (thCol j) (thCol k) ≠ zero := by
  -- Helper: unscaled translation hyperoval points
  let pt : Sum F Bool → Fin 3 → F
    | Sum.inl t, ⟨0, _⟩ => one
    | Sum.inl t, ⟨1, _⟩ => t
    | Sum.inl t, ⟨2, _⟩ => cPow t (r (F := F))
    | Sum.inr true, ⟨0, _⟩ => zero
    | Sum.inr true, ⟨1, _⟩ => one
    | Sum.inr true, ⟨2, _⟩ => zero
    | Sum.inr false, ⟨0, _⟩ => zero
    | Sum.inr false, ⟨1, _⟩ => zero
    | Sum.inr false, ⟨2, _⟩ => one
  let sc : Sum F Bool → F
    | Sum.inl t => thU t
    | Sum.inr _ => one
  have hsc_ne : ∀ p, sc p ≠ zero := by
    intro p
    cases p with
    | inl t => exact thU_ne_zero t
    | inr _ => exact fun h => zero_ne_one h.symm
  have hcol_eq : ∀ p, thCol p = fun row => mul (sc p) (pt p row) := by
    intro p; funext row
    rcases row with ⟨rv, hrv⟩
    cases p with
    | inl t =>
      match rv, hrv with
      | 0, _ => simp [thCol, sc, pt, cMul_one]
      | 1, _ => simp [thCol, sc, pt]
      | 2, _ => simp [thCol, sc, pt]
    | inr b =>
      cases b with
      | true =>
        match rv, hrv with
        | 0, _ => simp [thCol, sc, pt, one_mul]
        | 1, _ => simp [thCol, sc, pt, one_mul]
        | 2, _ => simp [thCol, sc, pt, one_mul]
      | false =>
        match rv, hrv with
        | 0, _ => simp [thCol, sc, pt, one_mul]
        | 1, _ => simp [thCol, sc, pt, one_mul]
        | 2, _ => simp [thCol, sc, pt, one_mul]
  rw [hcol_eq i, hcol_eq j, hcol_eq k, det3_scale]
  apply cMul_ne_zero (cMul_ne_zero (cMul_ne_zero (hsc_ne i) (hsc_ne j)) (hsc_ne k))
  -- Now prove det3 (pt i) (pt j) (pt k) ≠ 0 by case analysis on i, j, k!
  have hdet_aff : ∀ t1 t2 t3 : F, t1 ≠ t2 → t1 ≠ t3 → t2 ≠ t3 →
      det3 (pt (Sum.inl t1)) (pt (Sum.inl t2)) (pt (Sum.inl t3)) ≠ zero := by
    intro t1 t2 t3 h12 h13 h23 h0
    let a := add t2 t1
    let b := add t3 t1
    have ha : a ≠ zero := fun h => h12 (cAdd_eq_zero_iff.mp h).symm
    have hb : b ≠ zero := fun h => h13 (cAdd_eq_zero_iff.mp h).symm
    have hab : a ≠ b := by
      intro heq
      have : t2 = t3 := by
        have h' : add a t1 = add b t1 := congrArg (fun z => add z t1) heq
        dsimp only [a, b] at h'
        rw [add_assoc, add_assoc, add_self, cAdd_zero, cAdd_zero] at h'
        exact h'
      exact h23 this
    -- det3 = (t2 + t1)(t3^r + t1^r) + (t3 + t1)(t2^r + t1^r) = a * b^r + b * a^r
    have hdet_ab : det3 (pt (Sum.inl t1)) (pt (Sum.inl t2)) (pt (Sum.inl t3)) =
        add (mul a (cPow b (r (F := F)))) (mul b (cPow a (r (F := F)))) := by
      rw [frob_add, frob_add]
      unfold det3 pt
      simp only [one_mul]
      rw [left_distrib, left_distrib, cRight_distrib, cRight_distrib, cRight_distrib, cRight_distrib]
      -- Expand both sides and cancel duplicate terms in char 2!
      -- LHS = ((t2*t3^r + t2^r*t3) + (t1*t3^r + t1^r*t3)) + (t1*t2^r + t1^r*t2)
      -- RHS = ((t2*t3^r + t1*t3^r) + (t2*t1^r + t1*t1^r)) + ((t3*t2^r + t1*t2^r) + (t3*t1^r + t1*t1^r))
      -- Notice t1*t1^r + t1*t1^r = 0!
      have hcomm1 : mul (cPow t2 (r (F := F))) t3 = mul t3 (cPow t2 (r (F := F))) := mul_comm _ _
      have hcomm2 : mul (cPow t1 (r (F := F))) t3 = mul t3 (cPow t1 (r (F := F))) := mul_comm _ _
      have hcomm3 : mul (cPow t1 (r (F := F))) t2 = mul t2 (cPow t1 (r (F := F))) := mul_comm _ _
      rw [hcomm1, hcomm2, hcomm3]
      -- Normalize both sides using a helper for 6-term sums
      let x1 := mul t2 (cPow t3 (r (F := F)))
      let x2 := mul t3 (cPow t2 (r (F := F)))
      let x3 := mul t1 (cPow t3 (r (F := F)))
      let x4 := mul t3 (cPow t1 (r (F := F)))
      let x5 := mul t1 (cPow t2 (r (F := F)))
      let x6 := mul t2 (cPow t1 (r (F := F)))
      let x7 := mul t1 (cPow t1 (r (F := F)))
      change add (add (add x1 x2) (add x3 x4)) (add x5 x6) =
             add (add (add x1 x3) (add x6 x7)) (add (add x2 x5) (add x4 x7))
      -- Pull x7 out on RHS and cancel x7 + x7 = 0
      have hrhs : add (add (add x1 x3) (add x6 x7)) (add (add x2 x5) (add x4 x7)) =
                  add (add (add x1 x3) x6) (add (add x2 x5) x4) := by
        calc
          add (add (add x1 x3) (add x6 x7)) (add (add x2 x5) (add x4 x7))
            = add (add (add (add x1 x3) x6) x7) (add (add (add x2 x5) x4) x7) := by
                rw [← add_assoc (add x1 x3), ← add_assoc (add x2 x5)]
          _ = add (add (add x1 x3) x6) (add x7 (add (add (add x2 x5) x4) x7)) := add_assoc _ _ _
          _ = add (add (add x1 x3) x6) (add (add (add (add x2 x5) x4) x7) x7) := by
                rw [add_comm x7 (add (add (add x2 x5) x4) x7)]
          _ = add (add (add x1 x3) x6) (add (add (add x2 x5) x4) (add x7 x7)) := by
                rw [add_assoc (add (add x2 x5) x4)]
          _ = add (add (add x1 x3) x6) (add (add x2 x5) x4) := by rw [add_self, cAdd_zero]
      rw [hrhs]
      -- Now match the 6 terms x1..x6
      calc
        add (add (add x1 x2) (add x3 x4)) (add x5 x6)
          = add (add (add x1 x3) (add x2 x4)) (add x5 x6) := by
              congr 1
              rw [add_assoc x1, ← add_assoc x2 x3 x4, add_comm x2 x3, add_assoc x3 x2 x4, ← add_assoc x1]
        _ = add (add (add x1 x3) (add (add x2 x4) x5)) x6 := by
              rw [← add_assoc (add (add x1 x3) (add x2 x4)), add_assoc (add x1 x3)]
        _ = add (add (add x1 x3) x6) (add (add x2 x4) x5) := by
              rw [add_assoc (add x1 x3), add_comm (add (add x2 x4) x5) x6, ← add_assoc (add x1 x3)]
        _ = add (add (add x1 x3) x6) (add (add x2 x5) x4) := by
              congr 1
              rw [add_assoc x2, add_comm x4 x5, ← add_assoc x2]
    rw [hdet_ab] at h0
    have heq := cAdd_eq_zero_iff.mp h0
    -- a * b^r = b * a^r => (a * b^{-1})^{r-1} = 1 => a * b^{-1} = 1 => a = b!
    have hr1 : r (F := F) = (r (F := F) - 1) + 1 := by have := r_ge_4 (F := F); omega
    have hpow_r : ∀ z : F, cPow z (r (F := F)) = mul (cPow z (r (F := F) - 1)) z := by
      intro z; rw [hr1]; rfl
    rw [hpow_r b, hpow_r a] at heq
    have heq2 : mul (mul a b) (cPow b (r (F := F) - 1)) =
                mul (mul a b) (cPow a (r (F := F) - 1)) := by
      calc
        mul (mul a b) (cPow b (r (F := F) - 1))
          = mul a (mul (cPow b (r (F := F) - 1)) b) := by
              rw [mul_assoc, mul_comm b]
        _ = mul b (mul (cPow a (r (F := F) - 1)) a) := heq
        _ = mul (mul a b) (cPow a (r (F := F) - 1)) := by
              rw [mul_comm (cPow a _) a, ← mul_assoc, mul_comm b a]
    have hpow_eq : cPow b (r (F := F) - 1) = cPow a (r (F := F) - 1) :=
      cMul_left_cancel (cMul_ne_zero ha hb) heq2
    have hratio : cPow (mul a (inv b)) (r (F := F) - 1) = one := by
      rw [cPow_mul_distrib, ← hpow_eq, ← cPow_mul_distrib, mul_inv b hb]
      have h1 : ∀ n : Nat, cPow (one : F) n = one := by
        intro n; induction n with
        | zero => rfl
        | succ k ih => show mul (cPow one k) one = one; rw [ih, one_mul]
      exact h1 _
    have hrat1 : mul a (inv b) = one := frob_one_iff _ hratio
    have hab' : a = b := by
      calc
        a = mul a one := (cMul_one a).symm
        _ = mul a (mul (inv b) b) := by rw [cInv_mul hb]
        _ = mul (mul a (inv b)) b := (mul_assoc _ _ _).symm
        _ = mul one b := by rw [hrat1]
        _ = b := one_mul b
    exact hab hab'
  -- Helper for 2 affine + 1 infinite point, and 1 affine + 2 infinite points
  have hdet_2inf : ∀ t1 t2 : F, t1 ≠ t2 →
      det3 (pt (Sum.inl t1)) (pt (Sum.inl t2)) (pt (Sum.inr true)) ≠ zero := by
    intro t1 t2 h12 h0
    have hval : det3 (pt (Sum.inl t1)) (pt (Sum.inl t2)) (pt (Sum.inr true)) =
        cPow (add t2 t1) (r (F := F)) := by
      rw [frob_add]
      unfold det3 pt
      simp only [cMul_zero, cZero_mul, cMul_one, one_mul, zero_add, cAdd_zero]
    rw [hval] at h0
    have hne : add t2 t1 ≠ zero := fun h => h12 (cAdd_eq_zero_iff.mp h).symm
    exact cPow_ne_zero hne _ h0
  have hdet_2nuc : ∀ t1 t2 : F, t1 ≠ t2 →
      det3 (pt (Sum.inl t1)) (pt (Sum.inl t2)) (pt (Sum.inr false)) ≠ zero := by
    intro t1 t2 h12 h0
    have hval : det3 (pt (Sum.inl t1)) (pt (Sum.inl t2)) (pt (Sum.inr false)) = add t2 t1 := by
      unfold det3 pt
      simp only [cMul_zero, cZero_mul, cMul_one, one_mul, cAdd_zero]
    rw [hval] at h0
    exact h12 (cAdd_eq_zero_iff.mp h0).symm
  have hdet_1both : ∀ t1 : F,
      det3 (pt (Sum.inl t1)) (pt (Sum.inr true)) (pt (Sum.inr false)) ≠ zero := by
    intro t1
    have hval : det3 (pt (Sum.inl t1)) (pt (Sum.inr true)) (pt (Sum.inr false)) = one := by
      unfold det3 pt
      simp only [cMul_zero, cZero_mul, cMul_one, zero_add, cAdd_zero]
    rw [hval]
    exact fun h => zero_ne_one h.symm
  -- Symmetry of det3 in char 2: swapping any two columns preserves det3!
  have hdet_swap12 : ∀ u v w : Fin 3 → F, det3 u v w = det3 v u w := by
    intro u v w; unfold det3
    rw [add_comm (mul (u 0) _) (mul (v 0) _)]
    congr 1; congr 1
    rw [mul_comm (v 1) (u 2), mul_comm (v 2) (u 1), add_comm]
  have hdet_swap23 : ∀ u v w : Fin 3 → F, det3 u v w = det3 u w v := by
    intro u v w; unfold det3
    rw [add_assoc, add_comm (mul (v 0) _) (mul (w 0) _), ← add_assoc]
    congr 1; congr 1; congr 1
    rw [mul_comm (v 1) (w 2), mul_comm (v 2) (w 1), add_comm]
  cases i with
  | inl t1 =>
    cases j with
    | inl t2 =>
      have h12 : t1 ≠ t2 := fun h => hij (congrArg Sum.inl h)
      cases k with
      | inl t3 =>
        exact hdet_aff t1 t2 t3 h12 (fun h => hik (congrArg Sum.inl h)) (fun h => hjk (congrArg Sum.inl h))
      | inr b3 =>
        cases b3
        · exact hdet_2nuc t1 t2 h12
        · exact hdet_2inf t1 t2 h12
    | inr b2 =>
      cases k with
      | inl t3 =>
        have h13 : t1 ≠ t3 := fun h => hik (congrArg Sum.inl h)
        rw [hdet_swap23]
        cases b2
        · exact hdet_2nuc t1 t3 h13
        · exact hdet_2inf t1 t3 h13
      | inr b3 =>
        cases b2 <;> cases b3
        · exact absurd rfl hjk
        · rw [hdet_swap23]; exact hdet_1both t1
        · exact hdet_1both t1
        · exact absurd rfl hjk
  | inr b1 =>
    cases j with
    | inl t2 =>
      cases k with
      | inl t3 =>
        have h23 : t2 ≠ t3 := fun h => hjk (congrArg Sum.inl h)
        rw [hdet_swap12, hdet_swap23]
        cases b1
        · exact hdet_2nuc t2 t3 h23
        · exact hdet_2inf t2 t3 h23
      | inr b3 =>
        rw [hdet_swap12]
        cases b1 <;> cases b3
        · exact absurd rfl hik
        · rw [hdet_swap23]; exact hdet_1both t2
        · exact hdet_1both t2
        · exact absurd rfl hik
    | inr b2 =>
      cases k with
      | inl t3 =>
        rw [hdet_swap23, hdet_swap12]
        cases b1 <;> cases b2
        · exact absurd rfl hij
        · rw [hdet_swap23]; exact hdet_1both t3
        · exact hdet_1both t3
        · exact absurd rfl hij
      | inr b3 =>
        cases b1 <;> cases b2 <;> cases b3 <;>
          first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk

/-- Helper: power sum `∑_{t ∈ F} w(t) t^s` for any `s ≤ 2r`. -/
theorem th_weighted_sum (s : Nat) (hs : s ≤ 2 * r (F := F)) :
    cSum ((elems (F := F)).map (fun t => mul (thWeight t) (cPow t s))) =
    if s = 2 ∨ s = 2 * r (F := F) then one else zero := by
  have hr4 : r (F := F) ≥ 4 := r_ge_4
  have h2r : 2 * r (F := F) ≤ (elems (F := F)).length - 4 := two_r_le
  let q := (elems (F := F)).length
  let e1 := q - 1 - 2 * r (F := F)
  let e2 := q - 3
  rw [cSum_map_congr (elems (F := F)) _ (fun t =>
      add (add (cPow t (e1 + s)) (cPow t (e2 + s))) (mul beta (cPow t s)))]
  · rw [cSum_map_add, cSum_map_add, cSum_map_mul_left]
    have hsum1 : cSum ((elems (F := F)).map (fun t => cPow t (e1 + s))) =
        if s = 2 * r (F := F) then one else zero := by
      have hpos : 0 < e1 + s := by omega
      have hlt : e1 + s < 2 * (q - 1) := by omega
      rw [sum_pow (e1 + s) hpos hlt]
      by_cases hsr : s = 2 * r (F := F)
      · subst hsr
        have heq : e1 + 2 * r (F := F) = (elems (F := F)).length - 1 := by omega
        simp [heq]
      · have hne : e1 + s ≠ (elems (F := F)).length - 1 := by omega
        simp [hsr, hne]
    have hsum2 : cSum ((elems (F := F)).map (fun t => cPow t (e2 + s))) =
        if s = 2 then one else zero := by
      have hpos : 0 < e2 + s := by omega
      have hlt : e2 + s < 2 * (q - 1) := by omega
      rw [sum_pow (e2 + s) hpos hlt]
      by_cases hs2 : s = 2
      · subst hs2
        have heq : e2 + 2 = (elems (F := F)).length - 1 := by omega
        simp [heq]
      · have hne : e2 + s ≠ (elems (F := F)).length - 1 := by omega
        simp [hs2, hne]
    have hsum3 : cSum ((elems (F := F)).map (fun t => cPow t s)) = zero := by
      by_cases hs0 : s = 0
      · subst hs0; exact sum_one
      · have hpos : 0 < s := Nat.pos_of_ne_zero hs0
        have hlt : s < 2 * (q - 1) := by omega
        rw [sum_pow s hpos hlt]
        have hne : s ≠ (elems (F := F)).length - 1 := by omega
        simp [hne]
    rw [hsum1, hsum2, hsum3, cMul_zero, cAdd_zero]
    by_cases hs2 : s = 2
    · subst hs2
      have hnr : (2 : Nat) ≠ 2 * r (F := F) := by omega
      simp [hnr, zero_add]
    · by_cases hsr : s = 2 * r (F := F)
      · subst hsr
        have hn2 : 2 * r (F := F) ≠ 2 := by omega
        simp [hn2, cAdd_zero]
      · simp [hs2, hsr, zero_add]
  · intro t _
    rw [thWeight_eq_poly t, cRight_distrib, cRight_distrib, ← cPow_add, ← cPow_add]

/-- **Theorem 1.5b (Euclidean Self-Orthogonality of the Translation Hyperoval Code):**
All 9 entries of `G G^T` vanish identically over ANY `TranslationHyperovalField F`! -/
theorem thCol_self_orthogonal (r1 r2 : Fin 3) :
    cSum ((thIndices F).map (fun idx => mul (thCol idx r1) (thCol idx r2))) = zero := by
  have hsum_app : ∀ (l1 l2 : List (Sum F Bool)) (g : Sum F Bool → F),
      cSum ((l1 ++ l2).map g) = add (cSum (l1.map g)) (cSum (l2.map g)) := by
    intro l1 l2 g
    induction l1 with
    | nil => simp [cSum, zero_add]
    | cons a t ih => simp only [List.cons_append, List.map_cons, cSum_cons, ih, add_assoc]
  unfold thIndices
  rw [hsum_app, List.map_map]
  have hr4 : r (F := F) ≥ 4 := r_ge_4
  -- Helper: u_t * u_t = w_t
  have hu2 : ∀ t : F, mul (thU t) (thU t) = thWeight t := fun t => sqrt_sq (thWeight t)
  -- Helper for affine sum rewrite
  have hrew : ∀ (s : Nat) (hpt : ∀ t : F, mul (thCol (Sum.inl t) r1) (thCol (Sum.inl t) r2) =
      mul (thWeight t) (cPow t s)),
      cSum (elems.map (fun t => mul (thCol (Sum.inl t) r1) (thCol (Sum.inl t) r2))) =
      cSum (elems.map (fun t => mul (thWeight t) (cPow t s))) := fun s hpt =>
    cSum_map_congr elems _ _ (fun t _ => hpt t)
  rcases r1 with ⟨v1, hv1⟩
  rcases r2 with ⟨v2, hv2⟩
  match v1, hv1, v2, hv2 with
  | 0, _, 0, _ =>
    -- (0, 0): s = 0
    have h0 := th_weighted_sum (F := F) 0 (by omega)
    have hne : ¬ ((0 : Nat) = 2 ∨ (0 : Nat) = 2 * r (F := F)) := by omega
    simp only [hne, ↓reduceIte] at h0
    rw [show (fun idx => mul (thCol idx ⟨0, by omega⟩) (thCol idx ⟨0, by omega⟩)) ∘ Sum.inl =
             fun t => mul (thCol (Sum.inl t) ⟨0, by omega⟩) (thCol (Sum.inl t) ⟨0, by omega⟩) from rfl]
    rw [hrew 0 (fun t => by simp [thCol, hu2, cPow, cMul_one]), h0]
    simp [thCol, cSum, cMul_zero, zero_add]
  | 0, _, 1, _ =>
    -- (0, 1): s = 1
    have h1 := th_weighted_sum (F := F) 1 (by omega)
    have hne : ¬ ((1 : Nat) = 2 ∨ (1 : Nat) = 2 * r (F := F)) := by omega
    simp only [hne, ↓reduceIte] at h1
    rw [show (fun idx => mul (thCol idx ⟨0, by omega⟩) (thCol idx ⟨1, by omega⟩)) ∘ Sum.inl =
             fun t => mul (thCol (Sum.inl t) ⟨0, by omega⟩) (thCol (Sum.inl t) ⟨1, by omega⟩) from rfl]
    rw [hrew 1 (fun t => by simp [thCol, ← mul_assoc, hu2, cPow, one_mul]), h1]
    simp [thCol, cSum, cMul_zero, cZero_mul, zero_add]
  | 0, _, 2, _ =>
    -- (0, 2): s = r
    have hr := th_weighted_sum (F := F) (r (F := F)) (by omega)
    have hne : ¬ (r (F := F) = 2 ∨ r (F := F) = 2 * r (F := F)) := by omega
    simp only [hne, ↓reduceIte] at hr
    rw [show (fun idx => mul (thCol idx ⟨0, by omega⟩) (thCol idx ⟨2, by omega⟩)) ∘ Sum.inl =
             fun t => mul (thCol (Sum.inl t) ⟨0, by omega⟩) (thCol (Sum.inl t) ⟨2, by omega⟩) from rfl]
    rw [hrew (r (F := F)) (fun t => by simp [thCol, ← mul_assoc, hu2]), hr]
    simp [thCol, cSum, cMul_zero, cZero_mul, zero_add]
  | 1, _, 0, _ =>
    -- (1, 0): s = 1
    have h1 := th_weighted_sum (F := F) 1 (by omega)
    have hne : ¬ ((1 : Nat) = 2 ∨ (1 : Nat) = 2 * r (F := F)) := by omega
    simp only [hne, ↓reduceIte] at h1
    rw [show (fun idx => mul (thCol idx ⟨1, by omega⟩) (thCol idx ⟨0, by omega⟩)) ∘ Sum.inl =
             fun t => mul (thCol (Sum.inl t) ⟨1, by omega⟩) (thCol (Sum.inl t) ⟨0, by omega⟩) from rfl]
    rw [hrew 1 (fun t => by
      simp only [thCol]
      rw [mul_comm (mul (thU t) t), ← mul_assoc, hu2]
      simp [cPow, one_mul]), h1]
    simp [thCol, cSum, cMul_zero, zero_add]
  | 1, _, 1, _ =>
    -- (1, 1): s = 2, affine sum = 1, plus ∞ term 1 * 1 = 1 -> 1 + 1 = 0!
    have h2 := th_weighted_sum (F := F) 2 (by omega)
    have h2' : cSum ((elems (F := F)).map (fun t => mul (thWeight t) (cPow t 2))) = one := by
      simpa using h2
    rw [show (fun idx => mul (thCol idx ⟨1, by omega⟩) (thCol idx ⟨1, by omega⟩)) ∘ Sum.inl =
             fun t => mul (thCol (Sum.inl t) ⟨1, by omega⟩) (thCol (Sum.inl t) ⟨1, by omega⟩) from rfl]
    rw [hrew 2 (fun t => by
      simp only [thCol]
      rw [mul_assoc, ← mul_assoc t (thU t) t, mul_comm t (thU t), mul_assoc (thU t) t t,
          ← mul_assoc, hu2]
      simp [cPow, one_mul]), h2']
    simp [thCol, cSum, cMul_zero, one_mul, cAdd_zero, add_self]
  | 1, _, 2, _ =>
    -- (1, 2): s = r + 1
    have hr1 := th_weighted_sum (F := F) (r (F := F) + 1) (by omega)
    have hne : ¬ (r (F := F) + 1 = 2 ∨ r (F := F) + 1 = 2 * r (F := F)) := by omega
    simp only [hne, ↓reduceIte] at hr1
    rw [show (fun idx => mul (thCol idx ⟨1, by omega⟩) (thCol idx ⟨2, by omega⟩)) ∘ Sum.inl =
             fun t => mul (thCol (Sum.inl t) ⟨1, by omega⟩) (thCol (Sum.inl t) ⟨2, by omega⟩) from rfl]
    rw [hrew (r (F := F) + 1) (fun t => by
      simp only [thCol]
      rw [mul_assoc, ← mul_assoc t (thU t), mul_comm t (thU t), mul_assoc (thU t) t,
          ← mul_assoc, hu2, mul_comm t (cPow t (r (F := F)))]
      rfl), hr1]
    simp [thCol, cSum, cMul_zero, cZero_mul, zero_add]
  | 2, _, 0, _ =>
    -- (2, 0): s = r
    have hr := th_weighted_sum (F := F) (r (F := F)) (by omega)
    have hne : ¬ (r (F := F) = 2 ∨ r (F := F) = 2 * r (F := F)) := by omega
    simp only [hne, ↓reduceIte] at hr
    rw [show (fun idx => mul (thCol idx ⟨2, by omega⟩) (thCol idx ⟨0, by omega⟩)) ∘ Sum.inl =
             fun t => mul (thCol (Sum.inl t) ⟨2, by omega⟩) (thCol (Sum.inl t) ⟨0, by omega⟩) from rfl]
    rw [hrew (r (F := F)) (fun t => by
      simp only [thCol]
      rw [mul_comm (mul (thU t) (cPow t (r (F := F)))), ← mul_assoc, hu2]), hr]
    simp [thCol, cSum, cMul_zero, zero_add]
  | 2, _, 1, _ =>
    -- (2, 1): s = r + 1
    have hr1 := th_weighted_sum (F := F) (r (F := F) + 1) (by omega)
    have hne : ¬ (r (F := F) + 1 = 2 ∨ r (F := F) + 1 = 2 * r (F := F)) := by omega
    simp only [hne, ↓reduceIte] at hr1
    rw [show (fun idx => mul (thCol idx ⟨2, by omega⟩) (thCol idx ⟨1, by omega⟩)) ∘ Sum.inl =
             fun t => mul (thCol (Sum.inl t) ⟨2, by omega⟩) (thCol (Sum.inl t) ⟨1, by omega⟩) from rfl]
    rw [hrew (r (F := F) + 1) (fun t => by
      simp only [thCol]
      rw [mul_assoc, ← mul_assoc (cPow t (r (F := F))) (thU t),
          mul_comm (cPow t (r (F := F))) (thU t), mul_assoc (thU t), ← mul_assoc, hu2]
      rfl), hr1]
    simp [thCol, cSum, cMul_zero, cZero_mul, zero_add]
  | 2, _, 2, _ =>
    -- (2, 2): s = 2r, affine sum = 1, plus N term 1 * 1 = 1 -> 1 + 1 = 0!
    have h2r := th_weighted_sum (F := F) (2 * r (F := F)) (Nat.le_refl _)
    have h2r' : cSum ((elems (F := F)).map (fun t => mul (thWeight t) (cPow t (2 * r (F := F))))) = one := by
      simpa using h2r
    rw [show (fun idx => mul (thCol idx ⟨2, by omega⟩) (thCol idx ⟨2, by omega⟩)) ∘ Sum.inl =
             fun t => mul (thCol (Sum.inl t) ⟨2, by omega⟩) (thCol (Sum.inl t) ⟨2, by omega⟩) from rfl]
    rw [hrew (2 * r (F := F)) (fun t => by
      simp only [thCol]
      rw [mul_assoc, ← mul_assoc (cPow t (r (F := F))) (thU t),
          mul_comm (cPow t (r (F := F))) (thU t), mul_assoc (thU t), ← mul_assoc, hu2,
          ← cPow_add, show r (F := F) + r (F := F) = 2 * r (F := F) by omega]), h2r']
    simp [thCol, cSum, cMul_zero, one_mul, zero_add, cAdd_zero, add_self]

end InfiniteFamily

/-! ## 4. Minimal Counterexample at `q = 16` (`[18, 3]_16` Self-Orthogonal MDS Code) -/

/-- `F_16 = F_2[x]/(x^4 + x + 1)` represented as `Fin 16`. -/
abbrev GF16 := Fin 16

def gf16Add (a b : GF16) : GF16 :=
  ⟨(a.val ^^^ b.val) % 16, Nat.mod_lt _ (by decide)⟩

def gf16MulStep (acc a b : Nat) : Nat :=
  let acc' := if b % 2 = 1 then acc ^^^ a else acc
  let a2 := a * 2
  let a' := if a2 ≥ 16 then a2 ^^^ 19 else a2
  let b' := b / 2
  let acc2 := if b' % 2 = 1 then acc' ^^^ a' else acc'
  let a2' := a' * 2
  let a'' := if a2' ≥ 16 then a2' ^^^ 19 else a2'
  let b'' := b' / 2
  let acc3 := if b'' % 2 = 1 then acc2 ^^^ a'' else acc2
  let a2'' := a'' * 2
  let a''' := if a2'' ≥ 16 then a2'' ^^^ 19 else a2''
  let b''' := b'' / 2
  if b''' % 2 = 1 then acc3 ^^^ a''' else acc3

def gf16Mul (a b : GF16) : GF16 :=
  ⟨gf16MulStep 0 a.val b.val % 16, Nat.mod_lt _ (by decide)⟩

def gf16InvArr : Array Nat := #[0, 1, 9, 14, 13, 11, 7, 6, 15, 2, 12, 5, 10, 4, 3, 8]

def gf16Inv (a : GF16) : GF16 :=
  ⟨gf16InvArr[a.val]! % 16, Nat.mod_lt _ (by decide)⟩

instance : Char2Field GF16 where
  zero := 0
  one := 1
  add := gf16Add
  mul := gf16Mul
  inv := gf16Inv
  add_comm := by decide
  add_assoc := by decide
  zero_add := by decide
  add_self := by decide
  mul_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv := by decide

/-- Subiaco / Lunelli–Sce o-polynomial values `f(t)` for `t ∈ F_16` (`d = α = 2`). -/
def f16Arr : Array Nat := #[0, 1, 9, 6, 7, 4, 14, 12, 11, 13, 15, 10, 8, 5, 2, 3]

/-- Explicit nonzero column multipliers `u ∈ (F_16^*)^18` yielding `G16 G16^T = 0`. -/
def u16Arr : Array Nat := #[4, 2, 9, 6, 13, 1, 1, 10, 15, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def G16 (r : Fin 3) (j : Fin 18) : GF16 :=
  let u : GF16 := ⟨u16Arr[j.val]! % 16, Nat.mod_lt _ (by decide)⟩
  let base : GF16 :=
    if h : j.val < 16 then
      match r with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => ⟨j.val, h⟩
      | ⟨2, _⟩ => ⟨f16Arr[j.val]! % 16, Nat.mod_lt _ (by decide)⟩
    else if j.val = 16 then
      match r with
      | ⟨1, _⟩ => 1
      | _ => 0
    else
      match r with
      | ⟨2, _⟩ => 1
      | _ => 0
  gf16Mul u base

/-- **Theorem 1.3a:** The explicit `[18, 3]_16` code `G16` is Euclidean self-orthogonal (`G16 G16^T = 0`). -/
theorem G16_self_orthogonal :
    ∀ r1 r2 : Fin 3, cSumFin (fun j : Fin 18 => Char2Field.mul (G16 r1 j) (G16 r2 j)) = (0 : GF16) := by
  decide

/-- **Theorem 1.3b:** All `C(18, 3) = 816` maximal 3×3 minors of `G16` are nonzero (MDS property). -/
theorem G16_mds :
    ∀ i j k : Fin 18, i < j → j < k →
      det3 (fun r => G16 r i) (fun r => G16 r j) (fun r => G16 r k) ≠ (0 : GF16) := by
  decide

/-- **Theorem 1.3 (Minimal Counterexample to Conjecture 1 at `q = 16`):**
There exists a `16`-ary `[18, 3]` Euclidean self-orthogonal MDS code. -/
theorem conj1_disproof_q16 :
    ∃ G : Fin 3 → Fin 18 → GF16,
      (∀ r1 r2 : Fin 3, cSumFin (fun j => Char2Field.mul (G r1 j) (G r2 j)) = (0 : GF16)) ∧
      (∀ i j k : Fin 18, i < j → j < k →
        det3 (fun r => G r i) (fun r => G r j) (fun r => G r k) ≠ (0 : GF16)) :=
  ⟨G16, G16_self_orthogonal, G16_mds⟩

/-! ## 5. Counterexample at `q = 64` (`[66, 3]_64`, Unique Non-Translation Case `m = 6`) -/

/-- `F_64 = F_2[x]/(x^6 + x + 1)` represented as `Fin 64`, with fast discrete-log multiplication. -/
abbrev GF64 := Fin 64

/-- Fast O(1) match lookup for `exp64` (avoids linear list traversal in kernel reduction). -/
def exp64Val (i : Nat) : Nat :=
  match i with
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 3 | 7 => 6
  | 8 => 12 | 9 => 24 | 10 => 48 | 11 => 35 | 12 => 5 | 13 => 10 | 14 => 20 | 15 => 40
  | 16 => 19 | 17 => 38 | 18 => 15 | 19 => 30 | 20 => 60 | 21 => 59 | 22 => 53 | 23 => 41
  | 24 => 17 | 25 => 34 | 26 => 7 | 27 => 14 | 28 => 28 | 29 => 56 | 30 => 51 | 31 => 37
  | 32 => 9 | 33 => 18 | 34 => 36 | 35 => 11 | 36 => 22 | 37 => 44 | 38 => 27 | 39 => 54
  | 40 => 47 | 41 => 29 | 42 => 58 | 43 => 55 | 44 => 45 | 45 => 25 | 46 => 50 | 47 => 39
  | 48 => 13 | 49 => 26 | 50 => 52 | 51 => 43 | 52 => 21 | 53 => 42 | 54 => 23 | 55 => 46
  | 56 => 31 | 57 => 62 | 58 => 63 | 59 => 61 | 60 => 57 | 61 => 49 | 62 => 33 | _ => 0

def log64Val (a : Nat) : Nat :=
  match a with
  | 1 => 0 | 2 => 1 | 3 => 6 | 4 => 2 | 5 => 12 | 6 => 7 | 7 => 26 | 8 => 3
  | 9 => 32 | 10 => 13 | 11 => 35 | 12 => 8 | 13 => 48 | 14 => 27 | 15 => 18 | 16 => 4
  | 17 => 24 | 18 => 33 | 19 => 16 | 20 => 14 | 21 => 52 | 22 => 36 | 23 => 54 | 24 => 9
  | 25 => 45 | 26 => 49 | 27 => 38 | 28 => 28 | 29 => 41 | 30 => 19 | 31 => 56 | 32 => 5
  | 33 => 62 | 34 => 25 | 35 => 11 | 36 => 34 | 37 => 31 | 38 => 17 | 39 => 47 | 40 => 15
  | 41 => 23 | 42 => 53 | 43 => 51 | 44 => 37 | 45 => 44 | 46 => 55 | 47 => 40 | 48 => 10
  | 49 => 61 | 50 => 46 | 51 => 30 | 52 => 50 | 53 => 22 | 54 => 39 | 55 => 43 | 56 => 29
  | 57 => 60 | 58 => 42 | 59 => 21 | 60 => 20 | 61 => 59 | 62 => 57 | 63 => 58 | _ => 0

def gf64Add (a b : GF64) : GF64 :=
  ⟨(a.val ^^^ b.val) % 64, Nat.mod_lt _ (by decide)⟩

def gf64Mul (a b : GF64) : GF64 :=
  if a.val = 0 ∨ b.val = 0 then 0
  else ⟨exp64Val ((log64Val a.val + log64Val b.val) % 63) % 64, Nat.mod_lt _ (by decide)⟩

def gf64Inv (a : GF64) : GF64 :=
  if a.val = 0 then 0
  else ⟨exp64Val ((63 - log64Val a.val) % 63) % 64, Nat.mod_lt _ (by decide)⟩

/-- Bit-level multiplication by `α = 2` in `F_64 = F_2[x]/(x^6 + x + 1)`. -/
def gf64MulAlpha (x : GF64) : GF64 :=
  let v := x.val * 2
  ⟨(if v ≥ 64 then v ^^^ 67 else v) % 64, Nat.mod_lt _ (by decide)⟩

theorem gf64_xor_lt (a b : GF64) : a.val ^^^ b.val < 64 := by
  exact Nat.xor_lt_two_pow (n := 6) a.isLt b.isLt

theorem gf64_add_comm (a b : GF64) : gf64Add a b = gf64Add b a := by
  apply Fin.ext; simp [gf64Add, Nat.xor_comm]

theorem gf64_add_assoc (a b c : GF64) : gf64Add (gf64Add a b) c = gf64Add a (gf64Add b c) := by
  apply Fin.ext
  have hab : a.val ^^^ b.val < 64 := gf64_xor_lt a b
  have hbc : b.val ^^^ c.val < 64 := gf64_xor_lt b c
  simp [gf64Add, Nat.mod_eq_of_lt hab, Nat.mod_eq_of_lt hbc, Nat.xor_assoc]

theorem gf64_zero_add (a : GF64) : gf64Add 0 a = a := by
  apply Fin.ext; simp [gf64Add, Nat.mod_eq_of_lt a.isLt]

theorem gf64_add_self (a : GF64) : gf64Add a a = 0 := by
  apply Fin.ext; simp [gf64Add]

theorem gf64_exp_lt : ∀ i : Fin 63, exp64Val i.val < 64 := by decide
theorem gf64_exp_ne0 : ∀ i : Fin 63, exp64Val i.val ≠ 0 := by decide
theorem gf64_log_lt : ∀ a : GF64, log64Val a.val < 63 := by decide
theorem gf64_log_exp : ∀ i : Fin 63, log64Val (exp64Val i.val) = i.val := by decide
theorem gf64_exp_log : ∀ a : GF64, a.val ≠ 0 → exp64Val (log64Val a.val) = a.val := by decide

theorem gf64_mul_comm (a b : GF64) : gf64Mul a b = gf64Mul b a := by
  unfold gf64Mul
  by_cases ha : a.val = 0
  · simp [ha]
  · by_cases hb : b.val = 0
    · simp [hb]
    · simp [ha, hb, Nat.add_comm]

theorem gf64_mul_assoc (a b c : GF64) : gf64Mul (gf64Mul a b) c = gf64Mul a (gf64Mul b c) := by
  unfold gf64Mul
  by_cases ha : a.val = 0
  · simp [ha]
  · by_cases hb : b.val = 0
    · simp [hb]
    · by_cases hc : c.val = 0
      · simp [hc]
      · have hab_idx : (log64Val a.val + log64Val b.val) % 63 < 63 := Nat.mod_lt _ (by decide)
        have hbc_idx : (log64Val b.val + log64Val c.val) % 63 < 63 := Nat.mod_lt _ (by decide)
        have hab_lt : exp64Val ((log64Val a.val + log64Val b.val) % 63) < 64 :=
          gf64_exp_lt ⟨_, hab_idx⟩
        have hbc_lt : exp64Val ((log64Val b.val + log64Val c.val) % 63) < 64 :=
          gf64_exp_lt ⟨_, hbc_idx⟩
        have hab_ne0 : exp64Val ((log64Val a.val + log64Val b.val) % 63) ≠ 0 :=
          gf64_exp_ne0 ⟨_, hab_idx⟩
        have hbc_ne0 : exp64Val ((log64Val b.val + log64Val c.val) % 63) ≠ 0 :=
          gf64_exp_ne0 ⟨_, hbc_idx⟩
        simp only [ha, hb, hc, or_self, ↓reduceIte, Nat.mod_eq_of_lt hab_lt, Nat.mod_eq_of_lt hbc_lt,
          hab_ne0, hbc_ne0]
        have hlog_ab := gf64_log_exp ⟨_, hab_idx⟩
        have hlog_bc := gf64_log_exp ⟨_, hbc_idx⟩
        apply Fin.ext
        dsimp only
        rw [hlog_ab, hlog_bc]
        have hmod : ((log64Val a.val + log64Val b.val) % 63 + log64Val c.val) % 63 =
                    (log64Val a.val + (log64Val b.val + log64Val c.val) % 63) % 63 := by
          omega
        rw [hmod]

theorem gf64_one_mul : ∀ a : GF64, gf64Mul 1 a = a := by decide

theorem gf64_mul_inv : ∀ a : GF64, a ≠ 0 → gf64Mul a (gf64Inv a) = 1 := by decide

theorem gf64_mulAlpha_eq : ∀ x : GF64, gf64Mul 2 x = gf64MulAlpha x := by decide

theorem gf64_mulAlpha_add : ∀ b c : GF64,
    gf64MulAlpha (gf64Add b c) = gf64Add (gf64MulAlpha b) (gf64MulAlpha c) := by decide

theorem gf64_powAlpha_add (k : Nat) (b c : GF64) :
    gf64Mul ⟨exp64Val (k % 63) % 64, Nat.mod_lt _ (by decide)⟩ (gf64Add b c) =
    gf64Add (gf64Mul ⟨exp64Val (k % 63) % 64, Nat.mod_lt _ (by decide)⟩ b)
            (gf64Mul ⟨exp64Val (k % 63) % 64, Nat.mod_lt _ (by decide)⟩ c) := by
  induction k with
  | zero =>
    have h1 : (⟨exp64Val (0 % 63) % 64, Nat.mod_lt _ (by decide)⟩ : GF64) = 1 := by decide
    rw [h1, gf64_one_mul, gf64_one_mul, gf64_one_mul]
  | succ m ih =>
    have hstep : (⟨exp64Val ((m + 1) % 63) % 64, Nat.mod_lt _ (by decide)⟩ : GF64) =
        gf64Mul 2 ⟨exp64Val (m % 63) % 64, Nat.mod_lt _ (by decide)⟩ := by
      have hfin : ∀ j : Fin 63,
          (⟨exp64Val ((j.val + 1) % 63) % 64, Nat.mod_lt _ (by decide)⟩ : GF64) =
          gf64Mul 2 ⟨exp64Val j.val % 64, Nat.mod_lt _ (by decide)⟩ := by decide
      have hmod : (m + 1) % 63 = (m % 63 + 1) % 63 := by omega
      rw [hmod]
      exact hfin ⟨m % 63, Nat.mod_lt _ (by decide)⟩
    rw [hstep, gf64_mul_assoc, gf64_mul_assoc, gf64_mul_assoc, ih,
        gf64_mulAlpha_eq, gf64_mulAlpha_eq, gf64_mulAlpha_eq, gf64_mulAlpha_add]

theorem gf64_left_distrib (a b c : GF64) :
    gf64Mul a (gf64Add b c) = gf64Add (gf64Mul a b) (gf64Mul a c) := by
  by_cases ha : a.val = 0
  · have ha0 : a = 0 := Fin.ext ha
    subst ha0
    simp [gf64Mul, gf64Add]
  · have ha_eq : a = ⟨exp64Val (log64Val a.val % 63) % 64, Nat.mod_lt _ (by decide)⟩ := by
      apply Fin.ext
      show a.val = exp64Val (log64Val a.val % 63) % 64
      have hlt := gf64_log_lt a
      have hexp := gf64_exp_log a ha
      rw [Nat.mod_eq_of_lt hlt, hexp, Nat.mod_eq_of_lt a.isLt]
    conv => lhs; lhs; rw [ha_eq]
    conv => rhs; lhs; lhs; rw [ha_eq]
    conv => rhs; rhs; lhs; rw [ha_eq]
    exact gf64_powAlpha_add (log64Val a.val) b c

instance : Char2Field GF64 where
  zero := 0
  one := 1
  add := gf64Add
  mul := gf64Mul
  inv := gf64Inv
  add_comm := gf64_add_comm
  add_assoc := gf64_add_assoc
  zero_add := gf64_zero_add
  add_self := gf64_add_self
  mul_comm := gf64_mul_comm
  mul_assoc := gf64_mul_assoc
  one_mul := gf64_one_mul
  left_distrib := gf64_left_distrib
  zero_ne_one := by decide
  mul_inv := gf64_mul_inv

/-- Subiaco o-polynomial values `f(t)` for `t ∈ F_64` (`d = α = 2`), via O(1) match. -/
def f64Val (t : Nat) : Nat :=
  match t with
  | 0 => 0 | 1 => 1 | 2 => 20 | 3 => 44 | 4 => 57 | 5 => 15 | 6 => 7 | 7 => 12
  | 8 => 52 | 9 => 48 | 10 => 28 | 11 => 43 | 12 => 51 | 13 => 59 | 14 => 9 | 15 => 56
  | 16 => 61 | 17 => 6 | 18 => 58 | 19 => 4 | 20 => 27 | 21 => 18 | 22 => 32 | 23 => 34
  | 24 => 36 | 25 => 35 | 26 => 17 | 27 => 14 | 28 => 19 | 29 => 47 | 30 => 38 | 31 => 30
  | 32 => 42 | 33 => 10 | 34 => 21 | 35 => 45 | 36 => 11 | 37 => 29 | 38 => 31 | 39 => 26
  | 40 => 22 | 41 => 55 | 42 => 62 | 43 => 3 | 44 => 25 | 45 => 49 | 46 => 53 | 47 => 60
  | 48 => 16 | 49 => 63 | 50 => 54 | 51 => 24 | 52 => 40 | 53 => 33 | 54 => 50 | 55 => 8
  | 56 => 2 | 57 => 39 | 58 => 23 | 59 => 5 | 60 => 41 | 61 => 46 | 62 => 37 | 63 => 13 | _ => 0

def f64 (t : GF64) : GF64 :=
  ⟨f64Val t.val % 64, Nat.mod_lt _ (by decide)⟩

def f64InvVal (t : Nat) : Nat :=
  match t with
  | 0 => 0 | 1 => 1 | 2 => 56 | 3 => 43 | 4 => 19 | 5 => 59 | 6 => 17 | 7 => 6
  | 8 => 55 | 9 => 14 | 10 => 33 | 11 => 36 | 12 => 7 | 13 => 63 | 14 => 27 | 15 => 5
  | 16 => 48 | 17 => 26 | 18 => 21 | 19 => 28 | 20 => 2 | 21 => 34 | 22 => 40 | 23 => 58
  | 24 => 51 | 25 => 44 | 26 => 39 | 27 => 20 | 28 => 10 | 29 => 37 | 30 => 31 | 31 => 38
  | 32 => 22 | 33 => 53 | 34 => 23 | 35 => 25 | 36 => 24 | 37 => 62 | 38 => 30 | 39 => 57
  | 40 => 52 | 41 => 60 | 42 => 32 | 43 => 11 | 44 => 3 | 45 => 35 | 46 => 61 | 47 => 29
  | 48 => 9 | 49 => 45 | 50 => 54 | 51 => 12 | 52 => 8 | 53 => 46 | 54 => 50 | 55 => 41
  | 56 => 15 | 57 => 4 | 58 => 18 | 59 => 13 | 60 => 47 | 61 => 16 | 62 => 42 | 63 => 49 | _ => 0

/-- Explicit nonzero column multipliers `u ∈ (F_64^*)^66` (61 of 66 entries are `1`!). -/
def u64 (j : Fin 66) : GF64 :=
  match j.val with
  | 0 => 40 | 1 => 26 | 2 => 46 | 3 => 38 | 4 => 59 | _ => 1

def P64 (j : Fin 66) (r : Fin 3) : GF64 :=
  if h : j.val < 64 then
    match r with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => ⟨j.val, h⟩
    | ⟨2, _⟩ => f64 ⟨j.val, h⟩
  else if j.val = 64 then
    match r with
    | ⟨1, _⟩ => 1
    | _ => 0
  else
    match r with
    | ⟨2, _⟩ => 1
    | _ => 0

def G64 (r : Fin 3) (j : Fin 66) : GF64 :=
  gf64Mul (u64 j) (P64 j r)

/-- Fast tail-recursive dot product equal to `cSumFin` on `GF64`. -/
def cSumTail {F : Type} [DecidableEq F] [Char2Field F] (acc : F) : List F → F
  | [] => acc
  | a :: t => cSumTail (Char2Field.add acc a) t

theorem cSumTail_eq {F : Type} [DecidableEq F] [Char2Field F] (acc : F) (l : List F) :
    cSumTail acc l = Char2Field.add acc (cSum l) := by
  induction l generalizing acc with
  | nil => simp [cSumTail, cSum, cAdd_zero]
  | cons a t ih =>
    simp only [cSumTail, cSum_cons, ih, Char2Field.add_assoc]

theorem cSum_eq_tail {F : Type} [DecidableEq F] [Char2Field F] (l : List F) :
    cSum l = cSumTail Char2Field.zero l := by
  rw [cSumTail_eq, Char2Field.zero_add]

def dot64Rec (r1 r2 : Fin 3) : Nat → GF64 → GF64
  | 0, acc => acc
  | n + 1, acc =>
    if h : n < 66 then
      dot64Rec r1 r2 n (gf64Add acc (gf64Mul (G64 r1 ⟨n, h⟩) (G64 r2 ⟨n, h⟩)))
    else acc

theorem cSumFin_eq_foldl66 (g : Fin 66 → GF64) :
    cSumFin g = (List.finRange 66).foldl (fun acc j => gf64Add acc (g j)) 0 := by
  unfold cSumFin
  rw [cSum_eq_tail]
  have hgen : ∀ (acc : GF64) (l : List (Fin 66)),
      cSumTail acc (l.map g) = l.foldl (fun a j => gf64Add a (g j)) acc := by
    intro acc l
    induction l generalizing acc with
    | nil => rfl
    | cons j t ih => exact ih (gf64Add acc (g j))
  exact hgen 0 (List.finRange 66)

set_option maxRecDepth 2048 in
/-- **Theorem 1.4a:** The explicit `[66, 3]_64` code `G64` is Euclidean self-orthogonal (`G64 G64^T = 0`). -/
theorem G64_self_orthogonal :
    ∀ r1 r2 : Fin 3, cSumFin (fun j : Fin 66 => Char2Field.mul (G64 r1 j) (G64 r2 j)) = (0 : GF64) := by
  intro r1 r2
  rw [cSumFin_eq_foldl66]
  have hcheck : ∀ a b : Fin 3,
      (List.finRange 66).foldl (fun acc j => gf64Add acc (gf64Mul (G64 a j) (G64 b j))) 0 = 0 := by
    decide
  exact hcheck r1 r2

/-- Slope map `b ↦ (f64 b + f64 a) * (b + a)⁻¹` for `a ≠ b` in `F_64`. -/
def slope64 (a b : GF64) : GF64 :=
  gf64Mul (gf64Add (f64 b) (f64 a)) (gf64Inv (gf64Add b a))

/-- Pure-`Nat` slope function (zero `Fin` proof-term overhead in kernel reduction). -/
def slope64Nat (a b : Nat) : Nat :=
  let num := f64Val b ^^^ f64Val a
  let den := b ^^^ a
  if num = 0 ∨ den = 0 then 0
  else exp64Val ((log64Val num + (63 - log64Val den) % 63) % 63)

theorem slope64_val_eq (a b : GF64) : (slope64 a b).val = slope64Nat a.val b.val := by
  have h1 : ∀ x y : GF64, (gf64Add x y).val = x.val ^^^ y.val := fun x y => by
    simp [gf64Add, Nat.mod_eq_of_lt (gf64_xor_lt x y)]
  have hf_lt : ∀ x : GF64, f64Val x.val < 64 := by decide
  have hf_eq : ∀ x : GF64, (f64 x).val = f64Val x.val := fun x => by
    simp [f64, Nat.mod_eq_of_lt (hf_lt x)]
  have hmul_val : ∀ x y : GF64, (gf64Mul x y).val =
      if x.val = 0 ∨ y.val = 0 then 0 else exp64Val ((log64Val x.val + log64Val y.val) % 63) := by
    intro x y
    unfold gf64Mul
    by_cases h : x.val = 0 ∨ y.val = 0
    · simp only [h, ↓reduceIte]; rfl
    · simp only [h, ↓reduceIte]
      exact Nat.mod_eq_of_lt (gf64_exp_lt ⟨_, Nat.mod_lt _ (by decide)⟩)
  have hinv_val : ∀ x : GF64, (gf64Inv x).val =
      if x.val = 0 then 0 else exp64Val ((63 - log64Val x.val) % 63) := by
    intro x
    unfold gf64Inv
    by_cases h : x.val = 0
    · simp only [h, ↓reduceIte]; rfl
    · simp only [h, ↓reduceIte]
      exact Nat.mod_eq_of_lt (gf64_exp_lt ⟨_, Nat.mod_lt _ (by decide)⟩)
  unfold slope64 slope64Nat
  rw [hmul_val, hinv_val, h1, h1, hf_eq, hf_eq]
  by_cases hden : b.val ^^^ a.val = 0
  · simp [hden]
  · have hidx : (63 - log64Val (b.val ^^^ a.val)) % 63 < 63 := Nat.mod_lt _ (by decide)
    have hinv_ne0 : exp64Val ((63 - log64Val (b.val ^^^ a.val)) % 63) ≠ 0 := gf64_exp_ne0 ⟨_, hidx⟩
    have hlog_inv : log64Val (exp64Val ((63 - log64Val (b.val ^^^ a.val)) % 63)) =
        (63 - log64Val (b.val ^^^ a.val)) % 63 := gf64_log_exp ⟨_, hidx⟩
    simp only [hden, ↓reduceIte, hinv_ne0, or_false, hlog_inv]

/-- Bitmask loop over `b = 0 .. n-1` using `slope64Nat`. -/
def maskRange64 (a : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => maskRange64 a n (if n = a then acc else acc ||| (1 <<< slope64Nat a n))

theorem testBit_maskRange64 (a n acc y : Nat) :
    (maskRange64 a n acc).testBit y = true →
    acc.testBit y = true ∨ ∃ b : Nat, b < n ∧ b ≠ a ∧ slope64Nat a b = y := by
  induction n generalizing acc with
  | zero => intro h; exact Or.inl h
  | succ k ih =>
    intro h
    rcases ih _ h with hacc | ⟨b', hb', hne, heq⟩
    · by_cases hka : k = a
      · simp only [hka, ↓reduceIte] at hacc
        exact Or.inl hacc
      · simp only [hka, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at hacc
        rcases hacc with h1 | h2
        · exact Or.inl h1
        · right
          have hy : slope64Nat a k = y := by
            rw [Nat.testBit_shiftLeft] at h2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
            have hbit : (1 : Nat).testBit (y - slope64Nat a k) = true := h2.2
            have h0 : y - slope64Nat a k = 0 := by
              cases hdiff : y - slope64Nat a k with
              | zero => rfl
              | succ m =>
                rw [hdiff] at hbit
                have hzero : (1 : Nat).testBit (m + 1) = false := by
                  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
                  have hge : 2 ^ (m + 1) ≥ 2 := by
                    have h1 : 2 ^ m ≥ 1 := Nat.one_le_pow m 2 (by decide)
                    rw [Nat.pow_succ]; omega
                  have hdiv : 1 / 2 ^ (m + 1) = 0 := Nat.div_eq_of_lt (by omega)
                  rw [hdiv]
                rw [hzero] at hbit; cases hbit
            omega
          exact ⟨k, Nat.lt_succ_self k, hka, hy⟩
    · exact Or.inr ⟨b', Nat.lt_succ_of_lt hb', hne, heq⟩

def checkMasksRange (lo : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => (maskRange64 (lo + k) 64 0 == (1 <<< 64) - 2) && checkMasksRange lo k

theorem checkMasksRange_sound (lo k a : Nat) (h : checkMasksRange lo k = true)
    (hlo : lo ≤ a) (hhi : a < lo + k) :
    maskRange64 a 64 0 = (1 <<< 64) - 2 := by
  induction k with
  | zero => omega
  | succ m ih =>
    simp only [checkMasksRange, Bool.and_eq_true, beq_iff_eq] at h
    by_cases ha : a = lo + m
    · subst ha; exact h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
theorem slope64_masks_0 : checkMasksRange 0 16 = true := by decide

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
theorem slope64_masks_1 : checkMasksRange 16 16 = true := by decide

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
theorem slope64_masks_2 : checkMasksRange 32 16 = true := by decide

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
theorem slope64_masks_3 : checkMasksRange 48 16 = true := by decide

theorem slope64_mask_all (a : Nat) (ha : a < 64) :
    maskRange64 a 64 0 = (1 <<< 64) - 2 := by
  by_cases h1 : a < 16
  · exact checkMasksRange_sound 0 16 a slope64_masks_0 (by omega) h1
  · by_cases h2 : a < 32
    · exact checkMasksRange_sound 16 16 a slope64_masks_1 (by omega) h2
    · by_cases h3 : a < 48
      · exact checkMasksRange_sound 32 16 a slope64_masks_2 (by omega) h3
      · exact checkMasksRange_sound 48 16 a slope64_masks_3 (by omega) ha

theorem slope64_surjective (a y : GF64) (hy : y ≠ 0) :
    ∃ b : GF64, b ≠ a ∧ slope64 a b = y := by
  have hmask : maskRange64 a.val 64 0 = (1 <<< 64) - 2 :=
    slope64_mask_all a.val a.isLt
  have hbit : ((1 <<< 64) - 2).testBit y.val = true := by
    have hy_pos : y.val ≠ 0 := fun h0 => hy (Fin.ext h0)
    have hchk : ∀ k : Fin 64, k.val ≠ 0 → ((1 <<< 64) - 2).testBit k.val = true := by decide
    exact hchk y hy_pos
  rw [← hmask] at hbit
  rcases testBit_maskRange64 a.val 64 0 y.val hbit with h0 | ⟨b, hb_lt, hne, heq⟩
  · simp at h0
  · refine ⟨⟨b, hb_lt⟩, fun h => hne (congrArg Fin.val h), ?_⟩
    apply Fin.ext
    rw [slope64_val_eq]
    exact heq

theorem nodup_le_of_sub {α : Type} [DecidableEq α] (l1 l2 : List α)
    (h1 : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.nodup_cons.mp h1
    have ham : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have her : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ham]
      have hp : l2.length ≥ 1 := List.length_pos_of_mem ham
      omega
    have hle := ih (l2.erase a) ht (fun x hx =>
      (List.mem_erase_of_ne (fun he : x = a => ha (he ▸ hx))).mpr (hsub x (List.mem_cons_of_mem a hx)))
    simp only [List.length_cons]; omega

theorem inj_of_surj_on_list {α β : Type} [DecidableEq α] [DecidableEq β]
    (dom : List α) (cod : List β) (g : α → β)
    (hcod_nd : cod.Nodup) (hlen : dom.length = cod.length)
    (hsurj : ∀ y ∈ cod, ∃ x ∈ dom, g x = y) :
    ∀ x1 ∈ dom, ∀ x2 ∈ dom, x1 ≠ x2 → g x1 ≠ g x2 := by
  intro x1 hx1 x2 hx2 hne heq
  -- Erase x1 from dom: every y ∈ cod still has a preimage in dom.erase x1!
  let dom' := dom.erase x1
  have hdom'_len : dom'.length + 1 = dom.length := by
    rw [List.length_erase_of_mem hx1]
    have hp : dom.length ≥ 1 := List.length_pos_of_mem hx1
    omega
  have hsub : ∀ y ∈ cod, y ∈ dom'.map g := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hsurj y hy
    apply List.mem_map.mpr
    by_cases hxx1 : x = x1
    · subst hxx1
      exact ⟨x2, (List.mem_erase_of_ne hne.symm).mpr hx2, heq.symm⟩
    · exact ⟨x, (List.mem_erase_of_ne hxx1).mpr hx, rfl⟩
  have hle : cod.length ≤ (dom'.map g).length := nodup_le_of_sub cod (dom'.map g) hcod_nd hsub
  simp only [List.length_map] at hle
  omega

theorem slope64_inj (a b c : GF64) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    slope64 a b ≠ slope64 a c := by
  let dom := (List.finRange 64).erase a
  let cod := (List.finRange 64).erase (0 : GF64)
  have hdom_len : dom.length = 63 := by
    rw [List.length_erase_of_mem (List.mem_finRange a), List.length_finRange]
  have hcod_len : cod.length = 63 := by
    rw [List.length_erase_of_mem (List.mem_finRange (0 : GF64)), List.length_finRange]
  have hcod_nd : cod.Nodup := (List.nodup_finRange 64).erase (0 : GF64)
  have hsurj : ∀ y ∈ cod, ∃ x ∈ dom, slope64 a x = y := by
    intro y hy
    have hy0 : y ≠ 0 := by
      intro h0; subst h0
      have hmem := hy
      -- 0 ∉ (finRange 64).erase 0
      have hnd := List.nodup_finRange 64
      have hnot : (0 : GF64) ∉ (List.finRange 64).erase (0 : GF64) := by
        have hgen : ∀ (l : List GF64) (z : GF64), l.Nodup → z ∉ l.erase z := by
          intro l z hl
          induction l with
          | nil => simp
          | cons u t ih =>
            have ⟨hu, ht⟩ := List.nodup_cons.mp hl
            by_cases huz : u = z
            · subst huz; simp [List.erase_cons_head, hu]
            · have hb : (u == z) = false := beq_false_of_ne huz
              have her : (u :: t).erase z = u :: t.erase z := by simp [hb]
              rw [her, List.mem_cons]
              intro hm; rcases hm with h1 | h2
              · exact huz h1.symm
              · exact ih ht h2
        exact hgen _ _ hnd
      exact hnot hmem
    obtain ⟨x, hxa, hxy⟩ := slope64_surjective a y hy0
    exact ⟨x, (List.mem_erase_of_ne hxa).mpr (List.mem_finRange x), hxy⟩
  exact inj_of_surj_on_list dom cod (slope64 a) hcod_nd (by rw [hdom_len, hcod_len]) hsurj
    b ((List.mem_erase_of_ne hab.symm).mpr (List.mem_finRange b))
    c ((List.mem_erase_of_ne hac.symm).mpr (List.mem_finRange c)) hbc

theorem f64_inj : ∀ a b : GF64, a ≠ b → f64 a ≠ f64 b := by
  have hinv : ∀ t : GF64, f64InvVal (f64 t).val = t.val := by decide
  intro a b hab hfeq
  apply hab
  apply Fin.ext
  rw [← hinv a, ← hinv b, hfeq]

theorem u64_ne_zero : ∀ j : Fin 66, u64 j ≠ (0 : GF64) := by decide

/-- **Theorem 1.4b:** All `C(66, 3) = 45,760` maximal 3×3 minors of `G64` are nonzero! -/
theorem G64_mds :
    ∀ i j k : Fin 66, i < j → j < k →
      det3 (fun r => G64 r i) (fun r => G64 r j) (fun r => G64 r k) ≠ (0 : GF64) := by
  intro i j k hij hjk
  change det3 (fun r => Char2Field.mul (u64 i) (P64 i r))
              (fun r => Char2Field.mul (u64 j) (P64 j r))
              (fun r => Char2Field.mul (u64 k) (P64 k r)) ≠ (0 : GF64)
  rw [det3_scale]
  apply cMul_ne_zero (cMul_ne_zero (cMul_ne_zero (u64_ne_zero i) (u64_ne_zero j)) (u64_ne_zero k))
  -- Split by whether i, j, k < 64 (since i < j < k < 66, i < 64 always!)
  have hi64 : i.val < 64 := by omega
  by_cases hj64 : j.val < 64
  · by_cases hk64 : k.val < 64
    · -- All 3 affine points: (1, a, f64 a), (1, b, f64 b), (1, c, f64 c)
      let a : GF64 := ⟨i.val, hi64⟩
      let b : GF64 := ⟨j.val, hj64⟩
      let c : GF64 := ⟨k.val, hk64⟩
      have hab : a ≠ b := fun h => Nat.ne_of_lt hij (congrArg (fun x : GF64 => x.val) h)
      have hac : a ≠ c := fun h => Nat.ne_of_lt (Nat.lt_trans hij hjk) (congrArg (fun x : GF64 => x.val) h)
      have hbc : b ≠ c := fun h => Nat.ne_of_lt hjk (congrArg (fun x : GF64 => x.val) h)
      intro hdet
      have hba : gf64Add b a ≠ 0 := fun h => hab (cAdd_eq_zero_iff.mp h).symm
      have hca : gf64Add c a ≠ 0 := fun h => hac (cAdd_eq_zero_iff.mp h).symm
      have hdet_eq : det3 (P64 i) (P64 j) (P64 k) =
          gf64Add (gf64Mul (gf64Add b a) (gf64Add (f64 c) (f64 a)))
                  (gf64Mul (gf64Add c a) (gf64Add (f64 b) (f64 a))) := by
        unfold det3 P64
        simp only [hi64, hj64, hk64, ↓reduceDIte]
        change Char2Field.add
            (Char2Field.add (Char2Field.mul Char2Field.one (Char2Field.add (Char2Field.mul b (f64 c)) (Char2Field.mul (f64 b) c)))
                            (Char2Field.mul Char2Field.one (Char2Field.add (Char2Field.mul a (f64 c)) (Char2Field.mul (f64 a) c))))
            (Char2Field.mul Char2Field.one (Char2Field.add (Char2Field.mul a (f64 b)) (Char2Field.mul (f64 a) b))) =
          Char2Field.add (Char2Field.mul (Char2Field.add b a) (Char2Field.add (f64 c) (f64 a)))
                         (Char2Field.mul (Char2Field.add c a) (Char2Field.add (f64 b) (f64 a)))
        simp only [Char2Field.one_mul]
        rw [Char2Field.left_distrib, Char2Field.left_distrib,
            cRight_distrib, cRight_distrib, cRight_distrib, cRight_distrib]
        have hc1 : Char2Field.mul (f64 b) c = Char2Field.mul c (f64 b) := Char2Field.mul_comm _ _
        have hc2 : Char2Field.mul (f64 a) c = Char2Field.mul c (f64 a) := Char2Field.mul_comm _ _
        have hc3 : Char2Field.mul (f64 a) b = Char2Field.mul b (f64 a) := Char2Field.mul_comm _ _
        rw [hc1, hc2, hc3]
        let x1 := Char2Field.mul b (f64 c)
        let x2 := Char2Field.mul c (f64 b)
        let x3 := Char2Field.mul a (f64 c)
        let x4 := Char2Field.mul c (f64 a)
        let x5 := Char2Field.mul a (f64 b)
        let x6 := Char2Field.mul b (f64 a)
        let x7 := Char2Field.mul a (f64 a)
        change Char2Field.add (Char2Field.add (Char2Field.add x1 x2) (Char2Field.add x3 x4)) (Char2Field.add x5 x6) =
               Char2Field.add (Char2Field.add (Char2Field.add x1 x3) (Char2Field.add x6 x7))
                              (Char2Field.add (Char2Field.add x2 x5) (Char2Field.add x4 x7))
        have hrhs : Char2Field.add (Char2Field.add (Char2Field.add x1 x3) (Char2Field.add x6 x7))
                                   (Char2Field.add (Char2Field.add x2 x5) (Char2Field.add x4 x7)) =
                    Char2Field.add (Char2Field.add (Char2Field.add x1 x3) x6)
                                   (Char2Field.add (Char2Field.add x2 x5) x4) := by
          calc
            Char2Field.add (Char2Field.add (Char2Field.add x1 x3) (Char2Field.add x6 x7))
                           (Char2Field.add (Char2Field.add x2 x5) (Char2Field.add x4 x7))
              = Char2Field.add (Char2Field.add (Char2Field.add (Char2Field.add x1 x3) x6) x7)
                               (Char2Field.add (Char2Field.add (Char2Field.add x2 x5) x4) x7) := by
                  rw [← Char2Field.add_assoc (Char2Field.add x1 x3), ← Char2Field.add_assoc (Char2Field.add x2 x5)]
            _ = Char2Field.add (Char2Field.add (Char2Field.add x1 x3) x6)
                               (Char2Field.add x7 (Char2Field.add (Char2Field.add (Char2Field.add x2 x5) x4) x7)) :=
                  Char2Field.add_assoc _ _ _
            _ = Char2Field.add (Char2Field.add (Char2Field.add x1 x3) x6)
                               (Char2Field.add (Char2Field.add (Char2Field.add (Char2Field.add x2 x5) x4) x7) x7) := by
                  rw [Char2Field.add_comm x7]
            _ = Char2Field.add (Char2Field.add (Char2Field.add x1 x3) x6)
                               (Char2Field.add (Char2Field.add (Char2Field.add x2 x5) x4) (Char2Field.add x7 x7)) := by
                  rw [Char2Field.add_assoc (Char2Field.add (Char2Field.add x2 x5) x4)]
            _ = Char2Field.add (Char2Field.add (Char2Field.add x1 x3) x6)
                               (Char2Field.add (Char2Field.add x2 x5) x4) := by
                  rw [Char2Field.add_self, cAdd_zero]
        rw [hrhs]
        calc
          Char2Field.add (Char2Field.add (Char2Field.add x1 x2) (Char2Field.add x3 x4)) (Char2Field.add x5 x6)
            = Char2Field.add (Char2Field.add (Char2Field.add x1 x3) (Char2Field.add x2 x4)) (Char2Field.add x5 x6) := by
                congr 1
                rw [Char2Field.add_assoc x1, ← Char2Field.add_assoc x2 x3 x4,
                    Char2Field.add_comm x2 x3, Char2Field.add_assoc x3 x2 x4, ← Char2Field.add_assoc x1]
          _ = Char2Field.add (Char2Field.add (Char2Field.add x1 x3) (Char2Field.add (Char2Field.add x2 x4) x5)) x6 := by
                rw [← Char2Field.add_assoc (Char2Field.add (Char2Field.add x1 x3) (Char2Field.add x2 x4)),
                    Char2Field.add_assoc (Char2Field.add x1 x3)]
          _ = Char2Field.add (Char2Field.add (Char2Field.add x1 x3) x6) (Char2Field.add (Char2Field.add x2 x4) x5) := by
                rw [Char2Field.add_assoc (Char2Field.add x1 x3),
                    Char2Field.add_comm (Char2Field.add (Char2Field.add x2 x4) x5) x6,
                    ← Char2Field.add_assoc (Char2Field.add x1 x3)]
          _ = Char2Field.add (Char2Field.add (Char2Field.add x1 x3) x6) (Char2Field.add (Char2Field.add x2 x5) x4) := by
                congr 1
                rw [Char2Field.add_assoc x2, Char2Field.add_comm x4 x5, ← Char2Field.add_assoc x2]
      rw [hdet_eq] at hdet
      have heq := cAdd_eq_zero_iff.mp hdet
      apply slope64_inj a b c hab hac hbc
      unfold slope64
      apply cMul_left_cancel hba
      apply cMul_left_cancel hca
      change Char2Field.mul (gf64Add c a) (Char2Field.mul (gf64Add b a)
               (Char2Field.mul (gf64Add (f64 b) (f64 a)) (Char2Field.inv (gf64Add b a)))) =
             Char2Field.mul (gf64Add c a) (Char2Field.mul (gf64Add b a)
               (Char2Field.mul (gf64Add (f64 c) (f64 a)) (Char2Field.inv (gf64Add c a))))
      calc
        Char2Field.mul (gf64Add c a) (Char2Field.mul (gf64Add b a)
          (Char2Field.mul (gf64Add (f64 b) (f64 a)) (Char2Field.inv (gf64Add b a))))
          = Char2Field.mul (gf64Add c a) (gf64Add (f64 b) (f64 a)) := by
              congr 1
              rw [Char2Field.mul_comm (gf64Add (f64 b) (f64 a)), ← Char2Field.mul_assoc,
                  Char2Field.mul_inv _ hba, Char2Field.one_mul]
        _ = Char2Field.mul (gf64Add b a) (gf64Add (f64 c) (f64 a)) := heq.symm
        _ = Char2Field.mul (gf64Add c a) (Char2Field.mul (gf64Add b a)
              (Char2Field.mul (gf64Add (f64 c) (f64 a)) (Char2Field.inv (gf64Add c a)))) := by
              rw [← Char2Field.mul_assoc, Char2Field.mul_comm (gf64Add c a) (gf64Add b a),
                  Char2Field.mul_assoc (gf64Add b a) (gf64Add c a),
                  Char2Field.mul_comm (gf64Add (f64 c) (f64 a)) (Char2Field.inv (gf64Add c a)),
                  ← Char2Field.mul_assoc (gf64Add c a), Char2Field.mul_inv _ hca, Char2Field.one_mul]
    · -- i, j < 64 and k ∈ {64, 65}
      let a : GF64 := ⟨i.val, hi64⟩
      let b : GF64 := ⟨j.val, hj64⟩
      have hab : a ≠ b := fun h => Nat.ne_of_lt hij (congrArg (fun x : GF64 => x.val) h)
      by_cases hk64e : k.val = 64
      · -- det3 = f64 b + f64 a ≠ 0
        have hval : det3 (P64 i) (P64 j) (P64 k) = Char2Field.add (f64 b) (f64 a) := by
          unfold det3 P64
          simp only [hi64, hj64, hk64e, ↓reduceDIte, ↓reduceIte]
          change Char2Field.add
              (Char2Field.add (Char2Field.mul Char2Field.one (Char2Field.add (Char2Field.mul b Char2Field.zero) (Char2Field.mul (f64 b) Char2Field.one)))
                              (Char2Field.mul Char2Field.one (Char2Field.add (Char2Field.mul a Char2Field.zero) (Char2Field.mul (f64 a) Char2Field.one))))
              (Char2Field.mul Char2Field.zero (Char2Field.add (Char2Field.mul a (f64 b)) (Char2Field.mul (f64 a) b))) =
            Char2Field.add (f64 b) (f64 a)
          simp only [cMul_zero, cZero_mul, cMul_one, Char2Field.one_mul, Char2Field.zero_add, cAdd_zero]
        rw [hval]
        intro h0
        exact f64_inj a b hab (cAdd_eq_zero_iff.mp h0).symm
      · -- k = 65: det3 = b + a ≠ 0
        have hval : det3 (P64 i) (P64 j) (P64 k) = Char2Field.add b a := by
          unfold det3 P64
          simp only [hi64, hj64, hk64, hk64e, ↓reduceDIte, ↓reduceIte]
          change Char2Field.add
              (Char2Field.add (Char2Field.mul Char2Field.one (Char2Field.add (Char2Field.mul b Char2Field.one) (Char2Field.mul (f64 b) Char2Field.zero)))
                              (Char2Field.mul Char2Field.one (Char2Field.add (Char2Field.mul a Char2Field.one) (Char2Field.mul (f64 a) Char2Field.zero))))
              (Char2Field.mul Char2Field.zero (Char2Field.add (Char2Field.mul a (f64 b)) (Char2Field.mul (f64 a) b))) =
            Char2Field.add b a
          simp only [cMul_zero, cZero_mul, cMul_one, Char2Field.one_mul, cAdd_zero]
        rw [hval]
        intro h0
        exact hab (cAdd_eq_zero_iff.mp h0).symm
  · -- j = 64, k = 65: det3 = 1 ≠ 0
    have hj64e : j.val = 64 := by omega
    have hk64 : ¬ (k.val < 64) := by omega
    have hk64e : k.val ≠ 64 := by omega
    have hval : det3 (P64 i) (P64 j) (P64 k) = (1 : GF64) := by
      unfold det3 P64
      simp only [hi64, hj64e, hk64, hk64e, ↓reduceDIte, ↓reduceIte]
      change Char2Field.add
          (Char2Field.add (Char2Field.mul Char2Field.one (Char2Field.add (Char2Field.mul Char2Field.one Char2Field.one) (Char2Field.mul Char2Field.zero Char2Field.zero)))
                          (Char2Field.mul Char2Field.zero (Char2Field.add (Char2Field.mul ⟨i.val, hi64⟩ Char2Field.one) (Char2Field.mul (f64 ⟨i.val, hi64⟩) Char2Field.zero))))
          (Char2Field.mul Char2Field.zero (Char2Field.add (Char2Field.mul ⟨i.val, hi64⟩ Char2Field.zero) (Char2Field.mul (f64 ⟨i.val, hi64⟩) Char2Field.one))) =
        Char2Field.one
      simp only [cMul_zero, cZero_mul, cMul_one, cAdd_zero]
    rw [hval]
    decide

/-- **Theorem 1.4 (Counterexample to Conjecture 1 at `q = 64`):**
There exists a `64`-ary `[66, 3]` Euclidean self-orthogonal MDS code. -/
theorem conj1_disproof_q64 :
    ∃ G : Fin 3 → Fin 66 → GF64,
      (∀ r1 r2 : Fin 3, cSumFin (fun j => Char2Field.mul (G r1 j) (G r2 j)) = (0 : GF64)) ∧
      (∀ i j k : Fin 66, i < j → j < k →
        det3 (fun r => G r i) (fun r => G r j) (fun r => G r k) ≠ (0 : GF64)) :=
  ⟨G64, G64_self_orthogonal, G64_mds⟩

/-! ## 6. Exhaustive Verification of Regularity for `q = 4` and `q = 8` -/

/-- `F_4 = F_2[x]/(x^2 + x + 1)` represented as `Fin 4`. -/
abbrev GF4 := Fin 4

def gf4Add (a b : GF4) : GF4 := ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩
def gf4Mul (a b : GF4) : GF4 :=
  let r0 := if b.val % 2 = 1 then a.val else 0
  let a2 := a.val * 2
  let a1 := if a2 ≥ 4 then a2 ^^^ 7 else a2
  let r1 := if b.val / 2 = 1 then r0 ^^^ a1 else r0
  ⟨r1 % 4, Nat.mod_lt _ (by decide)⟩
def gf4Inv (a : GF4) : GF4 :=
  match a.val with | 1 => 1 | 2 => 3 | 3 => 2 | _ => 0

instance : Char2Field GF4 where
  zero := 0
  one := 1
  add := gf4Add
  mul := gf4Mul
  inv := gf4Inv
  add_comm := by decide
  add_assoc := by decide
  zero_add := by decide
  add_self := by decide
  mul_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv := by decide

/-- `F_8 = F_2[x]/(x^3 + x + 1)` represented as `Fin 8`. -/
abbrev GF8 := Fin 8

def gf8Add (a b : GF8) : GF8 := ⟨(a.val ^^^ b.val) % 8, Nat.mod_lt _ (by decide)⟩
def gf8Mul (a b : GF8) : GF8 :=
  let r0 := if b.val % 2 = 1 then a.val else 0
  let a1 := let v := a.val * 2; if v ≥ 8 then v ^^^ 11 else v
  let r1 := if (b.val / 2) % 2 = 1 then r0 ^^^ a1 else r0
  let a2 := let v := a1 * 2; if v ≥ 8 then v ^^^ 11 else v
  let r2 := if b.val / 4 = 1 then r1 ^^^ a2 else r1
  ⟨r2 % 8, Nat.mod_lt _ (by decide)⟩
def gf8Inv (a : GF8) : GF8 :=
  match a.val with | 1 => 1 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 2 | 6 => 3 | 7 => 4 | _ => 0

instance : Char2Field GF8 where
  zero := 0
  one := 1
  add := gf8Add
  mul := gf8Mul
  inv := gf8Inv
  add_comm := by decide
  add_assoc := by decide
  zero_add := by decide
  add_self := by decide
  mul_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv := by decide

/-- Normalized hyperoval point set in `PG(2, q)` determined by `f : Fin q → Fin q`
with `f 0 = 0`, `f 1 = 1`: `{(1, t, f t)} ∪ {(0, 1, 0), (0, 0, 1)}`. -/
def normPts8 (f : Fin 8 → GF8) (j : Fin 10) (r : Fin 3) : GF8 :=
  if h : j.val < 8 then
    match r with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => ⟨j.val, h⟩ | ⟨2, _⟩ => f ⟨j.val, h⟩
  else if j.val = 8 then
    match r with | ⟨1, _⟩ => 1 | _ => 0
  else
    match r with | ⟨2, _⟩ => 1 | _ => 0

/-- Fast o-polynomial hyperoval test for a bijection `f : GF8 → GF8` with `f 0 = 0, f 1 = 1`:
checks that for every `a ∈ GF8`, the 7 slopes `(f b + f a) * (b + a)⁻¹` (`b ≠ a`) cover all
7 nonzero elements of `GF8` (bitmask `0b11111110 = 254`). -/
def isHyperoval8Fast (f : GF8 → GF8) : Bool :=
  (List.finRange 8).all fun a =>
    let mask := (List.finRange 8).foldl (fun m b =>
      if b = a then m else m ||| (1 <<< (gf8Mul (gf8Add (f b) (f a)) (gf8Inv (gf8Add b a))).val)) 0
    mask == 254

/-- The 10 explicit regular conics (nucleus index + 6 quadratic coefficients) covering
all 10 normalized hyperovals in `PG(2, 8)`. -/
def conics8 : List (Fin 10 × (Fin 6 → GF8)) :=
  [ (2, fun r => match r.val with | 3 => 3 | 4 => 2 | 5 => 1 | _ => 0),
    (4, fun r => match r.val with | 3 => 5 | 4 => 4 | 5 => 1 | _ => 0),
    (3, fun r => match r.val with | 3 => 2 | 4 => 3 | 5 => 1 | _ => 0),
    (8, fun r => match r.val with | 1 => 1 | 4 => 1 | _ => 0),
    (0, fun r => match r.val with | 0 => 1 | 5 => 1 | _ => 0),
    (7, fun r => match r.val with | 3 => 6 | 4 => 7 | 5 => 1 | _ => 0),
    (6, fun r => match r.val with | 3 => 7 | 4 => 6 | 5 => 1 | _ => 0),
    (9, fun r => match r.val with | 2 => 1 | 3 => 1 | _ => 0),
    (5, fun r => match r.val with | 3 => 4 | 4 => 5 | 5 => 1 | _ => 0),
    (1, fun r => match r.val with | 3 => 1 | 4 => 1 | 5 => 1 | _ => 0) ]

def hasConic8 (f : GF8 → GF8) : Bool :=
  conics8.any fun (nuc, q) =>
    evalQuad q (normPts8 f nuc) != (0 : GF8) &&
    (List.finRange 10).all fun j => j == nuc || evalQuad q (normPts8 f j) == (0 : GF8)

/-- Recursive check over all permutations of `avail` using structural fuel `n`. -/
def checkAllPerms8 : Nat → List GF8 → List GF8 → Bool
  | 0, _, built =>
    let f : GF8 → GF8 := fun x =>
      match x.val with
      | 0 => 0
      | 1 => 1
      | k => built.getD (k - 2) 0
    !isHyperoval8Fast f || hasConic8 f
  | n + 1, avail, built =>
    avail.all fun x => checkAllPerms8 n (avail.erase x) (built ++ [x])

/-- **Theorem 1.2 (Exhaustive Regularity of All Hyperovals in `PG(2, 8)`):**
Every single one of the `6! = 720` normalized bijections `f : F_8 → F_8` (fixing `0, 1`)
that forms a hyperoval in `PG(2, 8)` is regular (lies on a conic plus its nucleus).
Combined with `regular_hyperoval_not_self_orthogonal`, no `[10, 3]_8` Euclidean
self-orthogonal MDS code exists. -/
theorem q8_all_normalized_hyperovals_regular :
    checkAllPerms8 6 ([2, 3, 4, 5, 6, 7] : List GF8) [] = true := by
  decide

/-- The unique normalized hyperoval in `PG(2, 4)` (`f(0)=0, f(1)=1, f(2)=3, f(3)=2`)
is regular with nucleus `(1, 0, 0)` and conic `X^2 + YZ = 0`. -/
def normPts4 (f : GF4 → GF4) (j : Fin 6) (r : Fin 3) : GF4 :=
  if h : j.val < 4 then
    match r with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => ⟨j.val, h⟩ | ⟨2, _⟩ => f ⟨j.val, h⟩
  else if j.val = 4 then
    match r with | ⟨1, _⟩ => 1 | _ => 0
  else
    match r with | ⟨2, _⟩ => 1 | _ => 0

def checkAllPerms4 : Nat → List GF4 → List GF4 → Bool
  | 0, _, built =>
    let f : GF4 → GF4 := fun x => match x.val with | 0 => 0 | 1 => 1 | k => built.getD (k - 2) 0
    let isHO := (List.finRange 6).all fun i =>
      (List.finRange 6).all fun j =>
        (List.finRange 6).all fun k =>
          !(i < j && j < k) || det3 (normPts4 f i) (normPts4 f j) (normPts4 f k) != (0 : GF4)
    let q : Fin 6 → GF4 := fun r => match r.val with | 0 => 1 | 5 => 1 | _ => 0
    let isReg := evalQuad q (normPts4 f 0) != (0 : GF4) &&
      (List.finRange 6).all fun j => j == (0 : Fin 6) || evalQuad q (normPts4 f j) == (0 : GF4)
    !isHO || isReg
  | n + 1, avail, built =>
    avail.all fun x => checkAllPerms4 n (avail.erase x) (built ++ [x])

theorem q4_all_normalized_hyperovals_regular :
    checkAllPerms4 2 ([2, 3] : List GF4) [] = true := by
  decide

end SelfOrthogonalMDS

#print axioms SelfOrthogonalMDS.regular_hyperoval_not_self_orthogonal
#print axioms SelfOrthogonalMDS.exists_coprime_exp
#print axioms SelfOrthogonalMDS.thCol_mds
#print axioms SelfOrthogonalMDS.thCol_self_orthogonal
#print axioms SelfOrthogonalMDS.conj1_disproof_q16
#print axioms SelfOrthogonalMDS.conj1_disproof_q64
#print axioms SelfOrthogonalMDS.q4_all_normalized_hyperovals_regular
#print axioms SelfOrthogonalMDS.q8_all_normalized_hyperovals_regular
