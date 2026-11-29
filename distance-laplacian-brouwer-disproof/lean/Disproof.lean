/-!
# Formal Disproof of the Distance Laplacian and Distance Signless Laplacian
# Brouwer-Type Conjectures

Standalone pure Lean 4 formalization (zero external dependencies, zero `sorry`,
zero `native_decide`, standard axioms only).

## Main Results

Let `G` be a simple connected graph on `n` vertices with shortest-path distance
matrix `d` (certified by `IsDist G d` directly from `G.adj`), vertex transmissions
`Tr(v) = ∑ u, d(v, u)`, Wiener index `W(G) = (1/2) ∑ v, Tr(v)`, distance Laplacian
`D^L(G) = diag(Tr) - D`, and distance signless Laplacian `D^Q(G) = diag(Tr) + D`.

For any linearly ordered commutative ring `K` (in particular `ℝ`) and any
orthogonal eigendecomposition `M = V diag(λ) Vᵀ` with `λ_0 ≥ ⋯ ≥ λ_{n-1}`:

* **Theorem A (Rayleigh Quotient Disproof of the `D^L` Conjecture for all `n ≥ 4`):**
  1. `path_dl_brouwer_disproof`: For every `n ≥ 4`, the path `P_n` violates
     `∑_{j < n-2} λ_j(D^L(P_n)) ≤ W(P_n) + C(n, 3)`.
  2. `broom_dl_brouwer_disproof`: For every `n ≥ 5`, the non-path broom tree
     `B_{n-2, 2}` (which has a vertex of degree 3, proved in `broom_has_deg3`)
     violates `∑_{j < n-2} λ_j(D^L(B_{n-2,2})) ≤ W(B_{n-2,2}) + C(n, 3)`.
  3. `lollipop_dl_brouwer_disproof`: For every `n ≥ 5`, the non-tree unicyclic
     lollipop `L_{n-3, 3}` (which contains a triangle `K_3`, proved in
     `lollipop_has_triangle`) violates
     `∑_{j < n-2} λ_j(D^L(L_{n-3,3})) ≤ W(L_{n-3,3}) + C(n, 3)`.

* **Theorem B (Simultaneous `Ω(n^3)` Schur-Horn Disproof of BOTH the `D^L` and `D^Q`
  Brouwer-Type Conjectures):**
  Using Schur diagonal majorization (`schur_majorization`), since `D^L(G)` and
  `D^Q(G)` share the exact same diagonal `diag(Tr(v))`:
  1. `path_dl_cubic_disproof` & `path_dq_cubic_disproof`:
     For every `m ≥ 3` (`n = 3m`, `r = 2m`), `P_{3m}` violates BOTH the `D^L`
     and `D^Q` inequalities with excess at least `(5m^3 - 12m^2 - 5m) / 6 > 0`.
  2. `broom_dl_cubic_disproof` & `broom_dq_cubic_disproof`:
     For every `m ≥ 4` (`n = 3m`, `r = 2m`), the non-path tree `B_{3m-2, 2}`
     violates BOTH Zhou–Wang–Chai (2025) / Huang (2026)'s `D^L` conjecture AND
     Alhevaz–Baghipur–Ganie–Pirzada (2021)'s non-path `D^Q` conjecture with
     excess at least `(5m^3 - 12m^2 - 17m + 18) / 6 > 0`.
  3. `lollipop_dl_cubic_disproof` & `lollipop_dq_cubic_disproof`:
     For every `m ≥ 4` (`n = 3m`, `r = 2m`), the non-tree unicyclic graph
     `L_{3m-3, 3}` violates BOTH the `D^L` and `D^Q` conjectures with excess
     at least `(5m^3 - 12m^2 - 17m + 12) / 6 > 0`.
-/

namespace DLBrouwerDisproof

/-! ## Section 1: Linearly Ordered Commutative Ring -/

/-- A nontrivial linearly ordered commutative ring (e.g. `ℝ`, `ℚ`, `ℤ`). -/
class OrdCommRing (K : Type) extends Zero K, One K, Add K, Neg K, Sub K, Mul K, LE K, LT K where
  add_comm : ∀ a b : K, a + b = b + a
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  zero_add : ∀ a : K, 0 + a = a
  add_left_neg : ∀ a : K, (-a) + a = 0
  sub_eq_add_neg : ∀ a b : K, a - b = a + (-b)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  one_mul : ∀ a : K, 1 * a = a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  le_refl : ∀ a : K, a ≤ a
  le_trans : ∀ a b c : K, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : K, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : K, a < b ↔ a ≤ b ∧ ¬ (b ≤ a)
  add_le_add_left : ∀ a b c : K, a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ a b : K, (0 : K) ≤ a → (0 : K) ≤ b → (0 : K) ≤ a * b
  mul_pos : ∀ a b : K, (0 : K) < a → (0 : K) < b → (0 : K) < a * b
  zero_lt_one : (0 : K) < 1

section RingTheory

variable {K : Type} [R : OrdCommRing K]

def ofNatK (K : Type) [OrdCommRing K] : Nat → K
  | 0 => 0
  | n + 1 => ofNatK K n + 1

theorem add_zeroK (a : K) : a + 0 = a := by
  rw [R.add_comm, R.zero_add]

theorem add_right_negK (a : K) : a + (-a) = 0 := by
  rw [R.add_comm, R.add_left_neg]

theorem mul_oneK (a : K) : a * 1 = a := by
  rw [R.mul_comm, R.one_mul]

theorem right_distribK (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem add_left_cancelK {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun x => (-a) + x) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

theorem mul_zeroK (a : K) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← R.left_distrib, add_zeroK, add_zeroK]
  exact add_left_cancelK h

theorem zero_mulK (a : K) : (0 : K) * a = 0 := by
  rw [R.mul_comm, mul_zeroK]

theorem neg_eq_of_add_eq_zeroK {a b : K} (h : a + b = 0) : -a = b := by
  have h1 : a + (-a) = a + b := by rw [add_right_negK, h]
  exact add_left_cancelK h1

theorem neg_negK (a : K) : -(-a) = a :=
  neg_eq_of_add_eq_zeroK (R.add_left_neg a)

theorem neg_zeroK : -(0 : K) = 0 :=
  neg_eq_of_add_eq_zeroK (R.zero_add 0)

theorem neg_addK (a b : K) : -(a + b) = (-a) + (-b) := by
  apply neg_eq_of_add_eq_zeroK
  rw [R.add_assoc, ← R.add_assoc b (-a) (-b), R.add_comm b (-a),
      R.add_assoc (-a) b (-b), add_right_negK, add_zeroK, add_right_negK]

theorem mul_negK (a b : K) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zeroK
  rw [← R.left_distrib, add_right_negK, mul_zeroK]

theorem neg_mulK (a b : K) : (-a) * b = -(a * b) := by
  rw [R.mul_comm, mul_negK, R.mul_comm]

theorem neg_mul_negK (a b : K) : (-a) * (-b) = a * b := by
  rw [neg_mulK, mul_negK, neg_negK]

theorem sub_selfK (a : K) : a - a = 0 := by
  rw [R.sub_eq_add_neg, add_right_negK]

theorem sub_zeroK (a : K) : a - 0 = a := by
  rw [R.sub_eq_add_neg, neg_zeroK, add_zeroK]

theorem mul_subK (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, mul_negK]

theorem sub_mulK (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [R.sub_eq_add_neg, R.sub_eq_add_neg, right_distribK, neg_mulK]

theorem add_le_add_rightK {a b : K} (c : K) (h : a ≤ b) : a + c ≤ b + c := by
  rw [R.add_comm a c, R.add_comm b c]
  exact R.add_le_add_left a b c h

theorem add_le_addK {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  R.le_trans _ _ _ (add_le_add_rightK c h1) (R.add_le_add_left c d b h2)

theorem le_of_ltK {a b : K} (h : a < b) : a ≤ b :=
  ((R.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_ltK {a b : K} (h : a < b) : ¬ (b ≤ a) :=
  ((R.lt_iff_le_not_le a b).mp h).2

theorem lt_of_le_of_ltK {a b c : K} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [R.lt_iff_le_not_le]
  refine ⟨R.le_trans _ _ _ h1 (le_of_ltK h2), ?_⟩
  intro hca
  exact not_le_of_ltK h2 (R.le_trans _ _ _ hca h1)

theorem lt_of_lt_of_leK {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [R.lt_iff_le_not_le]
  refine ⟨R.le_trans _ _ _ (le_of_ltK h1) h2, ?_⟩
  intro hca
  exact not_le_of_ltK h1 (R.le_trans _ _ _ h2 hca)

theorem add_lt_add_leftK {a b : K} (c : K) (h : a < b) : c + a < c + b := by
  rw [R.lt_iff_le_not_le]
  refine ⟨R.add_le_add_left a b c (le_of_ltK h), ?_⟩
  intro hle
  have hba : b ≤ a := by
    have h1 := R.add_le_add_left (c + b) (c + a) (-c) hle
    rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
    exact h1
  exact not_le_of_ltK h hba

theorem add_lt_add_rightK {a b : K} (c : K) (h : a < b) : a + c < b + c := by
  rw [R.add_comm a c, R.add_comm b c]
  exact add_lt_add_leftK c h

theorem sub_nonnegK {a b : K} (h : b ≤ a) : (0 : K) ≤ a - b := by
  rw [R.sub_eq_add_neg]
  have h1 := add_le_add_rightK (-b) h
  rwa [add_right_negK] at h1

theorem le_of_sub_nonnegK {a b : K} (h : (0 : K) ≤ a - b) : b ≤ a := by
  rw [R.sub_eq_add_neg] at h
  have h1 := add_le_add_rightK b h
  rw [R.zero_add, R.add_assoc, R.add_left_neg, add_zeroK] at h1
  exact h1

theorem neg_nonneg_of_nonposK {a : K} (h : a ≤ 0) : (0 : K) ≤ -a := by
  have h1 := add_le_add_rightK (-a) h
  rwa [add_right_negK, R.zero_add] at h1

theorem neg_pos_of_negK {a : K} (h : a < 0) : (0 : K) < -a := by
  have h1 := add_lt_add_rightK (-a) h
  rwa [add_right_negK, R.zero_add] at h1

theorem sq_nonnegK (a : K) : (0 : K) ≤ a * a := by
  cases R.le_total 0 a with
  | inl h => exact R.mul_nonneg a a h h
  | inr h =>
    have hn : (0 : K) ≤ -a := neg_nonneg_of_nonposK h
    have hsq := R.mul_nonneg (-a) (-a) hn hn
    rwa [neg_mul_negK] at hsq

theorem eq_zero_of_sq_eq_zeroK {a : K} (h : a * a = 0) : a = 0 := by
  cases R.le_total 0 a with
  | inl h0a =>
    by_cases heq : a = 0
    · exact heq
    · have hpos : (0 : K) < a := by
        rw [R.lt_iff_le_not_le]
        exact ⟨h0a, fun ha0 => heq (R.le_antisymm a 0 ha0 h0a)⟩
      have hsqpos : (0 : K) < a * a := R.mul_pos a a hpos hpos
      rw [h] at hsqpos
      exact False.elim (not_le_of_ltK hsqpos (R.le_refl 0))
  | inr ha0 =>
    by_cases heq : a = 0
    · exact heq
    · have hneg : a < 0 := by
        rw [R.lt_iff_le_not_le]
        exact ⟨ha0, fun h0a => heq (R.le_antisymm a 0 ha0 h0a)⟩
      have hpos : (0 : K) < -a := neg_pos_of_negK hneg
      have hsqpos : (0 : K) < (-a) * (-a) := R.mul_pos (-a) (-a) hpos hpos
      rw [neg_mul_negK, h] at hsqpos
      exact False.elim (not_le_of_ltK hsqpos (R.le_refl 0))

theorem eq_zero_of_mul_eq_zero_rightK {a b : K} (hb : (0 : K) < b) (h : a * b = 0) :
    a = 0 := by
  by_cases ha : a = 0
  · exact ha
  · cases R.le_total 0 a with
    | inl h0a =>
      have hpos : (0 : K) < a := by
        rw [R.lt_iff_le_not_le]
        exact ⟨h0a, fun ha0 => ha (R.le_antisymm a 0 ha0 h0a)⟩
      have hp := R.mul_pos a b hpos hb
      rw [h] at hp
      exact False.elim (not_le_of_ltK hp (R.le_refl 0))
    | inr ha0 =>
      have hneg : a < 0 := by
        rw [R.lt_iff_le_not_le]
        exact ⟨ha0, fun h0a => ha (R.le_antisymm a 0 ha0 h0a)⟩
      have hpos : (0 : K) < -a := neg_pos_of_negK hneg
      have hp := R.mul_pos (-a) b hpos hb
      rw [neg_mulK, h, neg_zeroK] at hp
      exact False.elim (not_le_of_ltK hp (R.le_refl 0))

theorem mul_le_mul_of_nonneg_leftK {a b c : K} (hc : (0 : K) ≤ c) (h : a ≤ b) :
    c * a ≤ c * b := by
  have h1 : (0 : K) ≤ c * (b - a) := R.mul_nonneg c (b - a) hc (sub_nonnegK h)
  rw [mul_subK] at h1
  exact le_of_sub_nonnegK h1

theorem mul_le_mul_of_nonneg_rightK {a b c : K} (hc : (0 : K) ≤ c) (h : a ≤ b) :
    a * c ≤ b * c := by
  rw [R.mul_comm a c, R.mul_comm b c]
  exact mul_le_mul_of_nonneg_leftK hc h

theorem le_of_mul_le_mul_leftK {a b c : K} (hc : (0 : K) < c) (h : c * a ≤ c * b) :
    a ≤ b := by
  cases R.le_total a b with
  | inl hab => exact hab
  | inr hba =>
    by_cases heq : a = b
    · rw [heq]; exact R.le_refl b
    · have hlt : b < a := by
        rw [R.lt_iff_le_not_le]
        exact ⟨hba, fun hab => heq (R.le_antisymm a b hab hba)⟩
      have hpos : (0 : K) < a - b := by
        rw [R.sub_eq_add_neg]
        have := add_lt_add_rightK (-b) hlt
        rwa [add_right_negK] at this
      have hcp : (0 : K) < c * (a - b) := R.mul_pos c (a - b) hc hpos
      rw [mul_subK] at hcp
      have hcb_lt_ca : c * b < c * a := by
        have := add_lt_add_rightK (c * b) hcp
        rw [R.sub_eq_add_neg, R.zero_add, R.add_assoc, R.add_left_neg, add_zeroK] at this
        exact this
      exact False.elim (not_le_of_ltK hcb_lt_ca h)

theorem lt_of_mul_lt_mul_leftK {a b c : K} (hc : (0 : K) < c) (h : c * a < c * b) :
    a < b := by
  rw [R.lt_iff_le_not_le]
  refine ⟨le_of_mul_le_mul_leftK hc (le_of_ltK h), ?_⟩
  intro hba
  exact not_le_of_ltK h (mul_le_mul_of_nonneg_leftK (le_of_ltK hc) hba)

theorem ofNatK_add (a b : Nat) : ofNatK K (a + b) = ofNatK K a + ofNatK K b := by
  induction b with
  | zero => simp only [Nat.add_zero, ofNatK, add_zeroK]
  | succ b ih =>
    rw [Nat.add_succ, ofNatK, ih, ofNatK, R.add_assoc]

theorem ofNatK_mul (a b : Nat) : ofNatK K (a * b) = ofNatK K a * ofNatK K b := by
  induction b with
  | zero => simp only [Nat.mul_zero, ofNatK, mul_zeroK]
  | succ b ih =>
    rw [Nat.mul_succ, ofNatK_add, ih, ofNatK, R.left_distrib, mul_oneK]

theorem ofNatK_nonneg (a : Nat) : (0 : K) ≤ ofNatK K a := by
  induction a with
  | zero => exact R.le_refl 0
  | succ a ih =>
    show (0 : K) ≤ ofNatK K a + 1
    have h1 : (0 : K) + 0 ≤ ofNatK K a + 1 :=
      add_le_addK ih (le_of_ltK R.zero_lt_one)
    rwa [R.zero_add] at h1

theorem ofNatK_pos {a : Nat} (ha : 0 < a) : (0 : K) < ofNatK K a := by
  cases a with
  | zero => omega
  | succ a =>
    show (0 : K) < ofNatK K a + 1
    have hle : (0 : K) + 0 ≤ ofNatK K a + 0 :=
      add_le_add_rightK 0 (ofNatK_nonneg a)
    have h1 := lt_of_le_of_ltK hle (add_lt_add_leftK (ofNatK K a) R.zero_lt_one)
    rwa [R.zero_add] at h1

theorem ofNatK_lt_ofNatK {a b : Nat} (h : a < b) : ofNatK K a < ofNatK K b := by
  have hk : ∃ k, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
  rcases hk with ⟨k, rfl⟩
  rw [ofNatK_add]
  have hp : (0 : K) < ofNatK K (k + 1) := ofNatK_pos (Nat.succ_pos k)
  have h1 := add_lt_add_leftK (ofNatK K a) hp
  rwa [add_zeroK] at h1

theorem ofNatK_le_ofNatK {a b : Nat} (h : a ≤ b) : ofNatK K a ≤ ofNatK K b := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact R.le_refl _
  · exact le_of_ltK (ofNatK_lt_ofNatK hlt)

theorem two_posK : (0 : K) < ofNatK K 2 := ofNatK_pos (by omega)
theorem six_posK : (0 : K) < ofNatK K 6 := ofNatK_pos (by omega)

/-! ## Section 2: Finite Sums over `Fin n` -/

def sumK : (m : Nat) → (Fin m → K) → K
  | 0, _ => 0
  | m + 1, f => sumK m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨m, Nat.lt_succ_self m⟩

def sumN : (m : Nat) → (Fin m → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumN m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨m, Nat.lt_succ_self m⟩

theorem sumK_congr {m : Nat} {f g : Fin m → K} (h : ∀ i, f i = g i) :
    sumK m f = sumK m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumK]
    rw [ih (fun i => h _), h]

theorem sumN_congr {m : Nat} {f g : Fin m → Nat} (h : ∀ i, f i = g i) :
    sumN m f = sumN m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumN]
    rw [ih (fun i => h _), h]

theorem ofNatK_sumN (m : Nat) (f : Fin m → Nat) :
    ofNatK K (sumN m f) = sumK m (fun i => ofNatK K (f i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumN, sumK, ofNatK_add, ih]

theorem sumK_zero (m : Nat) : sumK m (fun _ => (0 : K)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumK, ih, add_zeroK]

theorem sumK_add (m : Nat) (f g : Fin m → K) :
    sumK m (fun i => f i + g i) = sumK m f + sumK m g := by
  induction m with
  | zero => simp only [sumK, add_zeroK]
  | succ m ih =>
    simp only [sumK]
    rw [ih]
    rw [R.add_assoc, ← R.add_assoc (sumK m _) (f ⟨m, _⟩) (g ⟨m, _⟩),
        R.add_comm (sumK m _) (f ⟨m, _⟩), R.add_assoc (f ⟨m, _⟩), ← R.add_assoc]

theorem sumK_sub (m : Nat) (f g : Fin m → K) :
    sumK m (fun i => f i - g i) = sumK m f - sumK m g := by
  induction m with
  | zero => simp only [sumK, sub_selfK]
  | succ m ih =>
    simp only [sumK]
    rw [ih]
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, neg_addK]
    rw [R.add_assoc, ← R.add_assoc (-sumK m _) (f ⟨m, _⟩) (-g ⟨m, _⟩),
        R.add_comm (-sumK m _) (f ⟨m, _⟩), R.add_assoc (f ⟨m, _⟩), ← R.add_assoc]

theorem sumK_mul_left (m : Nat) (c : K) (f : Fin m → K) :
    sumK m (fun i => c * f i) = c * sumK m f := by
  induction m with
  | zero => simp only [sumK, mul_zeroK]
  | succ m ih => simp only [sumK, ih, R.left_distrib]

theorem sumK_mul_right (m : Nat) (f : Fin m → K) (c : K) :
    sumK m (fun i => f i * c) = sumK m f * c := by
  induction m with
  | zero => simp only [sumK, zero_mulK]
  | succ m ih => simp only [sumK, ih, right_distribK]

theorem sumK_comm (m n : Nat) (f : Fin m → Fin n → K) :
    sumK m (fun i => sumK n (fun j => f i j)) =
    sumK n (fun j => sumK m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumK]
    exact (sumK_zero n).symm
  | succ m ih =>
    simp only [sumK]
    rw [ih, ← sumK_add]

theorem sumK_le_sumK {m : Nat} {f g : Fin m → K} (h : ∀ i, f i ≤ g i) :
    sumK m f ≤ sumK m g := by
  induction m with
  | zero => exact R.le_refl 0
  | succ m ih =>
    simp only [sumK]
    exact add_le_addK (ih (fun i => h _)) (h _)

theorem sumK_nonneg {m : Nat} {f : Fin m → K} (h : ∀ i, (0 : K) ≤ f i) :
    (0 : K) ≤ sumK m f := by
  have := sumK_le_sumK (f := fun _ => (0 : K)) (g := f) h
  rwa [sumK_zero] at this

theorem sumK_eq_zero_iff_nonneg {m : Nat} {f : Fin m → K}
    (hnonneg : ∀ i, (0 : K) ≤ f i) (hzero : sumK m f = 0) :
    ∀ i, f i = 0 := by
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    simp only [sumK] at hzero
    have h1 : (0 : K) ≤ sumK m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
      sumK_nonneg (fun i => hnonneg _)
    have h2 : (0 : K) ≤ f ⟨m, Nat.lt_succ_self m⟩ := hnonneg _
    have hsum_le : sumK m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤ 0 := by
      have hb := R.add_le_add_left 0 (f ⟨m, Nat.lt_succ_self m⟩)
        (sumK m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) h2
      rw [add_zeroK, hzero] at hb
      exact hb
    have hsum_eq : sumK m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 :=
      R.le_antisymm _ _ hsum_le h1
    have hlast_eq : f ⟨m, Nat.lt_succ_self m⟩ = 0 := by
      rw [hsum_eq, R.zero_add] at hzero
      exact hzero
    intro i
    by_cases hi : i.val < m
    · exact ih (fun j => hnonneg _) hsum_eq ⟨i.val, hi⟩
    · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact hlast_eq

theorem sumK_const (m : Nat) (c : K) : sumK m (fun _ => c) = ofNatK K m * c := by
  induction m with
  | zero => simp only [sumK, ofNatK, zero_mulK]
  | succ m ih =>
    simp only [sumK, ofNatK, ih, right_distribK, R.one_mul]

theorem sumK_single {m : Nat} (k : Fin m) (f : Fin m → K)
    (h : ∀ i, i ≠ k → f i = 0) : sumK m f = f k := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [sumK]
    by_cases hk : k.val < m
    · have hlast : f ⟨m, Nat.lt_succ_self m⟩ = 0 :=
        h ⟨m, Nat.lt_succ_self m⟩ (fun heq => by have := congrArg Fin.val heq; dsimp at this; omega)
      rw [hlast, add_zeroK]
      exact ih ⟨k.val, hk⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i hi =>
        h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (fun heq => hi (Fin.ext (by
          have := congrArg Fin.val heq; dsimp at this ⊢; exact this))))
    · have hk_eq : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
      rw [hk_eq]
      have hprev : sumK m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
        rw [sumK_congr (g := fun _ => (0 : K))]
        · exact sumK_zero m
        · intro i
          exact h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (fun heq => by
            have := congrArg Fin.val heq; rw [hk_eq] at this; dsimp at this; omega)
      rw [hprev, R.zero_add]

theorem sumK_ite_eq {m : Nat} (k : Fin m) (c : K) :
    sumK m (fun i => if i = k then c else 0) = c := by
  have h := sumK_single k (fun i => if i = k then c else 0) (fun i hi => by simp [hi])
  simpa using h

theorem sumK_split {n : Nat} (r : Nat) (hr : r ≤ n) (f : Fin n → K) :
    sumK n f =
      sumK r (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩) +
      sumK n (fun i => if i.val < r then 0 else f i) := by
  have hprefix : ∀ (N m : Nat) (hm : m ≤ N) (g : Fin N → K),
      sumK m (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) =
      sumK N (fun i => if i.val < m then g i else 0) := by
    intro N
    induction N with
    | zero =>
      intro m hm g
      cases m with
      | zero => rfl
      | succ _ => omega
    | succ N ih =>
      intro m hm g
      by_cases hmn : m ≤ N
      · simp only [sumK]
        have hlast : ¬ (N < m) := by omega
        simp only [hlast, ite_false, add_zeroK]
        exact ih m hmn (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      · have hm_eq : m = N + 1 := by omega
        subst hm_eq
        simp only [sumK, Nat.lt_succ_self, ite_true]
        have hprev : sumK N (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
            sumK N (fun i => if i.val < N + 1 then g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) := by
          apply sumK_congr; intro i
          simp only [Nat.lt_succ_of_lt i.isLt, ite_true]
        rw [hprev]
  rw [hprefix n r hr f, ← sumK_add]
  apply sumK_congr; intro i
  by_cases hi : i.val < r
  · simp only [hi, ite_true, add_zeroK]
  · simp only [hi, ite_false, R.zero_add]

/-! ## Section 3: Eigendecomposition, Schur Majorization, and Rayleigh Bound -/

/-- Orthogonal eigendecomposition `M = V diag(λ) Vᵀ` with `λ_0 ≥ λ_1 ≥ ⋯ ≥ λ_{n-1}`. -/
structure EigenDecomp (K : Type) [OrdCommRing K] (n : Nat)
    (M : Fin n → Fin n → K) (V : Fin n → Fin n → K) (lam : Fin n → K) : Prop where
  ortho_rows : ∀ i k : Fin n,
    sumK n (fun j => V i j * V k j) = if i = k then 1 else 0
  ortho_cols : ∀ j l : Fin n,
    sumK n (fun i => V i j * V i l) = if j = l then 1 else 0
  decomp : ∀ i k : Fin n,
    M i k = sumK n (fun j => lam j * (V i j * V k j))
  sorted : ∀ j₁ j₂ : Fin n, j₁.val ≤ j₂.val → lam j₂ ≤ lam j₁

/-- Sum of the `r` largest eigenvalues `∑_{j=0}^{r-1} λ_j`. -/
def topEigSum (K : Type) [OrdCommRing K] {n : Nat} (lam : Fin n → K)
    (r : Nat) (hr : r ≤ n) : K :=
  sumK r (fun j => lam ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩)

/-- Quadratic form `xᵀ M x`. -/
def quadForm {n : Nat} (M : Fin n → Fin n → K) (x : Fin n → K) : K :=
  sumK n (fun i => sumK n (fun k => x i * (M i k * x k)))

theorem quadForm_eq_eig {n : Nat} {M V : Fin n → Fin n → K} {lam : Fin n → K}
    (E : EigenDecomp K n M V lam) (x : Fin n → K) :
    quadForm M x = sumK n (fun j => lam j * ((sumK n (fun i => V i j * x i)) *
                                             (sumK n (fun k => V k j * x k)))) := by
  unfold quadForm
  have hscalar : ∀ a b c d e : K, a * ((b * (c * d)) * e) = b * ((c * a) * (d * e)) := by
    intro a b c d e
    calc a * ((b * (c * d)) * e)
        = a * (b * ((c * d) * e)) := by rw [R.mul_assoc b (c * d) e]
      _ = (a * b) * ((c * d) * e) := by rw [← R.mul_assoc]
      _ = (b * a) * ((c * d) * e) := by rw [R.mul_comm a b]
      _ = b * (a * ((c * d) * e)) := by rw [R.mul_assoc]
      _ = b * (a * (c * (d * e))) := by rw [R.mul_assoc c d e]
      _ = b * ((a * c) * (d * e)) := by rw [← R.mul_assoc a c (d * e)]
      _ = b * ((c * a) * (d * e)) := by rw [R.mul_comm a c]
  have hstep : sumK n (fun i => sumK n (fun k => x i * (M i k * x k))) =
      sumK n (fun i => sumK n (fun k => sumK n (fun j => lam j * ((V i j * x i) * (V k j * x k))))) := by
    apply sumK_congr; intro i
    apply sumK_congr; intro k
    rw [E.decomp i k, ← sumK_mul_right, ← sumK_mul_left]
    apply sumK_congr; intro j
    exact hscalar (x i) (lam j) (V i j) (V k j) (x k)
  rw [hstep]
  have hswap1 : sumK n (fun i => sumK n (fun k => sumK n (fun j => lam j * ((V i j * x i) * (V k j * x k))))) =
      sumK n (fun i => sumK n (fun j => sumK n (fun k => lam j * ((V i j * x i) * (V k j * x k))))) := by
    apply sumK_congr; intro i
    exact sumK_comm n n _
  rw [hswap1, sumK_comm]
  apply sumK_congr; intro j
  have hinner : ∀ i : Fin n,
      sumK n (fun k => lam j * ((V i j * x i) * (V k j * x k))) =
      lam j * ((V i j * x i) * sumK n (fun k => V k j * x k)) := by
    intro i
    rw [sumK_mul_left, sumK_mul_left]
  rw [sumK_congr hinner, sumK_mul_left, sumK_mul_right]

theorem sum_sq_proj_eq_norm_sq {n : Nat} {M V : Fin n → Fin n → K} {lam : Fin n → K}
    (E : EigenDecomp K n M V lam) (x : Fin n → K) :
    sumK n (fun j => (sumK n (fun i => V i j * x i)) * (sumK n (fun k => V k j * x k))) =
    sumK n (fun i => x i * x i) := by
  have h1 : ∀ j : Fin n,
      (sumK n (fun i => V i j * x i)) * (sumK n (fun k => V k j * x k)) =
      sumK n (fun i => sumK n (fun k => (x i * x k) * (V i j * V k j))) := by
    intro j
    rw [← sumK_mul_right]
    apply sumK_congr; intro i
    rw [← sumK_mul_left]
    apply sumK_congr; intro k
    calc (V i j * x i) * (V k j * x k)
        = (x i * V i j) * (x k * V k j) := by rw [R.mul_comm (V i j), R.mul_comm (V k j)]
      _ = x i * (V i j * (x k * V k j)) := by rw [R.mul_assoc]
      _ = x i * ((V i j * x k) * V k j) := by rw [R.mul_assoc (V i j)]
      _ = x i * ((x k * V i j) * V k j) := by rw [R.mul_comm (V i j) (x k)]
      _ = x i * (x k * (V i j * V k j)) := by rw [R.mul_assoc (x k)]
      _ = (x i * x k) * (V i j * V k j) := by rw [R.mul_assoc]
  rw [sumK_congr h1, sumK_comm]
  apply sumK_congr; intro i
  rw [sumK_comm]
  have h2 : ∀ k : Fin n,
      sumK n (fun j => (x i * x k) * (V i j * V k j)) =
      if k = i then x i * x i else 0 := by
    intro k
    rw [sumK_mul_left, E.ortho_rows i k]
    by_cases hki : k = i
    · subst hki; simp only [ite_true, mul_oneK]
    · have hik : i ≠ k := fun h => hki h.symm
      simp only [hik, hki, ite_false, mul_zeroK]
  rw [sumK_congr h2, sumK_ite_eq]

theorem trace_eq_sum_eigs {n : Nat} {M V : Fin n → Fin n → K} {lam : Fin n → K}
    (E : EigenDecomp K n M V lam) :
    sumK n (fun i => M i i) = sumK n lam := by
  have h1 : sumK n (fun i => M i i) =
      sumK n (fun i => sumK n (fun j => lam j * (V i j * V i j))) :=
    sumK_congr (fun i => E.decomp i i)
  rw [h1, sumK_comm]
  apply sumK_congr; intro j
  rw [sumK_mul_left, E.ortho_cols j j]
  simp only [ite_true, mul_oneK]

theorem quadForm_col {n : Nat} {M V : Fin n → Fin n → K} {lam : Fin n → K}
    (E : EigenDecomp K n M V lam) (l : Fin n) :
    quadForm M (fun i => V i l) = lam l := by
  rw [quadForm_eq_eig E]
  have h1 : ∀ j : Fin n,
      lam j * ((sumK n (fun i => V i j * V i l)) * (sumK n (fun k => V k j * V k l))) =
      if j = l then lam l else 0 := by
    intro j
    rw [E.ortho_cols j l]
    by_cases hjl : j = l
    · subst hjl; simp only [ite_true, R.one_mul, mul_oneK]
    · simp only [hjl, ite_false, mul_zeroK]
  rw [sumK_congr h1, sumK_ite_eq]

/-- **Core Algebraic Schur Majorization Lemma (Weight Form):**
Given descending `λ_0 ≥ ⋯ ≥ λ_{n-1}` and weights `0 ≤ w_j ≤ 1` with `∑ w_j = r`
(`1 ≤ r ≤ n`), `∑_{j=0}^{n-1} λ_j w_j ≤ ∑_{j=0}^{r-1} λ_j`. -/
theorem schur_weight_lemma {n r : Nat} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (lam w : Fin n → K)
    (hsort : ∀ j₁ j₂ : Fin n, j₁.val ≤ j₂.val → lam j₂ ≤ lam j₁)
    (hw0 : ∀ j : Fin n, (0 : K) ≤ w j)
    (hw1 : ∀ j : Fin n, w j ≤ 1)
    (hwsum : sumK n w = ofNatK K r) :
    sumK n (fun j => lam j * w j) ≤ topEigSum K lam r hrn := by
  let piv : K := lam ⟨r - 1, by omega⟩
  have hterm1 : ∀ j : Fin r,
      (lam ⟨j.val, by omega⟩ - piv) * (1 - w ⟨j.val, by omega⟩) =
      (lam ⟨j.val, by omega⟩ - lam ⟨j.val, by omega⟩ * w ⟨j.val, by omega⟩) -
      (piv - piv * w ⟨j.val, by omega⟩) := by
    intro j
    rw [sub_mulK, mul_subK, mul_subK, mul_oneK, mul_oneK]
  have hnonneg1 : (0 : K) ≤ sumK r (fun j =>
      (lam ⟨j.val, by omega⟩ - piv) * (1 - w ⟨j.val, by omega⟩)) := by
    apply sumK_nonneg; intro j
    apply R.mul_nonneg
    · exact sub_nonnegK (hsort ⟨j.val, by omega⟩ ⟨r - 1, by omega⟩ (by dsimp; omega))
    · exact sub_nonnegK (hw1 _)
  have hnonneg2 : (0 : K) ≤ sumK n (fun j =>
      if j.val < r then 0 else (piv - lam j) * w j) := by
    apply sumK_nonneg; intro j
    by_cases hj : j.val < r
    · simp only [hj, ite_true]; exact R.le_refl 0
    · simp only [hj, ite_false]
      apply R.mul_nonneg
      · exact sub_nonnegK (hsort ⟨r - 1, by omega⟩ j (by dsimp; omega))
      · exact hw0 j
  have hsum_nonneg := add_le_addK hnonneg1 hnonneg2
  rw [R.zero_add] at hsum_nonneg
  have hsplit_lw := sumK_split r hrn (fun j => lam j * w j)
  have hsplit_w := sumK_split r hrn w
  have heval1 : sumK r (fun j =>
      (lam ⟨j.val, by omega⟩ - piv) * (1 - w ⟨j.val, by omega⟩)) =
      (topEigSum K lam r hrn - sumK r (fun j => lam ⟨j.val, by omega⟩ * w ⟨j.val, by omega⟩)) -
      (ofNatK K r * piv - piv * sumK r (fun j => w ⟨j.val, by omega⟩)) := by
    rw [sumK_congr hterm1, sumK_sub, sumK_sub, sumK_sub, sumK_const, sumK_mul_left]
    rfl
  have heval2 : sumK n (fun j => if j.val < r then 0 else (piv - lam j) * w j) =
      piv * sumK n (fun j => if j.val < r then 0 else w j) -
      sumK n (fun j => if j.val < r then 0 else lam j * w j) := by
    rw [← sumK_mul_left, ← sumK_sub]
    apply sumK_congr; intro j
    by_cases hj : j.val < r
    · simp only [hj, ite_true, mul_zeroK, sub_selfK]
    · simp only [hj, ite_false, sub_mulK]
  rw [heval1, heval2] at hsum_nonneg
  have hcomb : ((topEigSum K lam r hrn - sumK r (fun j => lam ⟨j.val, by omega⟩ * w ⟨j.val, by omega⟩)) -
      (ofNatK K r * piv - piv * sumK r (fun j => w ⟨j.val, by omega⟩))) +
      (piv * sumK n (fun j => if j.val < r then 0 else w j) -
      sumK n (fun j => if j.val < r then 0 else lam j * w j)) =
      topEigSum K lam r hrn - sumK n (fun j => lam j * w j) := by
    have hP : piv * sumK r (fun j => w ⟨j.val, by omega⟩) +
              piv * sumK n (fun j => if j.val < r then 0 else w j) = ofNatK K r * piv := by
      rw [← R.left_distrib, ← hsplit_w, hwsum, R.mul_comm]
    rw [hsplit_lw, ← hP]
    have halg : ∀ A B1 B2 P1 P2 : K,
        ((A - B1) - ((P1 + P2) - P1)) + (P2 - B2) = A - (B1 + B2) := by
      intro A B1 B2 P1 P2
      simp only [R.sub_eq_add_neg]
      have hcancelP : (P1 + P2) + (-P1) = P2 := by
        rw [R.add_comm P1 P2, R.add_assoc, add_right_negK, add_zeroK]
      rw [hcancelP, neg_addK, R.add_assoc (A + -B1) (-P2) (P2 + -B2),
          ← R.add_assoc (-P2) P2 (-B2), R.add_left_neg, R.zero_add, R.add_assoc]
    exact halg _ _ _ _ _
  rw [hcomb] at hsum_nonneg
  exact le_of_sub_nonnegK hsum_nonneg

/-- **Schur Diagonal Majorization Theorem:**
For any symmetric matrix `M = V diag(λ) Vᵀ` with orthogonal `V` and descending `λ`,
and any subset indicator `S : Fin n → Bool` of size `r` (`1 ≤ r ≤ n`),
`∑_{i ∈ S} M_{ii} ≤ ∑_{j < r} λ_j`. -/
theorem schur_majorization {n r : Nat} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {M V : Fin n → Fin n → K} {lam : Fin n → K}
    (E : EigenDecomp K n M V lam)
    (S : Fin n → Bool)
    (hcard : sumN n (fun i => if S i then 1 else 0) = r) :
    sumK n (fun i => if S i then M i i else 0) ≤ topEigSum K lam r hrn := by
  let w : Fin n → K := fun j => sumK n (fun i => if S i then V i j * V i j else 0)
  have hw0 : ∀ j, (0 : K) ≤ w j := fun j => by
    apply sumK_nonneg; intro i
    cases S i
    · exact R.le_refl 0
    · exact sq_nonnegK (V i j)
  have hw1 : ∀ j, w j ≤ 1 := fun j => by
    have hle : w j ≤ sumK n (fun i => V i j * V i j) := by
      apply sumK_le_sumK; intro i
      cases S i
      · exact sq_nonnegK (V i j)
      · exact R.le_refl _
    have hoc := E.ortho_cols j j
    simp only [ite_true] at hoc
    rwa [hoc] at hle
  have hwsum : sumK n w = ofNatK K r := by
    calc sumK n w
        = sumK n (fun i => sumK n (fun j => if S i then V i j * V i j else 0)) :=
          sumK_comm n n _
      _ = sumK n (fun i => if S i then (1 : K) else 0) := by
          apply sumK_congr; intro i
          cases S i
          · exact sumK_zero n
          · have hor := E.ortho_rows i i
            simp only [ite_true] at hor
            exact hor
      _ = sumK n (fun i => ofNatK K (if S i then 1 else 0)) := by
          apply sumK_congr; intro i
          cases S i
          · rfl
          · simp only [ite_true, ofNatK, R.zero_add]
      _ = ofNatK K (sumN n (fun i => if S i then 1 else 0)) := (ofNatK_sumN n _).symm
      _ = ofNatK K r := by rw [hcard]
  have hdiag : sumK n (fun i => if S i then M i i else 0) =
      sumK n (fun j => lam j * w j) := by
    have h1 : ∀ i : Fin n, (if S i then M i i else 0) =
        sumK n (fun j => if S i then lam j * (V i j * V i j) else 0) := by
      intro i
      cases S i
      · exact (sumK_zero n).symm
      · exact E.decomp i i
    rw [sumK_congr h1, sumK_comm]
    apply sumK_congr; intro j
    rw [← sumK_mul_left]
    apply sumK_congr; intro i
    cases S i
    · simp only [Bool.false_eq_true, ite_false, mul_zeroK]
    · rfl
  rw [hdiag]
  exact schur_weight_lemma hr1 hrn lam w E.sorted hw0 hw1 hwsum

/-- Distance Laplacian `D^L = diag(Tr) - D`. -/
def distLaplacian (K : Type) [OrdCommRing K] {n : Nat}
    (d : Fin n → Fin n → Nat) : Fin n → Fin n → K :=
  fun i j => (if i = j then ofNatK K (sumN n (fun k => d i k)) else 0) - ofNatK K (d i j)

/-- Distance Signless Laplacian `D^Q = diag(Tr) + D`. -/
def distSignlessLaplacian (K : Type) [OrdCommRing K] {n : Nat}
    (d : Fin n → Fin n → Nat) : Fin n → Fin n → K :=
  fun i j => (if i = j then ofNatK K (sumN n (fun k => d i k)) else 0) + ofNatK K (d i j)

theorem distLaplacian_diag {n : Nat} (d : Fin n → Fin n → Nat)
    (hdiag : ∀ i, d i i = 0) (i : Fin n) :
    distLaplacian K d i i = ofNatK K (sumN n (fun k => d i k)) := by
  unfold distLaplacian
  simp only [ite_true, hdiag i, ofNatK, sub_zeroK]

theorem distSignlessLaplacian_diag {n : Nat} (d : Fin n → Fin n → Nat)
    (hdiag : ∀ i, d i i = 0) (i : Fin n) :
    distSignlessLaplacian K d i i = ofNatK K (sumN n (fun k => d i k)) := by
  unfold distSignlessLaplacian
  simp only [ite_true, hdiag i, ofNatK, add_zeroK]

theorem laplacian_quadForm_identity {n : Nat} (d : Fin n → Fin n → Nat)
    (hsym : ∀ i j, d i j = d j i) (x : Fin n → K) :
    ofNatK K 2 * quadForm (distLaplacian K d) x =
    sumK n (fun i => sumK n (fun j => ofNatK K (d i j) * ((x i - x j) * (x i - x j)))) := by
  have h2a : ∀ a : K, ofNatK K 2 * a = a + a := by
    intro a; simp only [ofNatK, R.zero_add, right_distribK, R.one_mul]
  have hsq : ∀ a b : K, (a - b) * (a - b) = (a * a + b * b) - ofNatK K 2 * (a * b) := by
    intro a b
    rw [h2a, sub_mulK, mul_subK, mul_subK, R.mul_comm b a]
    simp only [R.sub_eq_add_neg]
    rw [neg_addK, neg_addK, neg_negK]
    calc (a * a + -(a * b)) + (-(a * b) + b * b)
        = a * a + (-(a * b) + (-(a * b) + b * b)) := by rw [R.add_assoc]
      _ = a * a + ((-(a * b) + -(a * b)) + b * b) := by rw [R.add_assoc (-(a * b))]
      _ = a * a + (b * b + (-(a * b) + -(a * b))) := by rw [R.add_comm (-(a * b) + -(a * b)) (b * b)]
      _ = (a * a + b * b) + (-(a * b) + -(a * b)) := by rw [R.add_assoc]
  have hrhs : sumK n (fun i => sumK n (fun j => ofNatK K (d i j) * ((x i - x j) * (x i - x j)))) =
      (sumK n (fun i => sumK n (fun j => ofNatK K (d i j) * (x i * x i))) +
       sumK n (fun i => sumK n (fun j => ofNatK K (d i j) * (x j * x j)))) -
      ofNatK K 2 * sumK n (fun i => sumK n (fun j => ofNatK K (d i j) * (x i * x j))) := by
    have h1 : ∀ i j : Fin n,
        ofNatK K (d i j) * ((x i - x j) * (x i - x j)) =
        (ofNatK K (d i j) * (x i * x i) + ofNatK K (d i j) * (x j * x j)) -
        ofNatK K 2 * (ofNatK K (d i j) * (x i * x j)) := by
      intro i j
      rw [hsq, mul_subK, R.left_distrib]
      congr 1
      rw [← R.mul_assoc, R.mul_comm (ofNatK K (d i j)) (ofNatK K 2), R.mul_assoc]
    rw [sumK_congr (fun i => sumK_congr (fun j => h1 i j))]
    simp only [sumK_sub, sumK_add, sumK_mul_left]
  have hsym_sum : sumK n (fun i => sumK n (fun j => ofNatK K (d i j) * (x j * x j))) =
      sumK n (fun i => sumK n (fun j => ofNatK K (d i j) * (x i * x i))) := by
    rw [sumK_comm]
    apply sumK_congr; intro i
    apply sumK_congr; intro j
    rw [hsym j i]
  rw [hrhs, hsym_sum]
  have hlhs : quadForm (distLaplacian K d) x =
      sumK n (fun i => sumK n (fun j => ofNatK K (d i j) * (x i * x i))) -
      sumK n (fun i => sumK n (fun j => ofNatK K (d i j) * (x i * x j))) := by
    unfold quadForm distLaplacian
    have hrow : ∀ i : Fin n,
        sumK n (fun j => x i * (((if i = j then ofNatK K (sumN n (fun k => d i k)) else 0) - ofNatK K (d i j)) * x j)) =
        sumK n (fun j => ofNatK K (d i j) * (x i * x i)) -
        sumK n (fun j => ofNatK K (d i j) * (x i * x j)) := by
      intro i
      have hterm : ∀ j : Fin n,
          x i * (((if i = j then ofNatK K (sumN n (fun k => d i k)) else 0) - ofNatK K (d i j)) * x j) =
          (if j = i then ofNatK K (sumN n (fun k => d i k)) * (x i * x i) else 0) -
          ofNatK K (d i j) * (x i * x j) := by
        intro j
        rw [sub_mulK, mul_subK]
        have hright : x i * (ofNatK K (d i j) * x j) = ofNatK K (d i j) * (x i * x j) := by
          rw [← R.mul_assoc, R.mul_comm (x i), R.mul_assoc]
        rw [hright]
        by_cases hji : j = i
        · subst hji
          simp only [ite_true]
          rw [← R.mul_assoc, R.mul_comm (x j), R.mul_assoc]
        · have hij : i ≠ j := fun h => hji h.symm
          simp only [hij, hji, ite_false, zero_mulK, mul_zeroK]
      rw [sumK_congr hterm, sumK_sub, sumK_ite_eq, ofNatK_sumN, ← sumK_mul_right]
    rw [sumK_congr hrow, sumK_sub]
  rw [hlhs, mul_subK, h2a]

/-- From ONLY `EigenDecomp K n (distLaplacian K d) V lam`, we prove:
1. `lam (n - 1) = 0`
2. For every `x ⊥ 1`, `lam (n - 2) * ∑ x_i^2 ≤ xᵀ D^L x`. -/
theorem rayleigh_second_smallest {n : Nat} (hn : 2 ≤ n)
    (d : Fin n → Fin n → Nat)
    (hsym : ∀ i j, d i j = d j i)
    (hpos : ∀ i j, i ≠ j → 1 ≤ d i j)
    {V : Fin n → Fin n → K} {lam : Fin n → K}
    (E : EigenDecomp K n (distLaplacian K d) V lam) :
    lam ⟨n - 1, by omega⟩ = 0 ∧
    (∀ x : Fin n → K, sumK n x = 0 →
      lam ⟨n - 2, by omega⟩ * sumK n (fun i => x i * x i) ≤
      quadForm (distLaplacian K d) x) := by
  have hpsd : ∀ x : Fin n → K, (0 : K) ≤ quadForm (distLaplacian K d) x := by
    intro x
    apply le_of_mul_le_mul_leftK two_posK
    rw [mul_zeroK, laplacian_quadForm_identity d hsym x]
    apply sumK_nonneg; intro i
    apply sumK_nonneg; intro j
    exact R.mul_nonneg _ _ (ofNatK_nonneg _) (sq_nonnegK _)
  have hlam_nonneg : ∀ j : Fin n, (0 : K) ≤ lam j := by
    intro j; rw [← quadForm_col E j]; exact hpsd _
  have hquad_one : quadForm (distLaplacian K d) (fun _ => 1) = 0 := by
    have h2 : ofNatK K 2 * quadForm (distLaplacian K d) (fun _ => 1) = 0 := by
      rw [laplacian_quadForm_identity d hsym]
      have hz : ∀ i j : Fin n, ofNatK K (d i j) * (((1 : K) - 1) * ((1 : K) - 1)) = 0 := by
        intro i j; rw [sub_selfK, mul_zeroK, mul_zeroK]
      rw [sumK_congr (fun i => sumK_congr (fun j => hz i j))]
      rw [sumK_congr (fun i => sumK_zero n), sumK_zero n]
    exact eq_zero_of_mul_eq_zero_rightK two_posK (by rw [R.mul_comm]; exact h2)
  have hsum_lam_s : sumK n (fun j =>
      lam j * ((sumK n (fun i => V i j * 1)) * (sumK n (fun k => V k j * 1)))) = 0 := by
    rw [← quadForm_eq_eig E (fun _ => 1), hquad_one]
  have hterm_zero : ∀ j : Fin n,
      lam j * ((sumK n (fun i => V i j * 1)) * (sumK n (fun k => V k j * 1))) = 0 :=
    sumK_eq_zero_iff_nonneg
      (fun j => R.mul_nonneg _ _ (hlam_nonneg j) (sq_nonnegK _)) hsum_lam_s
  have hsum_s_pos : (0 : K) < sumK n (fun j =>
      (sumK n (fun i => V i j * 1)) * (sumK n (fun k => V k j * 1))) := by
    rw [sum_sq_proj_eq_norm_sq E (fun _ => 1)]
    have h1 : sumK n (fun _ => (1 : K) * 1) = ofNatK K n := by
      rw [sumK_congr (fun _ => R.one_mul 1), sumK_const, mul_oneK]
    rw [h1]
    exact ofNatK_pos (by omega)
  have hlam_last : lam ⟨n - 1, by omega⟩ = 0 := by
    by_cases hzero : lam ⟨n - 1, by omega⟩ = 0
    · exact hzero
    · exfalso
      have hpos_last : (0 : K) < lam ⟨n - 1, by omega⟩ := by
        rw [R.lt_iff_le_not_le]
        exact ⟨hlam_nonneg _, fun hle => hzero (R.le_antisymm _ _ hle (hlam_nonneg _))⟩
      have hall_zero : ∀ j : Fin n,
          (sumK n (fun i => V i j * 1)) * (sumK n (fun k => V k j * 1)) = 0 := by
        intro j
        have hlam_pos : (0 : K) < lam j :=
          lt_of_lt_of_leK hpos_last (E.sorted j ⟨n - 1, by omega⟩ (by dsimp; omega))
        have hj := hterm_zero j
        rw [R.mul_comm] at hj
        exact eq_zero_of_mul_eq_zero_rightK hlam_pos hj
      rw [sumK_congr hall_zero, sumK_zero] at hsum_s_pos
      exact not_le_of_ltK hsum_s_pos (R.le_refl 0)
  refine ⟨hlam_last, ?_⟩
  have hlast_const : ∀ i j : Fin n, V i ⟨n - 1, by omega⟩ = V j ⟨n - 1, by omega⟩ := by
    have hq0 : ofNatK K 2 * quadForm (distLaplacian K d) (fun i => V i ⟨n - 1, by omega⟩) = 0 := by
      rw [quadForm_col E ⟨n - 1, by omega⟩, hlam_last, mul_zeroK]
    rw [laplacian_quadForm_identity d hsym] at hq0
    have hrow0 := sumK_eq_zero_iff_nonneg
      (fun i => sumK_nonneg (fun j => R.mul_nonneg _ _ (ofNatK_nonneg _) (sq_nonnegK _))) hq0
    intro i j
    by_cases hij : i = j
    · rw [hij]
    · have hent0 := sumK_eq_zero_iff_nonneg
        (fun k => R.mul_nonneg _ _ (ofNatK_nonneg _) (sq_nonnegK _)) (hrow0 i) j
      have hdpos : (0 : K) < ofNatK K (d i j) := ofNatK_pos (hpos i j hij)
      rw [R.mul_comm] at hent0
      have hsq0 := eq_zero_of_mul_eq_zero_rightK hdpos hent0
      have hsub0 := eq_zero_of_sq_eq_zeroK hsq0
      have hadd := congrArg (fun t => t + V j ⟨n - 1, by omega⟩) hsub0
      rw [R.sub_eq_add_neg, R.add_assoc, R.add_left_neg, add_zeroK, R.zero_add] at hadd
      exact hadd
  intro x hxsum
  let c : Fin n → K := fun j => sumK n (fun i => V i j * x i)
  have hclast : c ⟨n - 1, by omega⟩ = 0 := by
    show sumK n (fun i => V i ⟨n - 1, by omega⟩ * x i) = 0
    have h1 : ∀ i : Fin n, V i ⟨n - 1, by omega⟩ * x i =
        V ⟨0, by omega⟩ ⟨n - 1, by omega⟩ * x i := by
      intro i; rw [hlast_const i ⟨0, by omega⟩]
    rw [sumK_congr h1, sumK_mul_left, hxsum, mul_zeroK]
  rw [quadForm_eq_eig E x, ← sum_sq_proj_eq_norm_sq E x, ← sumK_mul_left]
  apply sumK_le_sumK
  intro j
  by_cases hjl : j.val = n - 1
  · have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext hjl
    rw [hjeq]
    change lam ⟨n - 2, by omega⟩ * (c ⟨n - 1, by omega⟩ * c ⟨n - 1, by omega⟩) ≤
           lam ⟨n - 1, by omega⟩ * (c ⟨n - 1, by omega⟩ * c ⟨n - 1, by omega⟩)
    rw [hclast, mul_zeroK, mul_zeroK, mul_zeroK]
    exact R.le_refl 0
  · apply mul_le_mul_of_nonneg_rightK (sq_nonnegK _)
    exact E.sorted j ⟨n - 2, by omega⟩ (by dsimp; omega)

theorem quadForm_diff_basis {n : Nat} (d : Fin n → Fin n → Nat)
    (hsym : ∀ i j, d i j = d j i) (hdiag : ∀ i, d i i = 0)
    (a b : Fin n) (hab : a ≠ b) :
    let x : Fin n → K := fun i => if i = a then 1 else if i = b then -1 else 0
    sumK n x = 0 ∧
    sumK n (fun i => x i * x i) = ofNatK K 2 ∧
    quadForm (distLaplacian K d) x =
      ofNatK K (sumN n (fun k => d a k) + sumN n (fun k => d b k) + 2 * d a b) := by
  intro x
  have hxsum : sumK n x = 0 := by
    have hsplit : ∀ i : Fin n, x i = (if i = a then (1 : K) else 0) +
        (if i = b then -1 else 0) := by
      intro i
      by_cases ha : i = a
      · subst ha; simp only [x, ite_true, hab, ite_false, add_zeroK]
      · by_cases hb : i = b
        · subst hb; simp only [x, ha, ite_false, ite_true, R.zero_add]
        · simp only [x, ha, hb, ite_false, add_zeroK]
    rw [sumK_congr hsplit, sumK_add, sumK_ite_eq, sumK_ite_eq, add_right_negK]
  have hxnorm : sumK n (fun i => x i * x i) = ofNatK K 2 := by
    have hsplit : ∀ i : Fin n, x i * x i =
        (if i = a then (1 : K) else 0) + (if i = b then 1 else 0) := by
      intro i
      by_cases ha : i = a
      · subst ha; simp only [x, ite_true, hab, ite_false, R.one_mul, add_zeroK]
      · by_cases hb : i = b
        · subst hb; simp only [x, ha, ite_false, ite_true, neg_mul_negK, R.one_mul, R.zero_add]
        · simp only [x, ha, hb, ite_false, mul_zeroK, add_zeroK]
    rw [sumK_congr hsplit, sumK_add, sumK_ite_eq, sumK_ite_eq]
    simp only [ofNatK, R.zero_add]
  have hquad : quadForm (distLaplacian K d) x =
      ofNatK K (sumN n (fun k => d a k) + sumN n (fun k => d b k) + 2 * d a b) := by
    unfold quadForm
    have hinner : ∀ i : Fin n,
        sumK n (fun k => x i * (distLaplacian K d i k * x k)) =
        x i * (distLaplacian K d i a - distLaplacian K d i b) := by
      intro i
      have hterm : ∀ k : Fin n,
          x i * (distLaplacian K d i k * x k) =
          (if k = a then x i * distLaplacian K d i a else 0) +
          (if k = b then -(x i * distLaplacian K d i b) else 0) := by
        intro k
        by_cases hka : k = a
        · subst hka; simp only [x, ite_true, hab, ite_false, mul_oneK, add_zeroK]
        · by_cases hkb : k = b
          · subst hkb; simp only [x, hka, ite_false, ite_true, mul_negK, mul_oneK, R.zero_add]
          · simp only [x, hka, hkb, ite_false, mul_zeroK, add_zeroK]
      rw [sumK_congr hterm, sumK_add, sumK_ite_eq, sumK_ite_eq, mul_subK, R.sub_eq_add_neg]
    rw [sumK_congr hinner]
    have houter : ∀ i : Fin n,
        x i * (distLaplacian K d i a - distLaplacian K d i b) =
        (if i = a then distLaplacian K d a a - distLaplacian K d a b else 0) +
        (if i = b then -(distLaplacian K d b a - distLaplacian K d b b) else 0) := by
      intro i
      by_cases hia : i = a
      · subst hia; simp only [x, ite_true, hab, ite_false, R.one_mul, add_zeroK]
      · by_cases hib : i = b
        · subst hib; simp only [x, hia, ite_false, ite_true, neg_mulK, R.one_mul, R.zero_add]
        · simp only [x, hia, hib, ite_false, zero_mulK, add_zeroK]
    rw [sumK_congr houter, sumK_add, sumK_ite_eq, sumK_ite_eq]
    rw [distLaplacian_diag d hdiag a, distLaplacian_diag d hdiag b]
    have hba : distLaplacian K d b a = -ofNatK K (d a b) := by
      unfold distLaplacian
      have hba_ne : b ≠ a := fun h => hab h.symm
      simp only [hba_ne, ite_false, hsym b a, R.sub_eq_add_neg, R.zero_add]
    have hab' : distLaplacian K d a b = -ofNatK K (d a b) := by
      unfold distLaplacian
      simp only [hab, ite_false, R.sub_eq_add_neg, R.zero_add]
    rw [hab', hba]
    have h2d : ofNatK K (2 * d a b) = ofNatK K (d a b) + ofNatK K (d a b) := by
      rw [Nat.two_mul, ofNatK_add]
    rw [ofNatK_add, ofNatK_add, h2d]
    simp only [R.sub_eq_add_neg, neg_negK, neg_addK]
    calc (ofNatK K (sumN n (fun k => d a k)) + ofNatK K (d a b)) +
         (ofNatK K (d a b) + ofNatK K (sumN n (fun k => d b k)))
        = ofNatK K (sumN n (fun k => d a k)) +
          (ofNatK K (d a b) + (ofNatK K (d a b) + ofNatK K (sumN n (fun k => d b k)))) := by
            rw [R.add_assoc]
      _ = ofNatK K (sumN n (fun k => d a k)) +
          ((ofNatK K (d a b) + ofNatK K (d a b)) + ofNatK K (sumN n (fun k => d b k))) := by
            rw [R.add_assoc (ofNatK K (d a b))]
      _ = ofNatK K (sumN n (fun k => d a k)) +
          (ofNatK K (sumN n (fun k => d b k)) + (ofNatK K (d a b) + ofNatK K (d a b))) := by
            rw [R.add_comm (ofNatK K (d a b) + ofNatK K (d a b))]
      _ = (ofNatK K (sumN n (fun k => d a k)) + ofNatK K (sumN n (fun k => d b k))) +
          (ofNatK K (d a b) + ofNatK K (d a b)) := by rw [R.add_assoc]
  exact ⟨hxsum, hxnorm, hquad⟩

/-- **Master Rayleigh Disproof Criterion at `r = n - 2`:**
If `2 * B + Tr(a) + Tr(b) + 2 * d(a, b) < 2 * W` for some `a ≠ b`,
then `ofNatK K (W + B) < U_{n-2}(G)`. -/
theorem dl_disproof_from_edge_rayleigh {n : Nat} (hn : 3 ≤ n)
    (d : Fin n → Fin n → Nat)
    (hsym : ∀ i j, d i j = d j i)
    (hdiag : ∀ i, d i i = 0)
    (hpos : ∀ i j, i ≠ j → 1 ≤ d i j)
    {V : Fin n → Fin n → K} {lam : Fin n → K}
    (E : EigenDecomp K n (distLaplacian K d) V lam)
    (W B : Nat)
    (hW : sumN n (fun i => sumN n (fun j => d i j)) = 2 * W)
    (a b : Fin n) (hab : a ≠ b)
    (hgap : 2 * B + (sumN n (fun k => d a k) + sumN n (fun k => d b k) + 2 * d a b) < 2 * W) :
    ofNatK K (W + B) < topEigSum K lam (n - 2) (by omega) := by
  have hray := rayleigh_second_smallest (by omega) d hsym hpos E
  have hlast := hray.1
  have hdiff := quadForm_diff_basis (K := K) d hsym hdiag a b hab
  have hlam_bound : lam ⟨n - 2, by omega⟩ * ofNatK K 2 ≤
      ofNatK K (sumN n (fun k => d a k) + sumN n (fun k => d b k) + 2 * d a b) := by
    have h1 := hray.2 _ hdiff.1
    rwa [hdiff.2.1, hdiff.2.2] at h1
  have htrace : sumK n lam = ofNatK K (2 * W) := by
    rw [← trace_eq_sum_eigs E]
    rw [sumK_congr (fun i => distLaplacian_diag d hdiag i), ← ofNatK_sumN, hW]
  have hsplit : sumK n lam =
      topEigSum K lam (n - 2) (by omega) + lam ⟨n - 2, by omega⟩ := by
    rw [sumK_split (n - 2) (by omega) lam]
    unfold topEigSum
    congr 1
    have hrem : sumK n (fun i => if i.val < n - 2 then 0 else lam i) =
        lam ⟨n - 2, by omega⟩ := by
      have hs := sumK_single ⟨n - 2, by omega⟩ (fun i => if i.val < n - 2 then 0 else lam i) (by
        intro i hi
        by_cases hilt : i.val < n - 2
        · simp only [hilt, ite_true]
        · simp only [hilt, ite_false]
          have hlast_i : i = ⟨n - 1, by omega⟩ := Fin.ext (by
            have hne : i.val ≠ n - 2 := fun h => hi (Fin.ext (by dsimp; exact h))
            dsimp; omega)
          rw [hlast_i, hlast])
      simpa using hs
    exact hrem
  apply lt_of_mul_lt_mul_leftK two_posK
  have h2U : ofNatK K 2 * topEigSum K lam (n - 2) (by omega) + lam ⟨n - 2, by omega⟩ * ofNatK K 2 =
      ofNatK K (4 * W) := by
    rw [R.mul_comm (lam _), ← R.left_distrib, ← hsplit, htrace, ← ofNatK_mul]
    have h4 : 2 * (2 * W) = 4 * W := by omega
    rw [h4]
  have h2rhs_lt : ofNatK K 2 * ofNatK K (W + B) +
      ofNatK K (sumN n (fun k => d a k) + sumN n (fun k => d b k) + 2 * d a b) <
      ofNatK K (4 * W) := by
    rw [← ofNatK_mul, ← ofNatK_add]
    exact ofNatK_lt_ofNatK (by omega)
  have hle_sum : ofNatK K 2 * ofNatK K (W + B) + lam ⟨n - 2, by omega⟩ * ofNatK K 2 <
      ofNatK K 2 * topEigSum K lam (n - 2) (by omega) + lam ⟨n - 2, by omega⟩ * ofNatK K 2 := by
    rw [h2U]
    exact lt_of_le_of_ltK (R.add_le_add_left _ _ _ hlam_bound) h2rhs_lt
  have hcancel := add_lt_add_rightK (-(lam ⟨n - 2, by omega⟩ * ofNatK K 2)) hle_sum
  rwa [R.add_assoc, add_right_negK, add_zeroK, R.add_assoc, add_right_negK, add_zeroK] at hcancel

end RingTheory

/-! ## Section 4: Simple Graphs, Walks, Exact Shortest-Path Metric -/

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

inductive Walk {n : Nat} (G : SimpleGraph n) : Fin n → Fin n → Nat → Prop where
  | nil (u : Fin n) : Walk G u u 0
  | cons {u v w : Fin n} {k : Nat} : G.adj u v → Walk G v w k → Walk G u w (k + 1)

/-- `IsDist G d` certifies that `d u v` is the exact shortest-path distance in `G`. -/
structure IsDist {n : Nat} (G : SimpleGraph n) (d : Fin n → Fin n → Nat) : Prop where
  reachable : ∀ u v, Walk G u v (d u v)
  minimal : ∀ u v k, Walk G u v k → d u v ≤ k

theorem walk_append {n : Nat} {G : SimpleGraph n} {u v w : Fin n} {k1 k2 : Nat}
    (p : Walk G u v k1) (q : Walk G v w k2) : Walk G u w (k1 + k2) := by
  induction p with
  | nil _ => simpa using q
  | @cons u' v' w' k' hadj _ ih =>
    have h : Walk G u' w (k' + k2 + 1) := Walk.cons hadj (ih q)
    have hlen : k' + k2 + 1 = (k' + 1) + k2 := by omega
    rwa [hlen] at h

theorem walk_rev {n : Nat} {G : SimpleGraph n} {u v : Fin n} {k : Nat}
    (p : Walk G u v k) : Walk G v u k := by
  induction p with
  | nil u => exact Walk.nil u
  | cons hadj _ ih =>
    exact walk_append ih (Walk.cons (G.symm _ _ hadj) (Walk.nil _))

theorem minimal_of_lip {n : Nat} (G : SimpleGraph n) (d : Fin n → Fin n → Nat)
    (hdiag : ∀ u, d u u = 0)
    (hlip : ∀ u v w, G.adj u v → d u w ≤ d v w + 1) :
    ∀ u v k, Walk G u v k → d u v ≤ k := by
  intro u v k pw
  induction pw with
  | nil u => rw [hdiag u]; exact Nat.zero_le 0
  | @cons u' v' w' _ hadj _ ih =>
    have h1 := hlip u' v' w' hadj
    omega

def natDist (a b : Nat) : Nat := (a - b) + (b - a)

theorem natDist_symm (a b : Nat) : natDist a b = natDist b a := by unfold natDist; omega
theorem natDist_self (a : Nat) : natDist a a = 0 := by unfold natDist; omega

/-! ### 4.1 Path Graph `P_n` -/

def pathGraph (n : Nat) : SimpleGraph n where
  adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm _ _ h := h.symm
  loopless _ h := by omega

def pathDist (n : Nat) (u v : Fin n) : Nat := natDist u.val v.val

theorem path_walk_le {n : Nat} (u v : Fin n) (huv : u.val ≤ v.val) :
    Walk (pathGraph n) u v (v.val - u.val) := by
  generalize hk : v.val - u.val = k
  induction k generalizing u with
  | zero =>
    have heq : u = v := Fin.ext (by omega)
    rw [heq]; exact Walk.nil v
  | succ k ih =>
    have hadj : (pathGraph n).adj u ⟨u.val + 1, by omega⟩ := Or.inl rfl
    exact Walk.cons hadj (ih ⟨u.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))

theorem pathDist_isDist (n : Nat) : IsDist (pathGraph n) (pathDist n) where
  reachable u v := by
    unfold pathDist natDist
    by_cases h : u.val ≤ v.val
    · have : (u.val - v.val) + (v.val - u.val) = v.val - u.val := by omega
      rw [this]; exact path_walk_le u v h
    · have : (u.val - v.val) + (v.val - u.val) = u.val - v.val := by omega
      rw [this]; exact walk_rev (path_walk_le v u (by omega))
  minimal := minimal_of_lip (pathGraph n) (pathDist n)
    (fun u => natDist_self u.val)
    (fun u v w hadj => by unfold pathDist natDist; rcases hadj with h | h <;> omega)

theorem pathDist_symm (n : Nat) (u v : Fin n) : pathDist n u v = pathDist n v u :=
  natDist_symm u.val v.val

theorem pathDist_self (n : Nat) (u : Fin n) : pathDist n u u = 0 :=
  natDist_self u.val

theorem pathDist_pos (n : Nat) (u v : Fin n) (h : u ≠ v) : 1 ≤ pathDist n u v := by
  unfold pathDist natDist
  have : u.val ≠ v.val := fun hv => h (Fin.ext hv)
  omega

/-! ### 4.2 Non-Path Broom Tree `B_{n-2, 2}` -/

def broomGraph (n : Nat) : SimpleGraph n where
  adj u v :=
    (u.val < n - 1 ∧ v.val < n - 1 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
    (4 ≤ n ∧ u.val = n - 3 ∧ v.val = n - 1) ∨
    (4 ≤ n ∧ u.val = n - 1 ∧ v.val = n - 3)
  symm u v h := by
    rcases h with ⟨hu, hv, h1⟩ | ⟨hn, h1, h2⟩ | ⟨hn, h1, h2⟩
    · exact Or.inl ⟨hv, hu, h1.symm⟩
    · exact Or.inr (Or.inr ⟨hn, h2, h1⟩)
    · exact Or.inr (Or.inl ⟨hn, h2, h1⟩)
  loopless u h := by
    rcases h with ⟨_, _, h1⟩ | ⟨hn, h1, h2⟩ | ⟨hn, h1, h2⟩ <;> omega

/-- `B_{n-2, 2}` has a vertex of degree 3 (hence is NOT isomorphic to any path `P_n`). -/
theorem broom_has_deg3 {n : Nat} (hn : 4 ≤ n) :
    ∃ c a1 a2 a3 : Fin n,
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 ∧
      (broomGraph n).adj c a1 ∧ (broomGraph n).adj c a2 ∧ (broomGraph n).adj c a3 := by
  refine ⟨⟨n - 3, by omega⟩, ⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg Fin.val h; dsimp at this; omega
  · intro h; have := congrArg Fin.val h; dsimp at this; omega
  · intro h; have := congrArg Fin.val h; dsimp at this; omega
  · exact Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inr (by dsimp; omega)⟩
  · exact Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inl (by dsimp; omega)⟩
  · exact Or.inr (Or.inl ⟨hn, rfl, rfl⟩)

def broomDist (n : Nat) (u v : Fin n) : Nat :=
  if u.val < n - 1 ∧ v.val < n - 1 then natDist u.val v.val
  else if u.val = n - 1 ∧ v.val = n - 1 then 0
  else if u.val = n - 1 then
    if v.val = n - 2 then 2 else n - 2 - v.val
  else
    if u.val = n - 2 then 2 else n - 2 - u.val

theorem broom_backbone_walk {n : Nat} (u v : Fin n)
    (hu : u.val < n - 1) (hv : v.val < n - 1) (huv : u.val ≤ v.val) :
    Walk (broomGraph n) u v (v.val - u.val) := by
  generalize hk : v.val - u.val = k
  induction k generalizing u with
  | zero =>
    have heq : u = v := Fin.ext (by omega)
    rw [heq]; exact Walk.nil v
  | succ k ih =>
    have hadj : (broomGraph n).adj u ⟨u.val + 1, by omega⟩ :=
      Or.inl ⟨hu, by dsimp; omega, Or.inl rfl⟩
    exact Walk.cons hadj (ih ⟨u.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))

theorem broomDist_isDist {n : Nat} (hn : 4 ≤ n) : IsDist (broomGraph n) (broomDist n) where
  reachable u v := by
    unfold broomDist
    by_cases h1 : u.val < n - 1 ∧ v.val < n - 1
    · simp only [h1]
      unfold natDist
      by_cases huv : u.val ≤ v.val
      · have : (u.val - v.val) + (v.val - u.val) = v.val - u.val := by omega
        rw [this]; exact broom_backbone_walk u v h1.1 h1.2 huv
      · have : (u.val - v.val) + (v.val - u.val) = u.val - v.val := by omega
        rw [this]; exact walk_rev (broom_backbone_walk v u h1.2 h1.1 (by omega))
    · simp only [h1, ite_false]
      by_cases h2 : u.val = n - 1 ∧ v.val = n - 1
      · simp only [h2, ite_true]
        have heq : u = v := Fin.ext (by omega)
        rw [heq]; exact Walk.nil v
      · simp only [h2, ite_false]
        by_cases hu : u.val = n - 1
        · simp only [hu, ite_true]
          have hadj_uc : (broomGraph n).adj u ⟨n - 3, by omega⟩ := Or.inr (Or.inr ⟨hn, hu, rfl⟩)
          by_cases hv : v.val = n - 2
          · simp only [hv, ite_true]
            have hadj_cv : (broomGraph n).adj ⟨n - 3, by omega⟩ v :=
              Or.inl ⟨by dsimp; omega, by omega, Or.inl (by dsimp; omega)⟩
            exact Walk.cons hadj_uc (Walk.cons hadj_cv (Walk.nil v))
          · simp only [hv, ite_false]
            have hw := walk_rev (broom_backbone_walk v ⟨n - 3, by omega⟩ (by omega) (by dsimp; omega) (by dsimp; omega))
            have hstep := Walk.cons hadj_uc hw
            have hlen : n - 3 - v.val + 1 = n - 2 - v.val := by omega
            simpa [hlen] using hstep
        · simp only [hu, ite_false]
          have hv : v.val = n - 1 := by omega
          have hadj_vc : (broomGraph n).adj v ⟨n - 3, by omega⟩ := Or.inr (Or.inr ⟨hn, hv, rfl⟩)
          by_cases hu2 : u.val = n - 2
          · simp only [hu2, ite_true]
            have hadj_cu : (broomGraph n).adj ⟨n - 3, by omega⟩ u :=
              Or.inl ⟨by dsimp; omega, by omega, Or.inl (by dsimp; omega)⟩
            exact walk_rev (Walk.cons hadj_vc (Walk.cons hadj_cu (Walk.nil u)))
          · simp only [hu2, ite_false]
            have hw := walk_rev (broom_backbone_walk u ⟨n - 3, by omega⟩ (by omega) (by dsimp; omega) (by dsimp; omega))
            have hstep := walk_rev (Walk.cons hadj_vc hw)
            have hlen : n - 3 - u.val + 1 = n - 2 - u.val := by omega
            simpa [hlen] using hstep
  minimal := minimal_of_lip (broomGraph n) (broomDist n)
    (fun u => by
      unfold broomDist natDist
      by_cases h1 : u.val < n - 1
      · simp [h1]
      · have h2 : u.val = n - 1 := by omega
        simp [h2])
    (fun u v w hadj => by
      unfold broomDist natDist
      rcases hadj with ⟨hu, hv, he⟩ | ⟨_, hu, hv⟩ | ⟨_, hu, hv⟩ <;>
        repeat (first | split | omega))

theorem broomDist_symm {n : Nat} (u v : Fin n) : broomDist n u v = broomDist n v u := by
  unfold broomDist natDist
  repeat (first | split | omega)

theorem broomDist_self {n : Nat} (u : Fin n) : broomDist n u u = 0 := by
  unfold broomDist natDist
  by_cases h1 : u.val < n - 1
  · simp [h1]
  · have h2 : u.val = n - 1 := by omega
    simp [h2]

theorem broomDist_pos {n : Nat} (hn : 4 ≤ n) (u v : Fin n) (h : u ≠ v) :
    1 ≤ broomDist n u v := by
  have : u.val ≠ v.val := fun hv => h (Fin.ext hv)
  unfold broomDist natDist
  repeat (first | split | omega)

/-! ### 4.3 Non-Tree Unicyclic Lollipop `L_{n-3, 3}` -/

def lollipopGraph (n : Nat) : SimpleGraph n where
  adj u v :=
    (u.val + 1 = v.val ∨ v.val + 1 = u.val) ∨
    (4 ≤ n ∧ u.val = n - 3 ∧ v.val = n - 1) ∨
    (4 ≤ n ∧ u.val = n - 1 ∧ v.val = n - 3)
  symm u v h := by
    rcases h with h1 | ⟨hn, h1, h2⟩ | ⟨hn, h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr ⟨hn, h2, h1⟩)
    · exact Or.inr (Or.inl ⟨hn, h2, h1⟩)
  loopless u h := by
    rcases h with h1 | ⟨hn, h1, h2⟩ | ⟨hn, h1, h2⟩ <;> omega

/-- `L_{n-3, 3}` contains a triangle `K_3`, so it is neither a tree nor a path. -/
theorem lollipop_has_triangle {n : Nat} (hn : 4 ≤ n) :
    ∃ a b c : Fin n,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (lollipopGraph n).adj a b ∧ (lollipopGraph n).adj b c ∧ (lollipopGraph n).adj a c := by
  refine ⟨⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg Fin.val h; dsimp at this; omega
  · intro h; have := congrArg Fin.val h; dsimp at this; omega
  · intro h; have := congrArg Fin.val h; dsimp at this; omega
  · exact Or.inl (Or.inl (by dsimp; omega))
  · exact Or.inl (Or.inl (by dsimp; omega))
  · exact Or.inr (Or.inl ⟨hn, rfl, rfl⟩)

def lollipopDist (n : Nat) (u v : Fin n) : Nat :=
  if (u.val = n - 2 ∧ v.val = n - 1) ∨ (u.val = n - 1 ∧ v.val = n - 2) then 1
  else broomDist n u v

theorem broom_walk_to_lollipop {n : Nat} {u v : Fin n} {k : Nat}
    (pw : Walk (broomGraph n) u v k) : Walk (lollipopGraph n) u v k := by
  induction pw with
  | nil u => exact Walk.nil u
  | cons hadj _ ih =>
    apply Walk.cons _ ih
    rcases hadj with ⟨_, _, h1⟩ | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)

theorem lollipopDist_isDist {n : Nat} (hn : 4 ≤ n) : IsDist (lollipopGraph n) (lollipopDist n) where
  reachable u v := by
    unfold lollipopDist
    by_cases h : (u.val = n - 2 ∧ v.val = n - 1) ∨ (u.val = n - 1 ∧ v.val = n - 2)
    · simp only [h, ite_true]
      have hadj : (lollipopGraph n).adj u v := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Or.inl (by omega))
        · exact Or.inl (Or.inr (by omega))
      exact Walk.cons hadj (Walk.nil v)
    · simp only [h, ite_false]
      exact broom_walk_to_lollipop ((broomDist_isDist hn).reachable u v)
  minimal := minimal_of_lip (lollipopGraph n) (lollipopDist n)
    (fun u => by
      unfold lollipopDist
      have hne : ¬ ((u.val = n - 2 ∧ u.val = n - 1) ∨ (u.val = n - 1 ∧ u.val = n - 2)) := by omega
      simp only [hne, ite_false]
      exact broomDist_self u)
    (fun u v w hadj => by
      -- Fast case-split via explicit value of lollipopDist (avoid nested split blowup):
      have hval : ∀ a b : Fin n,
          lollipopDist n a b =
            if a.val = n - 1 ∧ b.val = n - 1 then 0
            else if a.val = n - 1 then n - 2 - b.val + (if b.val = n - 2 then 1 else 0)
            else if b.val = n - 1 then n - 2 - a.val + (if a.val = n - 2 then 1 else 0)
            else natDist a.val b.val := by
        intro a b
        unfold lollipopDist broomDist natDist
        by_cases ha : a.val = n - 1
        · by_cases hb : b.val = n - 1
          · simp [ha, hb]; omega
          · by_cases hb2 : b.val = n - 2
            · simp [ha, hb2, show n - 2 ≠ n - 1 by omega]
            · have hc : ¬ ((a.val = n - 2 ∧ b.val = n - 1) ∨ (a.val = n - 1 ∧ b.val = n - 2)) := by omega
              have h1 : ¬ (a.val < n - 1 ∧ b.val < n - 1) := by omega
              simp [ha, hb, hb2]
        · by_cases hb : b.val = n - 1
          · by_cases ha2 : a.val = n - 2
            · simp [hb, ha2, show n - 2 ≠ n - 1 by omega]
            · have hc : ¬ ((a.val = n - 2 ∧ b.val = n - 1) ∨ (a.val = n - 1 ∧ b.val = n - 2)) := by omega
              have h1 : ¬ (a.val < n - 1 ∧ b.val < n - 1) := by omega
              simp [ha, hb, ha2]
          · have h1 : a.val < n - 1 ∧ b.val < n - 1 := ⟨by omega, by omega⟩
            simp [ha, hb, h1]
      rw [hval u w, hval v w]
      unfold natDist
      rcases hadj with h1 | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
      · rcases h1 with h1 | h1 <;>
          by_cases hu : u.val = n - 1 <;> by_cases hv : v.val = n - 1 <;>
          by_cases hw : w.val = n - 1 <;> simp [hu, hv, hw] <;>
          repeat (first | split | omega)
      · by_cases hw : w.val = n - 1 <;>
          simp [h1, h2, hw, show n - 3 ≠ n - 1 by omega] <;>
          repeat (first | split | omega)
      · by_cases hw : w.val = n - 1 <;>
          simp [h1, h2, hw, show n - 3 ≠ n - 1 by omega] <;>
          repeat (first | split | omega))

theorem lollipopDist_symm {n : Nat} (u v : Fin n) : lollipopDist n u v = lollipopDist n v u := by
  unfold lollipopDist
  by_cases h1 : (u.val = n - 2 ∧ v.val = n - 1) ∨ (u.val = n - 1 ∧ v.val = n - 2)
  · have h2 : (v.val = n - 2 ∧ u.val = n - 1) ∨ (v.val = n - 1 ∧ u.val = n - 2) := by omega
    simp only [h1, h2, ite_true]
  · have h2 : ¬ ((v.val = n - 2 ∧ u.val = n - 1) ∨ (v.val = n - 1 ∧ u.val = n - 2)) := by omega
    simp only [h1, h2, ite_false]
    exact broomDist_symm u v

theorem lollipopDist_self {n : Nat} (hn : 4 ≤ n) (u : Fin n) : lollipopDist n u u = 0 := by
  unfold lollipopDist
  have h : ¬ ((u.val = n - 2 ∧ u.val = n - 1) ∨ (u.val = n - 1 ∧ u.val = n - 2)) := by omega
  simp only [h, ite_false]; exact broomDist_self u

theorem lollipopDist_pos {n : Nat} (hn : 4 ≤ n) (u v : Fin n) (h : u ≠ v) :
    1 ≤ lollipopDist n u v := by
  unfold lollipopDist
  by_cases h1 : (u.val = n - 2 ∧ v.val = n - 1) ∨ (u.val = n - 1 ∧ v.val = n - 2)
  · simp only [h1, ite_true]; exact Nat.le_refl 1
  · simp only [h1, ite_false]; exact broomDist_pos hn u v h

/-! ## Section 5: Exact Transmissions, Wiener Indices, and Subset Sums -/

/-- Binomial coefficient `C(k, 3) = k(k-1)(k-2) / 6`. -/
def choose3 (k : Nat) : Nat := (k * (k - 1) * (k - 2)) / 6

theorem six_mul_choose3 (k : Nat) : 6 * choose3 k = k * (k - 1) * (k - 2) := by
  unfold choose3
  have hdvd : 6 ∣ k * (k - 1) * (k - 2) := by
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      rcases ih with ⟨q, hq⟩
      cases k with
      | zero => exact ⟨0, rfl⟩
      | succ k =>
        cases k with
        | zero => exact ⟨0, rfl⟩
        | succ k =>
          have h2 : 2 ∣ (k + 2) * (k + 1) := by
            clear q hq
            induction k with
            | zero => exact ⟨1, rfl⟩
            | succ k ih2 =>
              rcases ih2 with ⟨p, hp⟩
              refine ⟨p + k + 2, ?_⟩
              have hexp : (k + 1 + 2) * (k + 1 + 1) = (k + 2) * (k + 1) + 2 * (k + 2) := by
                have h1 : k + 1 + 2 = (k + 1) + 2 := by omega
                have h2' : k + 1 + 1 = k + 2 := by omega
                rw [h1, h2', Nat.add_mul, Nat.mul_comm (k + 1) (k + 2)]
              omega
          rcases h2 with ⟨p, hp⟩
          refine ⟨q + p, ?_⟩
          have hstep : (k + 3) * (k + 2) * (k + 1) =
              (k + 2) * (k + 1) * k + 3 * ((k + 2) * (k + 1)) := by
            calc (k + 3) * (k + 2) * (k + 1)
                = (k + 3) * ((k + 2) * (k + 1)) := Nat.mul_assoc _ _ _
              _ = k * ((k + 2) * (k + 1)) + 3 * ((k + 2) * (k + 1)) := Nat.add_mul k 3 _
              _ = (k + 2) * (k + 1) * k + 3 * ((k + 2) * (k + 1)) := by rw [Nat.mul_comm k _]
          have hs1 : k + 1 + 1 + 1 - 1 = k + 2 := by omega
          have hs2 : k + 1 + 1 + 1 - 2 = k + 1 := by omega
          have hs3 : k + 1 + 1 - 1 = k + 1 := by omega
          have hs4 : k + 1 + 1 - 2 = k := by omega
          rw [hs1, hs2]
          rw [hs3, hs4] at hq
          have heq3 : k + 1 + 1 + 1 = k + 3 := by omega
          have heq2 : k + 1 + 1 = k + 2 := by omega
          rw [heq3]
          rw [heq2] at hq
          omega
  exact Nat.mul_div_cancel' hdvd

theorem sumN_add (m : Nat) (f g : Fin m → Nat) :
    sumN m (fun i => f i + g i) = sumN m f + sumN m g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumN, ih]; omega

theorem sumN_const (m c : Nat) : sumN m (fun _ => c) = m * c := by
  induction m with
  | zero => simp [sumN]
  | succ m ih => simp only [sumN, ih, Nat.succ_mul]

theorem sumN_mul_left (m c : Nat) (f : Fin m → Nat) :
    sumN m (fun i => c * f i) = c * sumN m f := by
  induction m with
  | zero => simp [sumN]
  | succ m ih => simp only [sumN, ih, Nat.mul_add]

theorem sumN_single {m : Nat} (k : Fin m) (f : Fin m → Nat)
    (h : ∀ i, i ≠ k → f i = 0) : sumN m f = f k := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [sumN]
    by_cases hk : k.val < m
    · have hlast : f ⟨m, Nat.lt_succ_self m⟩ = 0 :=
        h ⟨m, Nat.lt_succ_self m⟩ (fun heq => by have := congrArg Fin.val heq; dsimp at this; omega)
      rw [hlast, Nat.add_zero]
      exact ih ⟨k.val, hk⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i hi =>
        h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (fun heq => hi (Fin.ext (by
          have := congrArg Fin.val heq; dsimp at this ⊢; exact this))))
    · have hk_eq : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
      rw [hk_eq]
      have hprev : sumN m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
        rw [sumN_congr (g := fun _ => 0)]
        · exact sumN_const m 0
        · intro i
          exact h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (fun heq => by
            have := congrArg Fin.val heq; rw [hk_eq] at this; dsimp at this; omega)
      rw [hprev, Nat.zero_add]

theorem sumN_split_lt {n : Nat} (k : Nat) (hk : k ≤ n) (f : Fin n → Nat) :
    sumN n f =
      sumN k (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) +
      sumN n (fun i => if i.val < k then 0 else f i) := by
  induction n with
  | zero =>
    cases k with
    | zero => rfl
    | succ _ => omega
  | succ n ih =>
    by_cases hkn : k ≤ n
    · simp only [sumN]
      have hnot : ¬ (n < k) := by omega
      simp only [hnot, ite_false]
      have h1 := ih hkn (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      dsimp at h1 ⊢
      omega
    · have heq : k = n + 1 := by omega
      subst heq
      simp only [sumN, Nat.lt_succ_self, ite_true]
      have hz : sumN n (fun i => if i.val < n + 1 then 0 else f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
        rw [sumN_congr (g := fun _ => 0)]
        · exact sumN_const n 0
        · intro i; simp only [Nat.lt_succ_of_lt i.isLt, ite_true]
      omega

theorem sumN_id_doubled (m : Nat) : 2 * sumN m (fun j => j.val) = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumN]
    rw [Nat.mul_add, ih]
    cases m with
    | zero => rfl
    | succ m =>
      have hs : m + 1 + 1 - 1 = m + 1 := by omega
      have hs2 : m + 1 - 1 = m := by omega
      rw [hs, hs2]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

theorem sumN_sq_six (m : Nat) :
    6 * sumN m (fun j => j.val * j.val) = m * (m - 1) * (2 * m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumN]
    rw [Nat.mul_add, ih]
    cases m with
    | zero => rfl
    | succ m =>
      have h1 : m + 1 + 1 - 1 = m + 1 := by omega
      have h2 : 2 * (m + 1 + 1) - 1 = 2 * m + 3 := by omega
      have h3 : m + 1 - 1 = m := by omega
      have h4 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h1, h2, h3, h4]
      have hA : (m + 1) * m * (2 * m + 1) + 6 * ((m + 1) * (m + 1)) =
                (m + 1) * (m * (2 * m + 1) + 6 * (m + 1)) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc 6, Nat.mul_comm 6 (m + 1),
            Nat.mul_assoc (m + 1) 6 (m + 1), ← Nat.mul_add]
        rw [Nat.mul_comm (m + 1) 6]
      have hB : (m + 1 + 1) * (m + 1) * (2 * m + 3) =
                (m + 1) * ((m + 2) * (2 * m + 3)) := by
        rw [Nat.mul_comm (m + 1 + 1) (m + 1), Nat.mul_assoc]
      rw [hA, hB]
      congr 1
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
      omega

theorem sumN_shift_down (a b : Nat) (hab : a ≤ b) :
    2 * sumN b (fun j => if j.val < a then 0 else j.val - a) = (b - a) * (b - a - 1) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ b ih =>
    by_cases h : a ≤ b
    · simp only [sumN]
      have hnot : ¬ (b < a) := by omega
      simp only [hnot, ite_false]
      rw [Nat.mul_add, ih h]
      have h2 : b + 1 - a - 1 = b - a := by omega
      have h1 : b + 1 - a = (b - a) + 1 := by omega
      rw [h2, h1]
      cases hd : b - a with
      | zero => rfl
      | succ d =>
        have hs : d + 1 - 1 = d := by omega
        rw [hs]
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
    · have heq : a = b + 1 := by omega
      subst heq
      have hz : sumN (b + 1) (fun j => if j.val < b + 1 then 0 else j.val - (b + 1)) = 0 := by
        rw [sumN_congr (g := fun _ => 0)]
        · exact sumN_const _ 0
        · intro j; simp only [j.isLt, ite_true]
      rw [hz]; simp

theorem sumN_rev_id (k : Nat) :
    2 * sumN k (fun j => k - j.val) = k * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumN]
    have hsplit : sumN k (fun j => k + 1 - j.val) = sumN k (fun j => (k - j.val) + 1) := by
      apply sumN_congr; intro j; omega
    rw [hsplit, sumN_add, sumN_const, Nat.mul_one]
    have hlast : k + 1 - k = 1 := by omega
    rw [hlast, Nat.mul_add, Nat.mul_add, ih]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

/-- Exact transmission of vertex `u` in `P_n`. -/
theorem path_trans_doubled {n : Nat} (u : Fin n) :
    2 * sumN n (fun v => pathDist n u v) =
    u.val * (u.val + 1) + (n - 1 - u.val) * (n - u.val) := by
  rw [sumN_split_lt u.val (Nat.le_of_lt u.isLt), Nat.mul_add]
  have hleft : sumN u.val (fun i => pathDist n u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt u.isLt)⟩) =
      sumN u.val (fun i => u.val - i.val) := by
    apply sumN_congr; intro i
    unfold pathDist natDist; dsimp; omega
  have hright : sumN n (fun i => if i.val < u.val then 0 else pathDist n u i) =
      sumN n (fun i => if i.val < u.val then 0 else i.val - u.val) := by
    apply sumN_congr; intro i
    by_cases hi : i.val < u.val
    · simp only [hi, ite_true]
    · simp only [hi, ite_false]; unfold pathDist natDist; omega
  rw [hleft, hright, sumN_rev_id u.val, sumN_shift_down u.val n (Nat.le_of_lt u.isLt)]
  have hsub : n - u.val - 1 = n - 1 - u.val := by omega
  rw [hsub, Nat.mul_comm (n - u.val) (n - 1 - u.val)]

/-- `3 * ∑_{u < n} u(u+1) = (n-1) n (n+1)`. -/
theorem sumN_consec_prod (n : Nat) :
    3 * sumN n (fun u => u.val * (u.val + 1)) = (n - 1) * n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumN]
    rw [Nat.mul_add, ih]
    cases n with
    | zero => rfl
    | succ n =>
      have hs1 : n + 1 - 1 = n := by omega
      have hs2 : n + 1 + 1 - 1 = n + 1 := by omega
      rw [hs1, hs2]
      have hA : n * (n + 1) * (n + 1 + 1) + 3 * ((n + 1) * (n + 1 + 1)) =
                (n + 3) * ((n + 1) * (n + 2)) := by
        rw [Nat.mul_assoc n (n + 1) (n + 1 + 1)]
        have heq2 : n + 1 + 1 = n + 2 := by omega
        rw [heq2, ← Nat.add_mul]
      have hB : (n + 1) * (n + 1 + 1) * (n + 1 + 1 + 1) =
                (n + 3) * ((n + 1) * (n + 2)) := by
        have heq2 : n + 1 + 1 = n + 2 := by omega
        have heq3 : n + 1 + 1 + 1 = n + 3 := by omega
        rw [heq2, heq3, Nat.mul_comm ((n + 1) * (n + 2)) (n + 3)]
      rw [hA, hB]

/-- Reversal symmetry of finite sums: `∑_{u<n} f(n - 1 - u) = ∑_{u<n} f(u)`. -/
theorem sumN_rev (n : Nat) (f : Nat → Nat) :
    sumN n (fun u => f (n - 1 - u.val)) = sumN n (fun u => f u.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    -- Peel off index 0 on LHS and index n on RHS? Easier: prove general shift by induction on n:
    -- Actually prove `sumN n (fun u => f (k + n - 1 - u)) = sumN n (fun u => f (k + u))`
    have hgen : ∀ (m k : Nat),
        sumN m (fun u => f (k + (m - 1 - u.val))) = sumN m (fun u => f (k + u.val)) := by
      intro m
      induction m with
      | zero => intro k; rfl
      | succ m ihm =>
        intro k
        -- On LHS: last term is u = m -> k + 0 = k; prefix u < m has k + (m - u) = (k + 1) + (m - 1 - u)
        simp only [sumN]
        have hlast : k + (m + 1 - 1 - m) = k := by omega
        rw [hlast]
        have hpref : sumN m (fun u => f (k + (m + 1 - 1 - u.val))) =
            sumN m (fun u => f ((k + 1) + (m - 1 - u.val))) := by
          apply sumN_congr; intro u; congr 1; omega
        rw [hpref, ihm (k + 1)]
        -- Now LHS = sum_{u<m} f(k + 1 + u) + f(k); RHS = sum_{u<m} f(k + u) + f(k + m)
        -- Prove sum_{u<m} f(k + 1 + u) + f(k) = sum_{u<m} f(k + u) + f(k + m) by induction on m:
        have htelescope : ∀ (t : Nat),
            sumN t (fun u => f (k + 1 + u.val)) + f k =
            sumN t (fun u => f (k + u.val)) + f (k + t) := by
          intro t
          induction t with
          | zero => simp [sumN]
          | succ t iht =>
            simp only [sumN]
            have heq : k + 1 + t = k + (t + 1) := by omega
            rw [heq]
            omega
        exact htelescope m
    have h0 := hgen (n + 1) 0
    simpa only [Nat.zero_add] using h0

/-- Exact Wiener index of `P_n`: `∑_u Tr_{P_n}(u) = 2 * C(n+1, 3)`. -/
theorem path_wiener (n : Nat) :
    sumN n (fun u => sumN n (fun v => pathDist n u v)) = 2 * choose3 (n + 1) := by
  have h6 : 6 * sumN n (fun u => sumN n (fun v => pathDist n u v)) =
      6 * (2 * choose3 (n + 1)) := by
    have h12 : 6 * (2 * choose3 (n + 1)) = 2 * ((n - 1) * n * (n + 1)) := by
      have hc := six_mul_choose3 (n + 1)
      have hs1 : n + 1 - 1 = n := by omega
      have hs2 : n + 1 - 2 = n - 1 := by omega
      rw [hs1, hs2] at hc
      have hcomm : (n + 1) * n * (n - 1) = (n - 1) * n * (n + 1) := by
        rw [Nat.mul_comm (n + 1) n, Nat.mul_assoc, Nat.mul_comm (n + 1) (n - 1),
            ← Nat.mul_assoc, Nat.mul_comm n (n - 1)]
      omega
    rw [h12]
    have hmul : 6 * sumN n (fun u => sumN n (fun v => pathDist n u v)) =
        3 * sumN n (fun u => 2 * sumN n (fun v => pathDist n u v)) := by
      rw [sumN_mul_left, ← Nat.mul_assoc]
    rw [hmul, sumN_congr (fun u => path_trans_doubled u), sumN_add]
    have hrev : sumN n (fun u => (n - 1 - u.val) * (n - u.val)) =
        sumN n (fun u => u.val * (u.val + 1)) := by
      have h1 : sumN n (fun u => (n - 1 - u.val) * (n - u.val)) =
          sumN n (fun u => (n - 1 - u.val) * ((n - 1 - u.val) + 1)) := by
        apply sumN_congr; intro u
        have : n - u.val = (n - 1 - u.val) + 1 := by omega
        rw [this]
      rw [h1]
      exact sumN_rev n (fun t => t * (t + 1))
    rw [hrev, Nat.mul_add, sumN_consec_prod]
    omega
  omega

/-- Exact comparison between `Tr_{B}(u)` and `Tr_{P}(u)` for every vertex `u` of `B_{n-2, 2}`. -/
theorem broom_trans_rel {n : Nat} (hn : 4 ≤ n) (u : Fin n) :
    (u.val < n - 2 → sumN n (fun v => broomDist n u v) + 1 = sumN n (fun v => pathDist n u v)) ∧
    (u.val = n - 2 → sumN n (fun v => broomDist n u v) = sumN n (fun v => pathDist n u v) + 1) ∧
    (u.val = n - 1 → sumN n (fun v => broomDist n u v) + (n - 3) = sumN n (fun v => pathDist n u v)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hu
    -- For v < n-1: broomDist = pathDist; for v = n-1: broomDist + 1 = pathDist
    have hsplit_b := sumN_split_lt (n - 1) (by omega) (fun v => broomDist n u v)
    have hsplit_p := sumN_split_lt (n - 1) (by omega) (fun v => pathDist n u v)
    rw [hsplit_b, hsplit_p]
    have hpref : sumN (n - 1) (fun v => broomDist n u ⟨v.val, by omega⟩) =
        sumN (n - 1) (fun v => pathDist n u ⟨v.val, by omega⟩) := by
      apply sumN_congr; intro v
      unfold broomDist pathDist; dsimp
      have hc : u.val < n - 1 ∧ v.val < n - 1 := ⟨by omega, v.isLt⟩
      simp [hc]
    have hlast_b : sumN n (fun v => if v.val < n - 1 then 0 else broomDist n u v) =
        n - 2 - u.val := by
      rw [sumN_single ⟨n - 1, by omega⟩ (fun v => if v.val < n - 1 then 0 else broomDist n u v) (fun i hi => by
        have hilt : i.val < n - 1 := by
          have : i.val ≠ n - 1 := fun h => hi (Fin.ext (by dsimp; exact h))
          omega
        simp only [hilt, ite_true])]
      dsimp
      have hnot : ¬ (n - 1 < n - 1) := by omega
      simp only [hnot, ite_false]
      unfold broomDist; dsimp
      have h1 : ¬ (u.val < n - 1 ∧ n - 1 < n - 1) := by omega
      have h2 : ¬ (u.val = n - 1 ∧ n - 1 = n - 1) := by omega
      have h3 : ¬ (u.val = n - 1) := by omega
      have h4 : ¬ (u.val = n - 2) := by omega
      simp [h3, h4]
    have hlast_p : sumN n (fun v => if v.val < n - 1 then 0 else pathDist n u v) =
        n - 1 - u.val := by
      rw [sumN_single ⟨n - 1, by omega⟩ (fun v => if v.val < n - 1 then 0 else pathDist n u v) (fun i hi => by
        have hilt : i.val < n - 1 := by
          have : i.val ≠ n - 1 := fun h => hi (Fin.ext (by dsimp; exact h))
          omega
        simp only [hilt, ite_true])]
      dsimp
      have hnot : ¬ (n - 1 < n - 1) := by omega
      simp only [hnot, ite_false]
      unfold pathDist natDist; dsimp; omega
    rw [hpref, hlast_b, hlast_p]; omega
  · intro hu
    have hsplit_b := sumN_split_lt (n - 1) (by omega) (fun v => broomDist n u v)
    have hsplit_p := sumN_split_lt (n - 1) (by omega) (fun v => pathDist n u v)
    rw [hsplit_b, hsplit_p]
    have hpref : sumN (n - 1) (fun v => broomDist n u ⟨v.val, by omega⟩) =
        sumN (n - 1) (fun v => pathDist n u ⟨v.val, by omega⟩) := by
      apply sumN_congr; intro v
      unfold broomDist pathDist; dsimp
      have hc : u.val < n - 1 ∧ v.val < n - 1 := ⟨by omega, v.isLt⟩
      simp [hc]
    have hlast_b : sumN n (fun v => if v.val < n - 1 then 0 else broomDist n u v) = 2 := by
      rw [sumN_single ⟨n - 1, by omega⟩ (fun v => if v.val < n - 1 then 0 else broomDist n u v) (fun i hi => by
        have hilt : i.val < n - 1 := by
          have : i.val ≠ n - 1 := fun h => hi (Fin.ext (by dsimp; exact h))
          omega
        simp only [hilt, ite_true])]
      dsimp
      have hnot : ¬ (n - 1 < n - 1) := by omega
      simp only [hnot, ite_false]
      unfold broomDist; dsimp
      have h1 : ¬ (u.val < n - 1 ∧ n - 1 < n - 1) := by omega
      have h2 : ¬ (u.val = n - 1 ∧ n - 1 = n - 1) := by omega
      have h3 : ¬ (u.val = n - 1) := by omega
      simp [hu, show n - 2 ≠ n - 1 by omega]
    have hlast_p : sumN n (fun v => if v.val < n - 1 then 0 else pathDist n u v) = 1 := by
      rw [sumN_single ⟨n - 1, by omega⟩ (fun v => if v.val < n - 1 then 0 else pathDist n u v) (fun i hi => by
        have hilt : i.val < n - 1 := by
          have : i.val ≠ n - 1 := fun h => hi (Fin.ext (by dsimp; exact h))
          omega
        simp only [hilt, ite_true])]
      dsimp
      have hnot : ¬ (n - 1 < n - 1) := by omega
      simp only [hnot, ite_false]
      unfold pathDist natDist; dsimp; omega
    rw [hpref, hlast_b, hlast_p]
  · intro hu
    have hsplit_b := sumN_split_lt (n - 2) (by omega) (fun v => broomDist n u v)
    have hsplit_p := sumN_split_lt (n - 2) (by omega) (fun v => pathDist n u v)
    rw [hsplit_b, hsplit_p]
    have hpref : sumN (n - 2) (fun v => broomDist n u ⟨v.val, by omega⟩) + (n - 2) =
        sumN (n - 2) (fun v => pathDist n u ⟨v.val, by omega⟩) := by
      have hadd : sumN (n - 2) (fun v => broomDist n u ⟨v.val, by omega⟩ + 1) =
          sumN (n - 2) (fun v => pathDist n u ⟨v.val, by omega⟩) := by
        apply sumN_congr; intro v
        unfold broomDist pathDist natDist; dsimp
        have h1 : ¬ (u.val < n - 1 ∧ v.val < n - 1) := by omega
        have h2 : ¬ (u.val = n - 1 ∧ v.val = n - 1) := by omega
        have hv : ¬ (v.val = n - 2) := by omega
        simp only [h1, h2, hv, ite_false]
        have hu' : u.val = n - 1 := hu
        simp only [hu', ite_true]
        omega
      rw [sumN_add, sumN_const, Nat.mul_one] at hadd
      exact hadd
    have htail_b : sumN n (fun v => if v.val < n - 2 then 0 else broomDist n u v) = 2 := by
      rw [sumN_single ⟨n - 2, by omega⟩ (fun v => if v.val < n - 2 then 0 else broomDist n u v) (fun i hi => by
        by_cases hilt : i.val < n - 2
        · simp only [hilt, ite_true]
        · simp only [hilt, ite_false]
          have hieq : i = u := Fin.ext (by
            have : i.val ≠ n - 2 := fun h => hi (Fin.ext (by dsimp; exact h))
            omega)
          rw [hieq]; exact broomDist_self u)]
      dsimp
      have hnot : ¬ (n - 2 < n - 2) := by omega
      simp only [hnot, ite_false]
      unfold broomDist; dsimp
      have h1 : ¬ (u.val < n - 1 ∧ n - 2 < n - 1) := by omega
      have h2 : ¬ (u.val = n - 1 ∧ n - 2 = n - 1) := by omega
      simp [hu, show n - 2 ≠ n - 1 by omega]
    have htail_p : sumN n (fun v => if v.val < n - 2 then 0 else pathDist n u v) = 1 := by
      rw [sumN_single ⟨n - 2, by omega⟩ (fun v => if v.val < n - 2 then 0 else pathDist n u v) (fun i hi => by
        by_cases hilt : i.val < n - 2
        · simp only [hilt, ite_true]
        · simp only [hilt, ite_false]
          have hieq : i = u := Fin.ext (by
            have : i.val ≠ n - 2 := fun h => hi (Fin.ext (by dsimp; exact h))
            omega)
          rw [hieq]; exact pathDist_self n u)]
      dsimp
      have hnot : ¬ (n - 2 < n - 2) := by omega
      simp only [hnot, ite_false]
      unfold pathDist natDist; dsimp; omega
    rw [htail_b, htail_p]; omega

/-- Exact Wiener index of `B_{n-2, 2}`: `2 * W(B_{n-2, 2}) = 2 * (C(n+1, 3) - (n - 3))`. -/
theorem broom_wiener {n : Nat} (hn : 4 ≤ n) :
    sumN n (fun u => sumN n (fun v => broomDist n u v)) + 2 * (n - 3) = 2 * choose3 (n + 1) := by
  rw [← path_wiener n]
  rw [sumN_split_lt (n - 2) (by omega) (fun u => sumN n (fun v => broomDist n u v))]
  rw [sumN_split_lt (n - 2) (by omega) (fun u => sumN n (fun v => pathDist n u v))]
  have hpref : sumN (n - 2) (fun u => sumN n (fun v => broomDist n ⟨u.val, by omega⟩ v)) + (n - 2) =
      sumN (n - 2) (fun u => sumN n (fun v => pathDist n ⟨u.val, by omega⟩ v)) := by
    have h1 : sumN (n - 2) (fun u => sumN n (fun v => broomDist n ⟨u.val, by omega⟩ v) + 1) =
        sumN (n - 2) (fun u => sumN n (fun v => pathDist n ⟨u.val, by omega⟩ v)) := by
      apply sumN_congr; intro u
      exact (broom_trans_rel hn ⟨u.val, by omega⟩).1 u.isLt
    rw [sumN_add, sumN_const, Nat.mul_one] at h1
    exact h1
  -- Tail consists of u = n - 2 and u = n - 1
  have htail : ∀ (f : Fin n → Nat),
      sumN n (fun u => if u.val < n - 2 then 0 else f u) =
      f ⟨n - 2, by omega⟩ + f ⟨n - 1, by omega⟩ := by
    intro f
    rw [sumN_split_lt (n - 1) (by omega)]
    have hfirst : sumN (n - 1) (fun u => if u.val < n - 2 then 0 else f ⟨u.val, by omega⟩) =
        f ⟨n - 2, by omega⟩ := by
      have hs := sumN_single ⟨n - 2, by omega⟩
        (fun u : Fin (n - 1) => if u.val < n - 2 then 0 else f ⟨u.val, by omega⟩) (by
          intro i hi
          have hilt : i.val < n - 2 := by
            have : i.val ≠ n - 2 := fun h => hi (Fin.ext h)
            omega
          simp only [hilt, ite_true])
      have hnot : ¬ (n - 2 < n - 2) := by omega
      simpa only [hnot, ite_false] using hs
    have hsecond : sumN n (fun u => if u.val < n - 1 then 0 else if u.val < n - 2 then 0 else f u) =
        f ⟨n - 1, by omega⟩ := by
      have hs := sumN_single ⟨n - 1, by omega⟩
        (fun u : Fin n => if u.val < n - 1 then 0 else if u.val < n - 2 then 0 else f u) (by
          intro i hi
          have hilt : i.val < n - 1 := by
            have : i.val ≠ n - 1 := fun h => hi (Fin.ext h)
            omega
          simp only [hilt, ite_true])
      have h1 : ¬ (n - 1 < n - 1) := by omega
      have h2 : ¬ (n - 1 < n - 2) := by omega
      simpa only [h1, h2, ite_false] using hs
    rw [hfirst, hsecond]
  rw [htail, htail]
  have hnm2 := (broom_trans_rel hn ⟨n - 2, by omega⟩).2.1 rfl
  have hnm1 := (broom_trans_rel hn ⟨n - 1, by omega⟩).2.2 rfl
  omega

/-- Exact comparison between `Tr_L(u)` and `Tr_B(u)` for every vertex `u` of `L_{n-3, 3}`. -/
theorem lollipop_trans_rel {n : Nat} (hn : 4 ≤ n) (u : Fin n) :
    (u.val < n - 2 → sumN n (fun v => lollipopDist n u v) = sumN n (fun v => broomDist n u v)) ∧
    (u.val = n - 2 → sumN n (fun v => lollipopDist n u v) + 1 = sumN n (fun v => broomDist n u v)) ∧
    (u.val = n - 1 → sumN n (fun v => lollipopDist n u v) + 1 = sumN n (fun v => broomDist n u v)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hu
    apply sumN_congr; intro v
    unfold lollipopDist
    have hne : ¬ ((u.val = n - 2 ∧ v.val = n - 1) ∨ (u.val = n - 1 ∧ v.val = n - 2)) := by omega
    simp only [hne, ite_false]
  · intro hu
    -- Differs only at v = n - 1: lollipopDist = 1 vs broomDist = 2
    have hadd : sumN n (fun v => lollipopDist n u v + (if v = ⟨n - 1, by omega⟩ then 1 else 0)) =
        sumN n (fun v => broomDist n u v) := by
      apply sumN_congr; intro v
      unfold lollipopDist
      by_cases hv : v = ⟨n - 1, by omega⟩
      · subst hv; dsimp
        have hc : (u.val = n - 2 ∧ n - 1 = n - 1) ∨ (u.val = n - 1 ∧ n - 1 = n - 2) := Or.inl ⟨hu, rfl⟩
        simp only [ite_true]
        unfold broomDist; dsimp
        have h1 : ¬ (u.val < n - 1 ∧ n - 1 < n - 1) := by omega
        have h2 : ¬ (u.val = n - 1 ∧ n - 1 = n - 1) := by omega
        have h3 : ¬ (u.val = n - 1) := by omega
        simp [hu, show n - 2 ≠ n - 1 by omega]
      · have hvval : v.val ≠ n - 1 := fun h => hv (Fin.ext (by dsimp; exact h))
        have hc : ¬ ((u.val = n - 2 ∧ v.val = n - 1) ∨ (u.val = n - 1 ∧ v.val = n - 2)) := by omega
        simp only [hv, hc, ite_false, Nat.add_zero]
    rw [sumN_add] at hadd
    have hs := sumN_single ⟨n - 1, by omega⟩ (fun v : Fin n => if v = ⟨n - 1, by omega⟩ then 1 else 0)
      (fun i hi => by simp [hi])
    simp only [ite_true] at hs
    rw [hs] at hadd
    exact hadd
  · intro hu
    -- Differs only at v = n - 2: lollipopDist = 1 vs broomDist = 2
    have hadd : sumN n (fun v => lollipopDist n u v + (if v = ⟨n - 2, by omega⟩ then 1 else 0)) =
        sumN n (fun v => broomDist n u v) := by
      apply sumN_congr; intro v
      unfold lollipopDist
      by_cases hv : v = ⟨n - 2, by omega⟩
      · subst hv; dsimp
        have hc : (u.val = n - 2 ∧ n - 2 = n - 1) ∨ (u.val = n - 1 ∧ n - 2 = n - 2) := Or.inr ⟨hu, rfl⟩
        simp only [ite_true]
        unfold broomDist; dsimp
        have h1 : ¬ (u.val < n - 1 ∧ n - 2 < n - 1) := by omega
        have h2 : ¬ (u.val = n - 1 ∧ n - 2 = n - 1) := by omega
        simp [hu, show n - 2 ≠ n - 1 by omega]
      · have hvval : v.val ≠ n - 2 := fun h => hv (Fin.ext (by dsimp; exact h))
        have hc : ¬ ((u.val = n - 2 ∧ v.val = n - 1) ∨ (u.val = n - 1 ∧ v.val = n - 2)) := by omega
        simp only [hv, hc, ite_false, Nat.add_zero]
    rw [sumN_add] at hadd
    have hs := sumN_single ⟨n - 2, by omega⟩ (fun v : Fin n => if v = ⟨n - 2, by omega⟩ then 1 else 0)
      (fun i hi => by simp [hi])
    simp only [ite_true] at hs
    rw [hs] at hadd
    exact hadd

/-- Exact Wiener index of `L_{n-3, 3}`: `2 * W(L_{n-3, 3}) = 2 * (C(n+1, 3) - (n - 2))`. -/
theorem lollipop_wiener {n : Nat} (hn : 4 ≤ n) :
    sumN n (fun u => sumN n (fun v => lollipopDist n u v)) + 2 * (n - 2) = 2 * choose3 (n + 1) := by
  have hb := broom_wiener hn
  have hrel : sumN n (fun u => sumN n (fun v => lollipopDist n u v)) + 2 =
      sumN n (fun u => sumN n (fun v => broomDist n u v)) := by
    have hadd : sumN n (fun u => sumN n (fun v => lollipopDist n u v) +
        (if u = ⟨n - 2, by omega⟩ then 1 else 0) +
        (if u = ⟨n - 1, by omega⟩ then 1 else 0)) =
        sumN n (fun u => sumN n (fun v => broomDist n u v)) := by
      apply sumN_congr; intro u
      by_cases hu1 : u = ⟨n - 2, by omega⟩
      · subst hu1
        have hne : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp only [ite_true, hne, ite_false, Nat.add_zero]
        exact (lollipop_trans_rel hn ⟨n - 2, by omega⟩).2.1 rfl
      · by_cases hu2 : u = ⟨n - 1, by omega⟩
        · subst hu2
          simp only [hu1, ite_false, ite_true, Nat.add_zero]
          exact (lollipop_trans_rel hn ⟨n - 1, by omega⟩).2.2 rfl
        · simp only [hu1, hu2, ite_false, Nat.add_zero]
          have hlt : u.val < n - 2 := by
            have h1 : u.val ≠ n - 2 := fun h => hu1 (Fin.ext h)
            have h2 : u.val ≠ n - 1 := fun h => hu2 (Fin.ext h)
            omega
          exact (lollipop_trans_rel hn u).1 hlt
    rw [sumN_add, sumN_add] at hadd
    have hs1 : sumN n (fun u => if u = ⟨n - 2, by omega⟩ then 1 else 0) = 1 := by
      have := sumN_single ⟨n - 2, by omega⟩ (fun u : Fin n => if u = ⟨n - 2, by omega⟩ then 1 else 0)
        (fun i hi => by simp [hi])
      simpa using this
    have hs2 : sumN n (fun u => if u = ⟨n - 1, by omega⟩ then 1 else 0) = 1 := by
      have := sumN_single ⟨n - 1, by omega⟩ (fun u : Fin n => if u = ⟨n - 1, by omega⟩ then 1 else 0)
        (fun i hi => by simp [hi])
      simpa using this
    rw [hs1, hs2] at hadd
    omega
  omega

/-- Key binomial identity: `choose3 (n + 1) = choose3 n + n * (n - 1) / 2`, in doubled form. -/
theorem choose3_succ_gap {n : Nat} (hn : 2 ≤ n) :
    2 * choose3 (n + 1) = 2 * choose3 n + n * (n - 1) := by
  have h1 := six_mul_choose3 (n + 1)
  have h2 := six_mul_choose3 n
  have hs1 : n + 1 - 1 = n := by omega
  have hs2 : n + 1 - 2 = n - 1 := by omega
  rw [hs1, hs2] at h1
  -- (n+1)*n*(n-1) = n*(n-1)*(n-2) + 3*n*(n-1)
  have hdiff : (n + 1) * n * (n - 1) = n * (n - 1) * (n - 2) + 3 * (n * (n - 1)) := by
    have hsplit : n + 1 = (n - 2) + 3 := by omega
    calc (n + 1) * n * (n - 1)
        = (n + 1) * (n * (n - 1)) := by rw [Nat.mul_assoc]
      _ = ((n - 2) + 3) * (n * (n - 1)) := by rw [hsplit]
      _ = (n - 2) * (n * (n - 1)) + 3 * (n * (n - 1)) := by rw [Nat.add_mul]
      _ = n * (n - 1) * (n - 2) + 3 * (n * (n - 1)) := by rw [Nat.mul_comm (n - 2)]
  omega

/-! ## Section 6: Theorem A — Rayleigh Disproof of the `D^L` Conjecture for ALL `n ≥ 4` (`P_n`) and ALL `n ≥ 5` (`B_{n-2,2}`, `L_{n-3,3}`) -/

section TheoremA

variable {K : Type} [R : OrdCommRing K]

/-- Middle-edge transmission sum on `P_n`: for `a = n/2 - 1, b = n/2`,
`Tr_P(a) + Tr_P(b) + 2` satisfies the exact quadratic gap below `n(n-1)`. -/
theorem path_middle_edge_bound {n : Nat} (hn : 4 ≤ n) :
    let a : Fin n := ⟨n / 2 - 1, by omega⟩
    let b : Fin n := ⟨n / 2, by omega⟩
    (sumN n (fun k => pathDist n a k) + sumN n (fun k => pathDist n b k) + 2) +
    (if n % 2 = 0 then 2 * (n / 2) * (n / 2) - 2 * (n / 2) - 2
     else 2 * (n / 2) * (n / 2) - 3) = n * (n - 1) ∧
    (2 * (n / 2) * (n / 2) ≥ 2 * (n / 2) + 4 ∨ n % 2 = 1) := by
  intro a b
  have hTa := path_trans_doubled a
  have hTb := path_trans_doubled b
  dsimp [a, b] at hTa hTb
  let k := n / 2
  have hk : 2 ≤ k := by dsimp [k]; omega
  by_cases heven : n % 2 = 0
  · have hn_eq : n = 2 * k := by dsimp [k]; omega
    simp only [heven, ite_true]
    have ha1 : (k - 1) * (k - 1 + 1) + (n - 1 - (k - 1)) * (n - (k - 1)) = 2 * (k * k) := by
      have h1 : k - 1 + 1 = k := by omega
      have h2 : n - 1 - (k - 1) = k := by omega
      have h3 : n - (k - 1) = k + 1 := by omega
      rw [h1, h2, h3]
      cases hm : k with
      | zero => omega
      | succ m =>
        have : m + 1 - 1 = m := by omega
        rw [this]
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
    have hb1 : k * (k + 1) + (n - 1 - k) * (n - k) = 2 * (k * k) := by
      have h2 : n - 1 - k = k - 1 := by omega
      have h3 : n - k = k := by omega
      rw [h2, h3]
      cases hm : k with
      | zero => omega
      | succ m =>
        have : m + 1 - 1 = m := by omega
        rw [this]
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
    change 2 * sumN n (fun v => pathDist n a v) = (k - 1) * (k - 1 + 1) + (n - 1 - (k - 1)) * (n - (k - 1)) at hTa
    change 2 * sumN n (fun v => pathDist n b v) = k * (k + 1) + (n - 1 - k) * (n - k) at hTb
    rw [ha1] at hTa
    rw [hb1] at hTb
    have hnn : n * (n - 1) = 4 * (k * k) - 2 * k := by
      rw [hn_eq]
      have hsub : 2 * k * (2 * k - 1) + 2 * k = 4 * (k * k) := by
        have h1 : 2 * k - 1 + 1 = 2 * k := by omega
        calc 2 * k * (2 * k - 1) + 2 * k
            = 2 * k * ((2 * k - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = (2 * k) * (2 * k) := by rw [h1]
          _ = 4 * (k * k) := by
              calc (2 * k) * (2 * k)
                  = 2 * (k * (2 * k)) := Nat.mul_assoc 2 k (2 * k)
                _ = 2 * (2 * (k * k)) := by rw [← Nat.mul_assoc k 2 k, Nat.mul_comm k 2, Nat.mul_assoc]
                _ = 4 * (k * k) := (Nat.mul_assoc 2 2 (k * k)).symm
      omega
    have hk2 : 2 * k * k = 2 * (k * k) := by rw [Nat.mul_assoc]
    have hge : 2 * k + 4 ≤ 2 * (k * k) := by
      cases hm : k with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ m =>
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
    refine ⟨?_, Or.inl ?_⟩
    · change (sumN n (fun t => pathDist n a t) + sumN n (fun t => pathDist n b t) + 2) +
          (2 * k * k - 2 * k - 2) = n * (n - 1)
      omega
    · change 2 * k * k ≥ 2 * k + 4
      omega
  · have hodd : n % 2 = 1 := by omega
    have hn_eq : n = 2 * k + 1 := by dsimp [k]; omega
    simp only [heven, ite_false]
    have ha1 : (k - 1) * (k - 1 + 1) + (n - 1 - (k - 1)) * (n - (k - 1)) =
        2 * (k * k + k + 1) := by
      have h1 : k - 1 + 1 = k := by omega
      have h2 : n - 1 - (k - 1) = k + 1 := by omega
      have h3 : n - (k - 1) = k + 2 := by omega
      rw [h1, h2, h3]
      cases hm : k with
      | zero => omega
      | succ m =>
        have : m + 1 - 1 = m := by omega
        rw [this]
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
    have hb1 : k * (k + 1) + (n - 1 - k) * (n - k) = 2 * (k * k + k) := by
      have h2 : n - 1 - k = k := by omega
      have h3 : n - k = k + 1 := by omega
      rw [h2, h3]
      simp only [Nat.mul_add, Nat.mul_one]
      omega
    change 2 * sumN n (fun v => pathDist n a v) = (k - 1) * (k - 1 + 1) + (n - 1 - (k - 1)) * (n - (k - 1)) at hTa
    change 2 * sumN n (fun v => pathDist n b v) = k * (k + 1) + (n - 1 - k) * (n - k) at hTb
    rw [ha1] at hTa
    rw [hb1] at hTb
    have hnn : n * (n - 1) = 4 * (k * k) + 2 * k := by
      rw [hn_eq]
      have hs : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hs, Nat.add_mul, Nat.one_mul]
      calc (2 * k) * (2 * k) + 2 * k
          = 2 * (k * (2 * k)) + 2 * k := by rw [Nat.mul_assoc 2 k (2 * k)]
        _ = 2 * (2 * (k * k)) + 2 * k := by rw [← Nat.mul_assoc k 2 k, Nat.mul_comm k 2, Nat.mul_assoc]
        _ = 4 * (k * k) + 2 * k := by rw [← Nat.mul_assoc 2 2 (k * k)]
    have hk2 : 2 * k * k = 2 * (k * k) := by rw [Nat.mul_assoc]
    have hge : 5 ≤ 2 * (k * k) - 3 := by
      cases hm : k with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ m =>
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
    change (sumN n (fun t => pathDist n a t) + sumN n (fun t => pathDist n b t) + 2) +
        (2 * k * k - 3) = n * (n - 1) ∧ (2 * k * k ≥ 2 * k + 4 ∨ n % 2 = 1)
    exact ⟨by omega, Or.inr hodd⟩

/-- **Theorem A1 (`P_n`, all `n ≥ 4`):**
Every path graph `P_n` (`n ≥ 4`, diameter `n - 1 ≥ 3`) violates the Distance Laplacian
Brouwer Conjecture at `r = n - 2`:
`W(P_n) + C(n, 3) < ∑_{j < n-2} ∂^L_j(P_n)`. -/
theorem path_dl_brouwer_disproof {n : Nat} (hn : 4 ≤ n)
    {V : Fin n → Fin n → K} {lam : Fin n → K}
    (E : EigenDecomp K n (distLaplacian K (pathDist n)) V lam) :
    ofNatK K (choose3 (n + 1) + choose3 n) < topEigSum K lam (n - 2) (by omega) := by
  let a : Fin n := ⟨n / 2 - 1, by omega⟩
  let b : Fin n := ⟨n / 2, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hdab : pathDist n a b = 1 := by unfold pathDist natDist; dsimp [a, b]; omega
  have hmid := path_middle_edge_bound hn
  have hgap_c := choose3_succ_gap (by omega : 2 ≤ n)
  have hstrict : sumN n (fun k => pathDist n a k) + sumN n (fun k => pathDist n b k) + 2 * pathDist n a b <
      n * (n - 1) := by
    rw [hdab]
    have h1 := hmid.1
    dsimp [a, b]
    by_cases heven : n % 2 = 0
    · simp only [heven, ite_true] at h1
      have hge : 2 * (n / 2) * (n / 2) ≥ 2 * (n / 2) + 4 := by
        rcases hmid.2 with h | h <;> omega
      omega
    · simp only [heven, ite_false] at h1
      let k := n / 2
      have hk2 : 4 ≤ k * k := by
        have hk : 2 ≤ k := by dsimp [k]; omega
        cases hm : k with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ m =>
            simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            omega
      have hk_assoc : 2 * k * k = 2 * (k * k) := by rw [Nat.mul_assoc]
      change sumN n (fun t => pathDist n a t) + sumN n (fun t => pathDist n b t) + 2 * 1 < n * (n - 1)
      change (sumN n (fun t => pathDist n a t) + sumN n (fun t => pathDist n b t) + 2) + (2 * k * k - 3) = n * (n - 1) at h1
      omega
  exact dl_disproof_from_edge_rayleigh (by omega) (pathDist n)
    (pathDist_symm n) (pathDist_self n) (pathDist_pos n) E
    (choose3 (n + 1)) (choose3 n) (path_wiener n) a b hab (by omega)

/-- **Theorem A2 (Non-Path Broom Tree `B_{n-2, 2}`, all `n ≥ 5`):**
Every non-path broom tree `B_{n-2, 2}` (`n ≥ 5`) violates the Distance Laplacian
Brouwer Conjecture at `r = n - 2`. -/
theorem broom_dl_brouwer_disproof {n : Nat} (hn : 5 ≤ n)
    {V : Fin n → Fin n → K} {lam : Fin n → K}
    (E : EigenDecomp K n (distLaplacian K (broomDist n)) V lam) :
    ofNatK K ((choose3 (n + 1) - (n - 3)) + choose3 n) <
    topEigSum K lam (n - 2) (by omega) := by
  let a : Fin n := ⟨n / 2 - 1, by omega⟩
  let b : Fin n := ⟨n / 2, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hdab : broomDist n a b = 1 := by
    have hc : a.val < n - 1 ∧ b.val < n - 1 := ⟨by dsimp [a]; omega, by dsimp [b]; omega⟩
    unfold broomDist
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    unfold natDist; dsimp [a, b]; omega
  have hTa := (broom_trans_rel (by omega) a).1 (by dsimp [a]; omega)
  have hTb := (broom_trans_rel (by omega) b).1 (by dsimp [b]; omega)
  have hW_rel := broom_wiener (by omega : 4 ≤ n)
  have hgap_c := choose3_succ_gap (by omega : 2 ≤ n)
  have hmid := path_middle_edge_bound (by omega : 4 ≤ n)
  have hW_ge : n - 3 ≤ choose3 (n + 1) := by
    have hc := six_mul_choose3 (n + 1)
    have h1 : n + 1 - 1 = n := by omega
    have h2 : n + 1 - 2 = n - 1 := by omega
    rw [h1, h2] at hc
    have hprod : 6 * (n - 3) ≤ (n + 1) * n * (n - 1) := by
      have h6 : 6 ≤ n + 1 := by omega
      calc 6 * (n - 3) ≤ 6 * n := Nat.mul_le_mul_left 6 (by omega)
        _ ≤ (n + 1) * n := Nat.mul_le_mul_right n h6
        _ ≤ (n + 1) * n * (n - 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hW_eq : sumN n (fun u => sumN n (fun v => broomDist n u v)) =
      2 * (choose3 (n + 1) - (n - 3)) := by omega
  have hstrict : 2 * choose3 n +
      (sumN n (fun k => broomDist n a k) + sumN n (fun k => broomDist n b k) + 2 * broomDist n a b) <
      2 * (choose3 (n + 1) - (n - 3)) := by
    rw [hdab]
    have h1 := hmid.1
    let k := n / 2
    have hk_assoc : 2 * k * k = 2 * (k * k) := by rw [Nat.mul_assoc]
    by_cases heven : n % 2 = 0
    · simp only [heven, ite_true] at h1
      have hk3 : 3 ≤ k := by dsimp [k]; omega
      have hpoly : 6 * k - 6 < 2 * (k * k) := by
        cases hm : k with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ m =>
            cases m with
            | zero => omega
            | succ m =>
              simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
              omega
      have hn2k : n = 2 * k := by dsimp [k]; omega
      change (sumN n (fun t => pathDist n a t) + sumN n (fun t => pathDist n b t) + 2) + (2 * k * k - 2 * k - 2) = n * (n - 1) at h1
      omega
    · simp only [heven, ite_false] at h1
      have hk2 : 2 ≤ k := by dsimp [k]; omega
      have hpoly : 4 * k - 3 < 2 * (k * k) := by
        cases hm : k with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ m =>
            simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            omega
      have hn2k : n = 2 * k + 1 := by dsimp [k]; omega
      change (sumN n (fun t => pathDist n a t) + sumN n (fun t => pathDist n b t) + 2) + (2 * k * k - 3) = n * (n - 1) at h1
      omega
  exact dl_disproof_from_edge_rayleigh (by omega) (broomDist n)
    broomDist_symm broomDist_self (broomDist_pos (by omega)) E
    (choose3 (n + 1) - (n - 3)) (choose3 n) hW_eq a b hab hstrict

/-- **Theorem A3 (Non-Tree Unicyclic Lollipop `L_{n-3, 3}`, all `n ≥ 5`):**
Every non-tree unicyclic lollipop `L_{n-3, 3}` (`n ≥ 5`) violates the Distance Laplacian
Brouwer Conjecture at `r = n - 2`. -/
theorem lollipop_dl_brouwer_disproof {n : Nat} (hn : 5 ≤ n)
    {V : Fin n → Fin n → K} {lam : Fin n → K}
    (E : EigenDecomp K n (distLaplacian K (lollipopDist n)) V lam) :
    ofNatK K ((choose3 (n + 1) - (n - 2)) + choose3 n) <
    topEigSum K lam (n - 2) (by omega) := by
  let a : Fin n := ⟨n / 2 - 1, by omega⟩
  let b : Fin n := ⟨n / 2, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hdab : lollipopDist n a b = 1 := by
    have h1 : ¬ ((a.val = n - 2 ∧ b.val = n - 1) ∨ (a.val = n - 1 ∧ b.val = n - 2)) := by dsimp [a, b]; omega
    have h2 : a.val < n - 1 ∧ b.val < n - 1 := ⟨by dsimp [a]; omega, by dsimp [b]; omega⟩
    unfold lollipopDist broomDist
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
    unfold natDist; dsimp [a, b]; omega
  have hTa_l := (lollipop_trans_rel (by omega) a).1 (by dsimp [a]; omega)
  have hTb_l := (lollipop_trans_rel (by omega) b).1 (by dsimp [b]; omega)
  have hTa := (broom_trans_rel (by omega) a).1 (by dsimp [a]; omega)
  have hTb := (broom_trans_rel (by omega) b).1 (by dsimp [b]; omega)
  have hW_rel := lollipop_wiener (by omega : 4 ≤ n)
  have hgap_c := choose3_succ_gap (by omega : 2 ≤ n)
  have hmid := path_middle_edge_bound (by omega : 4 ≤ n)
  have hW_ge : n - 2 ≤ choose3 (n + 1) := by
    have hc := six_mul_choose3 (n + 1)
    have h1 : n + 1 - 1 = n := by omega
    have h2 : n + 1 - 2 = n - 1 := by omega
    rw [h1, h2] at hc
    have hprod : 6 * (n - 2) ≤ (n + 1) * n * (n - 1) := by
      have h6 : 6 ≤ n + 1 := by omega
      calc 6 * (n - 2) ≤ 6 * n := Nat.mul_le_mul_left 6 (by omega)
        _ ≤ (n + 1) * n := Nat.mul_le_mul_right n h6
        _ ≤ (n + 1) * n * (n - 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hW_eq : sumN n (fun u => sumN n (fun v => lollipopDist n u v)) =
      2 * (choose3 (n + 1) - (n - 2)) := by omega
  have hstrict : 2 * choose3 n +
      (sumN n (fun k => lollipopDist n a k) + sumN n (fun k => lollipopDist n b k) + 2 * lollipopDist n a b) <
      2 * (choose3 (n + 1) - (n - 2)) := by
    rw [hdab, hTa_l, hTb_l]
    have h1 := hmid.1
    let k := n / 2
    have hk_assoc : 2 * k * k = 2 * (k * k) := by rw [Nat.mul_assoc]
    by_cases heven : n % 2 = 0
    · simp only [heven, ite_true] at h1
      have hk3 : 3 ≤ k := by dsimp [k]; omega
      have hpoly : 6 * k - 4 < 2 * (k * k) := by
        cases hm : k with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ m =>
            cases m with
            | zero => omega
            | succ m =>
              simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
              omega
      have hn2k : n = 2 * k := by dsimp [k]; omega
      change (sumN n (fun t => pathDist n a t) + sumN n (fun t => pathDist n b t) + 2) + (2 * k * k - 2 * k - 2) = n * (n - 1) at h1
      omega
    · simp only [heven, ite_false] at h1
      have hk2 : 2 ≤ k := by dsimp [k]; omega
      have hpoly : 4 * k - 1 < 2 * (k * k) := by
        cases hm : k with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ m =>
            simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            omega
      have hn2k : n = 2 * k + 1 := by dsimp [k]; omega
      change (sumN n (fun t => pathDist n a t) + sumN n (fun t => pathDist n b t) + 2) + (2 * k * k - 3) = n * (n - 1) at h1
      omega
  exact dl_disproof_from_edge_rayleigh (by omega) (lollipopDist n)
    lollipopDist_symm (lollipopDist_self (by omega)) (lollipopDist_pos (by omega)) E
    (choose3 (n + 1) - (n - 2)) (choose3 n) hW_eq a b hab hstrict

end TheoremA

/-! ## Section 7: Theorem B — Simultaneous `Ω(n^3)` Schur-Horn Disproof of BOTH `D^L` and `D^Q` -/

/-- Indicator of the `2m` extreme vertices `{0, …, m-1} ∪ {2m, …, 3m-1}` in `Fin (3m)`. -/
def extremeSet (m : Nat) (i : Fin (3 * m)) : Bool :=
  decide (i.val < m ∨ 2 * m ≤ i.val)

theorem extremeSet_card (m : Nat) :
    sumN (3 * m) (fun i => if extremeSet m i then 1 else 0) = 2 * m := by
  rw [sumN_split_lt m (by omega)]
  have hfirst : sumN m (fun i => if extremeSet m ⟨i.val, by omega⟩ then 1 else 0) = m := by
    rw [sumN_congr (g := fun _ => 1)]
    · rw [sumN_const, Nat.mul_one]
    · intro i; unfold extremeSet; simp [i.isLt]
  rw [hfirst]
  rw [sumN_split_lt (2 * m) (by omega)]
  have hmid : sumN (2 * m) (fun i => if i.val < m then 0 else if extremeSet m ⟨i.val, by omega⟩ then 1 else 0) = 0 := by
    rw [sumN_congr (g := fun _ => 0)]
    · exact sumN_const _ 0
    · intro i
      by_cases hi : i.val < m
      · simp [hi]
      · unfold extremeSet
        have hnot : ¬ (i.val < m ∨ 2 * m ≤ i.val) := by omega
        simp [hi]
  have hlast : sumN (3 * m) (fun i => if i.val < 2 * m then 0 else if i.val < m then 0 else if extremeSet m i then 1 else 0) = m := by
    have h1 : sumN (3 * m) (fun i => if i.val < 2 * m then 0 else 1) = m := by
      have hs := sumN_split_lt (2 * m) (by omega) (fun _ : Fin (3 * m) => 1)
      rw [sumN_const, sumN_const] at hs
      omega
    have h2 : sumN (3 * m) (fun i => if i.val < 2 * m then 0 else if i.val < m then 0 else if extremeSet m i then 1 else 0) =
        sumN (3 * m) (fun i => if i.val < 2 * m then 0 else 1) := by
      apply sumN_congr; intro i
      by_cases hi : i.val < 2 * m
      · simp [hi]
      · unfold extremeSet
        have h1' : ¬ (i.val < m) := by omega
        have h2' : i.val < m ∨ 2 * m ≤ i.val := Or.inr (by omega)
        simp [hi, h1']
    rw [h2, h1]
  rw [hmid, hlast]; omega

theorem poly_linear_quad (a b c d k : Nat) :
    (a * k + b) * (c * k + d) = (a * c) * (k * k) + (a * d + b * c) * k + b * d := by
  have h1 : (a * k) * (c * k) = (a * c) * (k * k) := by
    calc (a * k) * (c * k) = a * (k * (c * k)) := Nat.mul_assoc _ _ _
      _ = a * (c * (k * k)) := by rw [← Nat.mul_assoc k c k, Nat.mul_comm k c, Nat.mul_assoc]
      _ = (a * c) * (k * k) := (Nat.mul_assoc _ _ _).symm
  have h2 : (a * k) * d = (a * d) * k := by rw [Nat.mul_assoc, Nat.mul_comm k d, ← Nat.mul_assoc]
  have h3 : b * (c * k) = (b * c) * k := (Nat.mul_assoc _ _ _).symm
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, h1, h2, h3, Nat.add_mul]
  omega

theorem poly_linear_cubic (a b c d e f k : Nat) :
    (a * k + b) * (c * k + d) * (e * k + f) =
    (a * c * e) * (k * (k * k)) +
    (a * c * f + a * d * e + b * c * e) * (k * k) +
    (a * d * f + b * c * f + b * d * e) * k +
    b * d * f := by
  rw [poly_linear_quad]
  have h1 : ∀ p q : Nat, (p * (k * k)) * (q * k) = (p * q) * (k * (k * k)) := fun p q => by
    calc (p * (k * k)) * (q * k) = p * ((k * k) * (q * k)) := Nat.mul_assoc _ _ _
      _ = p * (q * (k * (k * k))) := by
          rw [← Nat.mul_assoc (k * k) q k, Nat.mul_comm (k * k) q, Nat.mul_assoc, Nat.mul_assoc]
      _ = (p * q) * (k * (k * k)) := (Nat.mul_assoc _ _ _).symm
  have h2 : ∀ p q : Nat, (p * (k * k)) * q = (p * q) * (k * k) := fun p q => by
    rw [Nat.mul_assoc, Nat.mul_comm (k * k) q, ← Nat.mul_assoc]
  have h3 : ∀ p q : Nat, (p * k) * (q * k) = (p * q) * (k * k) := fun p q => by
    calc (p * k) * (q * k) = p * (k * (q * k)) := Nat.mul_assoc _ _ _
      _ = p * (q * (k * k)) := by rw [← Nat.mul_assoc k q k, Nat.mul_comm k q, Nat.mul_assoc]
      _ = (p * q) * (k * k) := (Nat.mul_assoc _ _ _).symm
  have h4 : ∀ p q : Nat, (p * k) * q = (p * q) * k := fun p q => by
    rw [Nat.mul_assoc, Nat.mul_comm k q, ← Nat.mul_assoc]
  have h5 : ∀ p q : Nat, p * (q * k) = (p * q) * k := fun p q => (Nat.mul_assoc _ _ _).symm
  simp only [Nat.add_mul, Nat.mul_add, h4, h5]
  omega

/-- Exact closed form for the sum of the `2m` largest transmissions of `P_{3m}`:
`3 * ∑_{i ∈ extremeSet m} Tr_{P_{3m}}(i) = 20 m^3 - 2 m`. -/
theorem path_extreme_trans_sum (m : Nat) :
    3 * sumN (3 * m) (fun i => if extremeSet m i then sumN (3 * m) (fun j => pathDist (3 * m) i j) else 0) =
    20 * m * m * m - 2 * m := by
  -- By reversal symmetry, the top m vertices {2m..3m-1} have the exact same transmission sum as {0..m-1}.
  have hsym_tr : ∀ u : Fin (3 * m),
      sumN (3 * m) (fun j => pathDist (3 * m) ⟨3 * m - 1 - u.val, by omega⟩ j) =
      sumN (3 * m) (fun j => pathDist (3 * m) u j) := by
    intro u
    have h1 := path_trans_doubled (⟨3 * m - 1 - u.val, by omega⟩ : Fin (3 * m))
    have h2 := path_trans_doubled u
    dsimp at h1
    have hs1 : 3 * m - 1 - (3 * m - 1 - u.val) = u.val := by omega
    have hs2 : 3 * m - (3 * m - 1 - u.val) = u.val + 1 := by omega
    have hs3 : 3 * m - 1 - u.val + 1 = 3 * m - u.val := by omega
    rw [hs1, hs2, hs3] at h1
    omega
  -- Split extremeSet into {0..m-1} and {2m..3m-1}
  have hsplit : sumN (3 * m) (fun i => if extremeSet m i then sumN (3 * m) (fun j => pathDist (3 * m) i j) else 0) =
      2 * sumN m (fun i => sumN (3 * m) (fun j => pathDist (3 * m) ⟨i.val, by omega⟩ j)) := by
    rw [sumN_split_lt m (by omega)]
    have hfirst : sumN m (fun i => if extremeSet m ⟨i.val, by omega⟩ then
        sumN (3 * m) (fun j => pathDist (3 * m) ⟨i.val, by omega⟩ j) else 0) =
        sumN m (fun i => sumN (3 * m) (fun j => pathDist (3 * m) ⟨i.val, by omega⟩ j)) := by
      apply sumN_congr; intro i
      unfold extremeSet; simp [i.isLt]
    rw [hfirst]
    rw [sumN_split_lt (2 * m) (by omega) (fun i => if i.val < m then 0 else if extremeSet m i then sumN (3 * m) (fun j => pathDist (3 * m) i j) else 0)]
    have hmid : sumN (2 * m) (fun i => if i.val < m then 0 else
        if extremeSet m ⟨i.val, by omega⟩ then sumN (3 * m) (fun j => pathDist (3 * m) ⟨i.val, by omega⟩ j) else 0) = 0 := by
      rw [sumN_congr (g := fun _ => 0)]
      · exact sumN_const _ 0
      · intro i
        by_cases hi : i.val < m
        · simp [hi]
        · have hnot : ¬ (i.val < m ∨ 2 * m ≤ i.val) := by omega
          have hS : extremeSet m ⟨i.val, by omega⟩ = false := by
            unfold extremeSet; dsimp; exact decide_eq_false hnot
          simp [hi, hS]
    rw [hmid, Nat.zero_add]
    have htail : sumN (3 * m) (fun i => if i.val < 2 * m then 0 else if i.val < m then 0 else
        if extremeSet m i then sumN (3 * m) (fun j => pathDist (3 * m) i j) else 0) =
        sumN m (fun i => sumN (3 * m) (fun j => pathDist (3 * m) ⟨i.val, by omega⟩ j)) := by
      -- Map {2m..3m-1} via reversal to {0..m-1}
      have hrev_full := sumN_rev (3 * m) (fun t =>
        if ht : t < m then sumN (3 * m) (fun j => pathDist (3 * m) ⟨t, by omega⟩ j) else 0)
      have hlhs : sumN (3 * m) (fun i => if i.val < 2 * m then 0 else if i.val < m then 0 else
          if extremeSet m i then sumN (3 * m) (fun j => pathDist (3 * m) i j) else 0) =
          sumN (3 * m) (fun i => if ht : 3 * m - 1 - i.val < m then
            sumN (3 * m) (fun j => pathDist (3 * m) ⟨3 * m - 1 - i.val, by omega⟩ j) else 0) := by
        apply sumN_congr; intro i
        by_cases hi : i.val < 2 * m
        · have hnot : ¬ (3 * m - 1 - i.val < m) := by omega
          simp [hi, hnot]
        · have h1 : ¬ (i.val < m) := by omega
          have h2 : extremeSet m i = true := by unfold extremeSet; simp [Or.inr (show 2 * m ≤ i.val by omega)]
          have h3 : 3 * m - 1 - i.val < m := by omega
          simp only [hi, h1, h2, h3, ite_false, ite_true, dite_true]
          exact (hsym_tr i).symm
      rw [hlhs, hrev_full, sumN_split_lt m (by omega)]
      have htail0 : sumN (3 * m) (fun i => if i.val < m then 0 else
          if ht : i.val < m then sumN (3 * m) (fun j => pathDist (3 * m) ⟨i.val, by omega⟩ j) else 0) = 0 := by
        rw [sumN_congr (g := fun _ => 0)]
        · exact sumN_const _ 0
        · intro i; by_cases hi : i.val < m <;> simp [hi]
      rw [htail0, Nat.add_zero]
      apply sumN_congr; intro i; simp [i.isLt]
    rw [htail]; omega
  rw [hsplit]
  have hmul : 3 * (2 * sumN m (fun i => sumN (3 * m) (fun j => pathDist (3 * m) ⟨i.val, by omega⟩ j))) =
      3 * sumN m (fun i => 2 * sumN (3 * m) (fun j => pathDist (3 * m) ⟨i.val, by omega⟩ j)) := by
    rw [sumN_mul_left]
  rw [hmul]
  rw [sumN_congr (fun i => path_trans_doubled (⟨i.val, by omega⟩ : Fin (3 * m)))]
  dsimp only
  cases m with
  | zero => rfl
  | succ k =>
    let m := k + 1
    have hpt : ∀ i : Fin m,
        i.val * (i.val + 1) + (3 * m - 1 - i.val) * (3 * m - i.val) + 2 * (3 * m - 1) * i.val =
        2 * (i.val * i.val) + 3 * m * (3 * m - 1) := by
      intro i
      have hi : i.val < m := i.isLt
      let A := 3 * m - 1
      let B := 3 * m
      have hAB : B = A + 1 := by dsimp [A, B, m]; omega
      have hmul_id : (A - i.val) * (B - i.val) + (A + B) * i.val = A * B + i.val * i.val := by
        have hAi : A = (A - i.val) + i.val := by dsimp [A, m]; omega
        have hBi : B = (B - i.val) + i.val := by dsimp [B, m]; omega
        have hcomm : (A - i.val) * i.val = i.val * (A - i.val) := Nat.mul_comm _ _
        have hcomm2 : (B - i.val) * i.val = i.val * (B - i.val) := Nat.mul_comm _ _
        calc (A - i.val) * (B - i.val) + (A + B) * i.val
            = (A - i.val) * (B - i.val) + ((A - i.val) + i.val + ((B - i.val) + i.val)) * i.val := by
                rw [← hAi, ← hBi]
          _ = ((A - i.val) + i.val) * ((B - i.val) + i.val) + i.val * i.val := by
                simp only [Nat.add_mul, Nat.mul_add]
                omega
          _ = A * B + i.val * i.val := by rw [← hAi, ← hBi]
      have h2A : 2 * A * i.val + i.val = (A + B) * i.val := by
        rw [hAB]; simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
      have hii : i.val * (i.val + 1) = i.val * i.val + i.val := by
        rw [Nat.mul_add, Nat.mul_one]
      have hBA : B * A = A * B := Nat.mul_comm B A
      dsimp [A, B] at hmul_id h2A hBA
      omega
    have hsum_eq := sumN_congr hpt
    rw [sumN_add, sumN_add, sumN_add, sumN_const] at hsum_eq
    have hmul3 :
        (3 * sumN m (fun i => i.val * (i.val + 1)) +
         3 * sumN m (fun i => (3 * m - 1 - i.val) * (3 * m - i.val))) +
        3 * sumN m (fun i => 2 * (3 * m - 1) * i.val) =
        3 * sumN m (fun i => 2 * (i.val * i.val)) +
        3 * (m * (3 * m * (3 * m - 1))) := by
      have h3 := congrArg (fun t => 3 * t) hsum_eq
      calc (3 * sumN m (fun i => i.val * (i.val + 1)) +
            3 * sumN m (fun i => (3 * m - 1 - i.val) * (3 * m - i.val))) +
           3 * sumN m (fun i => 2 * (3 * m - 1) * i.val)
          = 3 * ((sumN m (fun i => i.val * (i.val + 1)) +
                  sumN m (fun i => (3 * m - 1 - i.val) * (3 * m - i.val))) +
                 sumN m (fun i => 2 * (3 * m - 1) * i.val)) := by
              rw [← Nat.mul_add, ← Nat.mul_add]
        _ = 3 * (sumN m (fun i => 2 * (i.val * i.val)) +
                 m * (3 * m * (3 * m - 1))) := h3
        _ = 3 * sumN m (fun i => 2 * (i.val * i.val)) +
            3 * (m * (3 * m * (3 * m - 1))) := Nat.mul_add _ _ _
    have hsq := sumN_sq_six m
    have hid := sumN_id_doubled m
    have hs1 : 3 * sumN m (fun i => 2 * (i.val * i.val)) = m * (m - 1) * (2 * m - 1) := by
      rw [sumN_mul_left, ← Nat.mul_assoc]; exact hsq
    have hs2 : 3 * sumN m (fun i => 2 * (3 * m - 1) * i.val) =
        3 * (3 * m - 1) * (m * (m - 1)) := by
      have hfac : sumN m (fun i => 2 * (3 * m - 1) * i.val) =
          (3 * m - 1) * (2 * sumN m (fun i => i.val)) := by
        rw [← sumN_mul_left, ← sumN_mul_left]
        apply sumN_congr; intro i
        rw [← Nat.mul_assoc, Nat.mul_comm 2 (3 * m - 1), Nat.mul_assoc]
      rw [hfac, hid, Nat.mul_assoc]
    rw [hs1, hs2] at hmul3
    have hm_sub : m - 1 = k := rfl
    have h2m_sub : 2 * m - 1 = 2 * k + 1 := by dsimp [m]; omega
    have h3m_sub : 3 * m - 1 = 3 * k + 2 := by dsimp [m]; omega
    have hsplit_lhs : 3 * sumN m (fun i => i.val * (i.val + 1) + (3 * m - 1 - i.val) * (3 * m - i.val)) =
        3 * sumN m (fun i => i.val * (i.val + 1)) +
        3 * sumN m (fun i => (3 * m - 1 - i.val) * (3 * m - i.val)) := by
      rw [sumN_add, Nat.mul_add]
    rw [hm_sub, h2m_sub, h3m_sub] at hmul3
    rw [h3m_sub] at hsplit_lhs
    have hpoly :
        (k + 1) * k * (2 * k + 1) + 3 * ((k + 1) * (3 * (k + 1) * (3 * k + 2))) =
        (20 * (k + 1) * (k + 1) * (k + 1) - 2 * (k + 1)) +
        3 * (3 * k + 2) * ((k + 1) * k) := by
      have h1 : (k + 1) * k * (2 * k + 1) = (1 * k + 1) * (1 * k + 0) * (2 * k + 1) := by
        simp only [Nat.one_mul, Nat.add_zero]
      have h2 : 3 * ((k + 1) * (3 * (k + 1) * (3 * k + 2))) =
          (3 * k + 3) * (3 * k + 3) * (3 * k + 2) := by
        have h3a : 3 * (k + 1) = 3 * k + 3 := by omega
        calc 3 * ((k + 1) * (3 * (k + 1) * (3 * k + 2)))
            = (3 * (k + 1)) * (3 * (k + 1) * (3 * k + 2)) := (Nat.mul_assoc _ _ _).symm
          _ = (3 * (k + 1)) * (3 * (k + 1)) * (3 * k + 2) := (Nat.mul_assoc _ _ _).symm
          _ = (3 * k + 3) * (3 * k + 3) * (3 * k + 2) := by rw [h3a]
      have h3 : 20 * (k + 1) * (k + 1) * (k + 1) = (20 * k + 20) * (1 * k + 1) * (1 * k + 1) := by
        have h20 : 20 * (k + 1) = 20 * k + 20 := by omega
        rw [h20]; simp only [Nat.one_mul]
      have h4 : 3 * (3 * k + 2) * ((k + 1) * k) = (9 * k + 6) * (1 * k + 1) * (1 * k + 0) := by
        have h9 : 3 * (3 * k + 2) = 9 * k + 6 := by omega
        rw [h9, ← Nat.mul_assoc]; simp only [Nat.one_mul, Nat.add_zero]
      rw [h1, h2, h3, h4, poly_linear_cubic, poly_linear_cubic, poly_linear_cubic, poly_linear_cubic]
      omega
    dsimp [m] at hmul3 hsplit_lhs
    rw [h3m_sub]
    omega

/-- Exact closed form for `6 * (W(P_{3m}) + C(2m+2, 3)) = 35 m^3 + 12 m^2 + m`. -/
theorem path_rhs_six (m : Nat) :
    6 * (choose3 (3 * m + 1) + choose3 (2 * m + 2)) =
    35 * (m * (m * m)) + 12 * (m * m) + m := by
  rw [Nat.mul_add, six_mul_choose3, six_mul_choose3]
  cases m with
  | zero => rfl
  | succ k =>
    have h1 : 3 * (k + 1) + 1 - 1 = 3 * k + 3 := by omega
    have h2 : 3 * (k + 1) + 1 - 2 = 3 * k + 2 := by omega
    have h3 : 2 * (k + 1) + 2 - 1 = 2 * k + 3 := by omega
    have h4 : 2 * (k + 1) + 2 - 2 = 2 * k + 2 := by omega
    have h5 : 3 * (k + 1) + 1 = 3 * k + 4 := by omega
    have h6 : 2 * (k + 1) + 2 = 2 * k + 4 := by omega
    have hrhs1 : (k + 1) * ((k + 1) * (k + 1)) = (1 * k + 1) * (1 * k + 1) * (1 * k + 1) := by
      rw [← Nat.mul_assoc]; simp only [Nat.one_mul]
    have hrhs2 : (k + 1) * (k + 1) = (1 * k + 1) * (1 * k + 1) := by simp only [Nat.one_mul]
    rw [h1, h2, h3, h4, h5, h6, hrhs1, hrhs2, poly_linear_cubic, poly_linear_cubic, poly_linear_cubic, poly_linear_quad]
    omega

/-- Exact comparison of extreme-set transmission sum between `B_{3m-2,2}` and `P_{3m}`. -/
theorem broom_extreme_trans_rel {m : Nat} (hm : 3 ≤ m) :
    sumN (3 * m) (fun i => if extremeSet m i then sumN (3 * m) (fun j => broomDist (3 * m) i j) else 0) +
    (5 * m - 6) =
    sumN (3 * m) (fun i => if extremeSet m i then sumN (3 * m) (fun j => pathDist (3 * m) i j) else 0) := by
  -- For i ∈ extremeSet:
  --   i < 3m - 2 (there are 2m - 2 such vertices): Tr_B + 1 = Tr_P
  --   i = 3m - 2 (in extremeSet): Tr_B = Tr_P + 1
  --   i = 3m - 1 (in extremeSet): Tr_B + (3m - 3) = Tr_P
  -- Total: ∑_{S} Tr_B + (2m - 2) + (3m - 3) = ∑_{S} Tr_P + 1, i.e. ∑_S Tr_B + (5m - 6) = ∑_S Tr_P!
  let n := 3 * m
  have hn : 4 ≤ n := by omega
  have hcard := extremeSet_card m
  have h1 : sumN n (fun i => if extremeSet m i then
      sumN n (fun j => broomDist n i j) +
      (if i.val < n - 2 then 1 else 0) +
      (if i.val = n - 1 then n - 3 else 0)
      else 0) =
      sumN n (fun i => if extremeSet m i then
      sumN n (fun j => pathDist n i j) + (if i.val = n - 2 then 1 else 0)
      else 0) := by
    apply sumN_congr; intro i
    cases hS : extremeSet m i
    · rfl
    · simp only [ite_true]
      have hrel := broom_trans_rel hn i
      by_cases hi1 : i.val < n - 2
      · have hne1 : i.val ≠ n - 1 := by omega
        have hne2 : i.val ≠ n - 2 := by omega
        have hstep := hrel.1 hi1
        simp only [hi1, hne1, hne2, ite_true, ite_false, Nat.add_zero]
        exact hstep
      · by_cases hi2 : i.val = n - 2
        · have hne1 : i.val ≠ n - 1 := by omega
          have hstep := hrel.2.1 hi2
          rw [ite_eq_right_of_eq_false _ _ (eq_false hi1),
              ite_eq_right_of_eq_false _ _ (eq_false hne1),
              ite_eq_left_of_eq_true _ _ (eq_true hi2)]
          omega
        · have hi3 : i.val = n - 1 := by omega
          have hstep := hrel.2.2 hi3
          rw [ite_eq_right_of_eq_false _ _ (eq_false hi1),
              ite_eq_left_of_eq_true _ _ (eq_true hi3),
              ite_eq_right_of_eq_false _ _ (eq_false hi2)]
          omega
  -- Expand both sides of h1
  have hlhs_split : sumN n (fun i => if extremeSet m i then
      sumN n (fun j => broomDist n i j) +
      (if i.val < n - 2 then 1 else 0) +
      (if i.val = n - 1 then n - 3 else 0) else 0) =
      sumN n (fun i => if extremeSet m i then sumN n (fun j => broomDist n i j) else 0) +
      sumN n (fun i => if extremeSet m i then (if i.val < n - 2 then 1 else 0) else 0) +
      sumN n (fun i => if extremeSet m i then (if i.val = n - 1 then n - 3 else 0) else 0) := by
    rw [← sumN_add, ← sumN_add]
    apply sumN_congr; intro i
    cases extremeSet m i <;> simp
  have hrhs_split : sumN n (fun i => if extremeSet m i then
      sumN n (fun j => pathDist n i j) + (if i.val = n - 2 then 1 else 0) else 0) =
      sumN n (fun i => if extremeSet m i then sumN n (fun j => pathDist n i j) else 0) +
      sumN n (fun i => if extremeSet m i then (if i.val = n - 2 then 1 else 0) else 0) := by
    rw [← sumN_add]
    apply sumN_congr; intro i
    cases extremeSet m i <;> simp
  rw [hlhs_split, hrhs_split] at h1
  have hS_nm1 : extremeSet m ⟨n - 1, by omega⟩ = true := by
    unfold extremeSet; simp [Or.inr (show 2 * m ≤ n - 1 by omega)]
  have hS_nm2 : extremeSet m ⟨n - 2, by omega⟩ = true := by
    unfold extremeSet; simp [Or.inr (show 2 * m ≤ n - 2 by omega)]
  have hcnt_nm1 : sumN n (fun i => if extremeSet m i then (if i.val = n - 1 then n - 3 else 0) else 0) =
      n - 3 := by
    have hs := sumN_single ⟨n - 1, by omega⟩
      (fun i : Fin n => if extremeSet m i then (if i.val = n - 1 then n - 3 else 0) else 0) (by
        intro i hi
        have hne : i.val ≠ n - 1 := fun h => hi (Fin.ext h)
        cases extremeSet m i <;> simp [hne])
    simpa [hS_nm1] using hs
  have hcnt_nm2 : sumN n (fun i => if extremeSet m i then (if i.val = n - 2 then 1 else 0) else 0) = 1 := by
    have hs := sumN_single ⟨n - 2, by omega⟩
      (fun i : Fin n => if extremeSet m i then (if i.val = n - 2 then 1 else 0) else 0) (by
        intro i hi
        have hne : i.val ≠ n - 2 := fun h => hi (Fin.ext h)
        cases extremeSet m i <;> simp [hne])
    simpa [hS_nm2] using hs
  have hcnt_lt : sumN n (fun i => if extremeSet m i then (if i.val < n - 2 then 1 else 0) else 0) + 2 =
      2 * m := by
    have hsum : sumN n (fun i => if extremeSet m i then
        (if i.val < n - 2 then 1 else 0) + (if i.val = n - 2 then 1 else 0) + (if i.val = n - 1 then 1 else 0)
        else 0) = 2 * m := by
      rw [← hcard]
      apply sumN_congr; intro i
      cases extremeSet m i
      · rfl
      · by_cases hi1 : i.val < n - 2
        · have h2 : i.val ≠ n - 2 := by omega
          have h3 : i.val ≠ n - 1 := by omega
          simp [hi1, h2, h3]
        · by_cases hi2 : i.val = n - 2
          · have h3 : i.val ≠ n - 1 := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hi1),
                ite_eq_left_of_eq_true _ _ (eq_true hi2),
                ite_eq_right_of_eq_false _ _ (eq_false h3)]
          · have hi3 : i.val = n - 1 := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hi1),
                ite_eq_right_of_eq_false _ _ (eq_false hi2),
                ite_eq_left_of_eq_true _ _ (eq_true hi3)]
    have hsp : sumN n (fun i => if extremeSet m i then
        (if i.val < n - 2 then 1 else 0) + (if i.val = n - 2 then 1 else 0) + (if i.val = n - 1 then 1 else 0)
        else 0) =
        sumN n (fun i => if extremeSet m i then (if i.val < n - 2 then 1 else 0) else 0) +
        sumN n (fun i => if extremeSet m i then (if i.val = n - 2 then 1 else 0) else 0) +
        sumN n (fun i => if extremeSet m i then (if i.val = n - 1 then 1 else 0) else 0) := by
      rw [← sumN_add, ← sumN_add]
      apply sumN_congr; intro i; cases extremeSet m i <;> simp
    have hcnt_nm1_1 : sumN n (fun i => if extremeSet m i then (if i.val = n - 1 then 1 else 0) else 0) = 1 := by
      have hs := sumN_single ⟨n - 1, by omega⟩
        (fun i : Fin n => if extremeSet m i then (if i.val = n - 1 then 1 else 0) else 0) (by
          intro i hi
          have hne : i.val ≠ n - 1 := fun h => hi (Fin.ext h)
          cases extremeSet m i <;> simp [hne])
      simpa [hS_nm1] using hs
    rw [hsp, hcnt_nm2, hcnt_nm1_1] at hsum
    exact hsum
  rw [hcnt_nm1, hcnt_nm2] at h1
  dsimp [n] at h1 hcnt_lt
  omega

/-- Exact comparison of extreme-set transmission sum between `L_{3m-3,3}` and `B_{3m-2,2}`. -/
theorem lollipop_extreme_trans_rel {m : Nat} (hm : 3 ≤ m) :
    sumN (3 * m) (fun i => if extremeSet m i then sumN (3 * m) (fun j => lollipopDist (3 * m) i j) else 0) + 2 =
    sumN (3 * m) (fun i => if extremeSet m i then sumN (3 * m) (fun j => broomDist (3 * m) i j) else 0) := by
  let n := 3 * m
  have hn : 4 ≤ n := by omega
  have hS_nm1 : extremeSet m ⟨n - 1, by omega⟩ = true := by
    unfold extremeSet; simp [Or.inr (show 2 * m ≤ n - 1 by omega)]
  have hS_nm2 : extremeSet m ⟨n - 2, by omega⟩ = true := by
    unfold extremeSet; simp [Or.inr (show 2 * m ≤ n - 2 by omega)]
  have h1 : sumN n (fun i => if extremeSet m i then
      sumN n (fun j => lollipopDist n i j) +
      (if i.val = n - 2 then 1 else 0) + (if i.val = n - 1 then 1 else 0)
      else 0) =
      sumN n (fun i => if extremeSet m i then sumN n (fun j => broomDist n i j) else 0) := by
    apply sumN_congr; intro i
    cases extremeSet m i
    · rfl
    · simp only [ite_true]
      have hrel := lollipop_trans_rel hn i
      by_cases hi1 : i.val < n - 2
      · have h2 : i.val ≠ n - 2 := by omega
        have h3 : i.val ≠ n - 1 := by omega
        simp only [h2, h3, ite_false, Nat.add_zero]
        exact hrel.1 hi1
      · by_cases hi2 : i.val = n - 2
        · have h3 : i.val ≠ n - 1 := by omega
          have hstep := hrel.2.1 hi2
          rw [ite_eq_left_of_eq_true _ _ (eq_true hi2),
              ite_eq_right_of_eq_false _ _ (eq_false h3)]
          omega
        · have hi3 : i.val = n - 1 := by omega
          have hstep := hrel.2.2 hi3
          rw [ite_eq_right_of_eq_false _ _ (eq_false hi2),
              ite_eq_left_of_eq_true _ _ (eq_true hi3)]
          omega
  have hsp : sumN n (fun i => if extremeSet m i then
      sumN n (fun j => lollipopDist n i j) +
      (if i.val = n - 2 then 1 else 0) + (if i.val = n - 1 then 1 else 0) else 0) =
      sumN n (fun i => if extremeSet m i then sumN n (fun j => lollipopDist n i j) else 0) +
      sumN n (fun i => if extremeSet m i then (if i.val = n - 2 then 1 else 0) else 0) +
      sumN n (fun i => if extremeSet m i then (if i.val = n - 1 then 1 else 0) else 0) := by
    rw [← sumN_add, ← sumN_add]
    apply sumN_congr; intro i; cases extremeSet m i <;> simp
  have hcnt2 : sumN n (fun i => if extremeSet m i then (if i.val = n - 2 then 1 else 0) else 0) = 1 := by
    have hs := sumN_single ⟨n - 2, by omega⟩
      (fun i : Fin n => if extremeSet m i then (if i.val = n - 2 then 1 else 0) else 0) (by
        intro i hi; have hne : i.val ≠ n - 2 := fun h => hi (Fin.ext h)
        cases extremeSet m i <;> simp [hne])
    simpa [hS_nm2] using hs
  have hcnt1 : sumN n (fun i => if extremeSet m i then (if i.val = n - 1 then 1 else 0) else 0) = 1 := by
    have hs := sumN_single ⟨n - 1, by omega⟩
      (fun i : Fin n => if extremeSet m i then (if i.val = n - 1 then 1 else 0) else 0) (by
        intro i hi; have hne : i.val ≠ n - 1 := fun h => hi (Fin.ext h)
        cases extremeSet m i <;> simp [hne])
    simpa [hS_nm1] using hs
  rw [hsp, hcnt2, hcnt1] at h1
  omega

section TheoremB

variable {K : Type} [R : OrdCommRing K]

/-- Generic cubic Schur-Horn disproof lifting a diagonal excess bound to ANY symmetric matrix `M`
whose diagonal equals the transmission vector `Tr(i) = ∑_j d(i, j)` (applies identically to
BOTH `D^L(G)` and `D^Q(G)`!). -/
theorem schur_disproof_from_diag_excess {n r : Nat} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (d : Fin n → Fin n → Nat)
    {M V : Fin n → Fin n → K} {lam : Fin n → K}
    (E : EigenDecomp K n M V lam)
    (hMdiag : ∀ i, M i i = ofNatK K (sumN n (fun j => d i j)))
    (S : Fin n → Bool)
    (hcard : sumN n (fun i => if S i then 1 else 0) = r)
    (RHS : Nat)
    (hexcess : RHS < sumN n (fun i => if S i then sumN n (fun j => d i j) else 0)) :
    ofNatK K RHS < topEigSum K lam r hrn := by
  have hschur := schur_majorization hr1 hrn E S hcard
  have hdiag_eq : sumK n (fun i => if S i then M i i else 0) =
      ofNatK K (sumN n (fun i => if S i then sumN n (fun j => d i j) else 0)) := by
    rw [ofNatK_sumN]
    apply sumK_congr; intro i
    cases S i
    · rfl
    · simp only [ite_true]; exact hMdiag i
  rw [hdiag_eq] at hschur
  exact lt_of_lt_of_leK (ofNatK_lt_ofNatK hexcess) hschur

/-- **Theorem B1 (`P_{3m}`, all `m ≥ 3`, `r = 2m`, `Ω(n^3)` excess):**
Simultaneous cubic disproof for BOTH `D^L(P_{3m})` AND `D^Q(P_{3m})`:
`W(P_{3m}) + C(2m + 2, 3) + (5m^3 - 12m^2 - 5m)/6 ≤ U_{2m}(P_{3m})`. -/
theorem path_cubic_excess {m : Nat} (hm : 3 ≤ m) :
    choose3 (3 * m + 1) + choose3 (2 * m + 2) <
    sumN (3 * m) (fun i => if extremeSet m i then sumN (3 * m) (fun j => pathDist (3 * m) i j) else 0) := by
  have htop := path_extreme_trans_sum m
  have htop_assoc : 20 * m * m * m = 20 * (m * (m * m)) := by simp only [Nat.mul_assoc]
  rw [htop_assoc] at htop
  have hrhs := path_rhs_six m
  have hcube : 35 * (m * (m * m)) + 12 * (m * m) + m < 2 * (20 * (m * (m * m)) - 2 * m) := by
    cases h : m with
    | zero => omega
    | succ a =>
      cases a with
      | zero => omega
      | succ b =>
        cases b with
        | zero => omega
        | succ c =>
          have hge : 2 * (c + 3) ≤ 20 * ((c + 3) * ((c + 3) * (c + 3))) := by
            simp only [Nat.add_mul, Nat.mul_add]
            omega
          have hmain : 35 * ((c + 3) * ((c + 3) * (c + 3))) + 12 * ((c + 3) * (c + 3)) + (c + 3) + 4 * (c + 3) <
              2 * (20 * ((c + 3) * ((c + 3) * (c + 3)))) := by
            simp only [Nat.add_mul, Nat.mul_add]
            omega
          have heq : c + 1 + 1 + 1 = c + 3 := by omega
          rw [heq]
          omega
  omega

theorem path_dl_cubic_disproof {m : Nat} (hm : 3 ≤ m)
    {V : Fin (3 * m) → Fin (3 * m) → K} {lam : Fin (3 * m) → K}
    (E : EigenDecomp K (3 * m) (distLaplacian K (pathDist (3 * m))) V lam) :
    ofNatK K (choose3 (3 * m + 1) + choose3 (2 * m + 2)) <
    topEigSum K lam (2 * m) (by omega) :=
  schur_disproof_from_diag_excess (by omega) (by omega) (pathDist (3 * m)) E
    (distLaplacian_diag _ (pathDist_self _)) (extremeSet m) (extremeSet_card m)
    _ (path_cubic_excess hm)

theorem path_dq_cubic_disproof {m : Nat} (hm : 3 ≤ m)
    {V : Fin (3 * m) → Fin (3 * m) → K} {lam : Fin (3 * m) → K}
    (E : EigenDecomp K (3 * m) (distSignlessLaplacian K (pathDist (3 * m))) V lam) :
    ofNatK K (choose3 (3 * m + 1) + choose3 (2 * m + 2)) <
    topEigSum K lam (2 * m) (by omega) :=
  schur_disproof_from_diag_excess (by omega) (by omega) (pathDist (3 * m)) E
    (distSignlessLaplacian_diag _ (pathDist_self _)) (extremeSet m) (extremeSet_card m)
    _ (path_cubic_excess hm)

/-- **Theorem B2 (Non-Path Broom Tree `B_{3m-2, 2}`, all `m ≥ 4`, `r = 2m`, `Ω(n^3)` excess):**
Simultaneously disproves BOTH Zhou–Wang–Chai (2025) / Huang (2026)'s `D^L` conjecture
AND Alhevaz–Baghipur–Ganie–Pirzada (2021)'s non-path `D^Q` conjecture! -/
theorem broom_cubic_excess {m : Nat} (hm : 4 ≤ m) :
    (choose3 (3 * m + 1) - (3 * m - 3)) + choose3 (2 * m + 2) <
    sumN (3 * m) (fun i => if extremeSet m i then sumN (3 * m) (fun j => broomDist (3 * m) i j) else 0) := by
  have htop := path_extreme_trans_sum m
  have htop_assoc : 20 * m * m * m = 20 * (m * (m * m)) := by simp only [Nat.mul_assoc]
  rw [htop_assoc] at htop
  have hrel := broom_extreme_trans_rel (by omega : 3 ≤ m)
  have hrhs := path_rhs_six m
  have hW_ge : 3 * m - 3 ≤ choose3 (3 * m + 1) := by
    have hc := six_mul_choose3 (3 * m + 1)
    have h1 : 3 * m + 1 - 1 = 3 * m := by omega
    have h2 : 3 * m + 1 - 2 = 3 * m - 1 := by omega
    rw [h1, h2] at hc
    have hprod : 6 * (3 * m - 3) ≤ (3 * m + 1) * (3 * m) * (3 * m - 1) := by
      have h6 : 6 ≤ 3 * m + 1 := by omega
      calc 6 * (3 * m - 3) ≤ 6 * (3 * m) := Nat.mul_le_mul_left 6 (by omega)
        _ ≤ (3 * m + 1) * (3 * m) := Nat.mul_le_mul_right (3 * m) h6
        _ ≤ (3 * m + 1) * (3 * m) * (3 * m - 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hcube : 35 * (m * (m * m)) + 12 * (m * m) + 13 * m < 2 * (20 * (m * (m * m)) - 2 * m) + 18 := by
    cases h : m with
    | zero => omega
    | succ a =>
      cases a with
      | zero => omega
      | succ b =>
        cases b with
        | zero => omega
        | succ c =>
          cases c with
          | zero => omega
          | succ d =>
            have hge : 2 * (d + 4) ≤ 20 * ((d + 4) * ((d + 4) * (d + 4))) := by
              simp only [Nat.add_mul, Nat.mul_add]
              omega
            have hmain : 35 * ((d + 4) * ((d + 4) * (d + 4))) + 12 * ((d + 4) * (d + 4)) + 13 * (d + 4) + 4 * (d + 4) <
                2 * (20 * ((d + 4) * ((d + 4) * (d + 4)))) + 18 := by
              simp only [Nat.add_mul, Nat.mul_add]
              omega
            have heq : d + 1 + 1 + 1 + 1 = d + 4 := by omega
            rw [heq]
            omega
  omega

theorem broom_dl_cubic_disproof {m : Nat} (hm : 4 ≤ m)
    {V : Fin (3 * m) → Fin (3 * m) → K} {lam : Fin (3 * m) → K}
    (E : EigenDecomp K (3 * m) (distLaplacian K (broomDist (3 * m))) V lam) :
    ofNatK K ((choose3 (3 * m + 1) - (3 * m - 3)) + choose3 (2 * m + 2)) <
    topEigSum K lam (2 * m) (by omega) :=
  schur_disproof_from_diag_excess (by omega) (by omega) (broomDist (3 * m)) E
    (distLaplacian_diag _ broomDist_self) (extremeSet m) (extremeSet_card m)
    _ (broom_cubic_excess hm)

theorem broom_dq_cubic_disproof {m : Nat} (hm : 4 ≤ m)
    {V : Fin (3 * m) → Fin (3 * m) → K} {lam : Fin (3 * m) → K}
    (E : EigenDecomp K (3 * m) (distSignlessLaplacian K (broomDist (3 * m))) V lam) :
    ofNatK K ((choose3 (3 * m + 1) - (3 * m - 3)) + choose3 (2 * m + 2)) <
    topEigSum K lam (2 * m) (by omega) :=
  schur_disproof_from_diag_excess (by omega) (by omega) (broomDist (3 * m)) E
    (distSignlessLaplacian_diag _ broomDist_self) (extremeSet m) (extremeSet_card m)
    _ (broom_cubic_excess hm)

/-- **Theorem B3 (Non-Tree Unicyclic Lollipop `L_{3m-3, 3}`, all `m ≥ 4`, `r = 2m`, `Ω(n^3)` excess):**
Simultaneously disproves BOTH the `D^L` and `D^Q` conjectures for non-tree unicyclic graphs! -/
theorem lollipop_cubic_excess {m : Nat} (hm : 4 ≤ m) :
    (choose3 (3 * m + 1) - (3 * m - 2)) + choose3 (2 * m + 2) <
    sumN (3 * m) (fun i => if extremeSet m i then sumN (3 * m) (fun j => lollipopDist (3 * m) i j) else 0) := by
  have htop := path_extreme_trans_sum m
  have htop_assoc : 20 * m * m * m = 20 * (m * (m * m)) := by simp only [Nat.mul_assoc]
  rw [htop_assoc] at htop
  have hrel1 := broom_extreme_trans_rel (by omega : 3 ≤ m)
  have hrel2 := lollipop_extreme_trans_rel (by omega : 3 ≤ m)
  have hrhs := path_rhs_six m
  have hW_ge : 3 * m - 2 ≤ choose3 (3 * m + 1) := by
    have hc := six_mul_choose3 (3 * m + 1)
    have h1 : 3 * m + 1 - 1 = 3 * m := by omega
    have h2 : 3 * m + 1 - 2 = 3 * m - 1 := by omega
    rw [h1, h2] at hc
    have hprod : 6 * (3 * m - 2) ≤ (3 * m + 1) * (3 * m) * (3 * m - 1) := by
      have h6 : 6 ≤ 3 * m + 1 := by omega
      calc 6 * (3 * m - 2) ≤ 6 * (3 * m) := Nat.mul_le_mul_left 6 (by omega)
        _ ≤ (3 * m + 1) * (3 * m) := Nat.mul_le_mul_right (3 * m) h6
        _ ≤ (3 * m + 1) * (3 * m) * (3 * m - 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hcube : 35 * (m * (m * m)) + 12 * (m * m) + 13 * m < 2 * (20 * (m * (m * m)) - 2 * m) + 12 := by
    cases h : m with
    | zero => omega
    | succ a =>
      cases a with
      | zero => omega
      | succ b =>
        cases b with
        | zero => omega
        | succ c =>
          cases c with
          | zero => omega
          | succ d =>
            have hge : 2 * (d + 4) ≤ 20 * ((d + 4) * ((d + 4) * (d + 4))) := by
              simp only [Nat.add_mul, Nat.mul_add]
              omega
            have hmain : 35 * ((d + 4) * ((d + 4) * (d + 4))) + 12 * ((d + 4) * (d + 4)) + 13 * (d + 4) + 4 * (d + 4) <
                2 * (20 * ((d + 4) * ((d + 4) * (d + 4)))) + 12 := by
              simp only [Nat.add_mul, Nat.mul_add]
              omega
            have heq : d + 1 + 1 + 1 + 1 = d + 4 := by omega
            rw [heq]
            omega
  omega

theorem lollipop_dl_cubic_disproof {m : Nat} (hm : 4 ≤ m)
    {V : Fin (3 * m) → Fin (3 * m) → K} {lam : Fin (3 * m) → K}
    (E : EigenDecomp K (3 * m) (distLaplacian K (lollipopDist (3 * m))) V lam) :
    ofNatK K ((choose3 (3 * m + 1) - (3 * m - 2)) + choose3 (2 * m + 2)) <
    topEigSum K lam (2 * m) (by omega) :=
  schur_disproof_from_diag_excess (by omega) (by omega) (lollipopDist (3 * m)) E
    (distLaplacian_diag _ (lollipopDist_self (by omega))) (extremeSet m) (extremeSet_card m)
    _ (lollipop_cubic_excess hm)

theorem lollipop_dq_cubic_disproof {m : Nat} (hm : 4 ≤ m)
    {V : Fin (3 * m) → Fin (3 * m) → K} {lam : Fin (3 * m) → K}
    (E : EigenDecomp K (3 * m) (distSignlessLaplacian K (lollipopDist (3 * m))) V lam) :
    ofNatK K ((choose3 (3 * m + 1) - (3 * m - 2)) + choose3 (2 * m + 2)) <
    topEigSum K lam (2 * m) (by omega) :=
  schur_disproof_from_diag_excess (by omega) (by omega) (lollipopDist (3 * m)) E
    (distSignlessLaplacian_diag _ (lollipopDist_self (by omega))) (extremeSet m) (extremeSet_card m)
    _ (lollipop_cubic_excess hm)

end TheoremB

end DLBrouwerDisproof

/-! ## Axiom Audit -/
#print axioms DLBrouwerDisproof.pathDist_isDist
#print axioms DLBrouwerDisproof.broomDist_isDist
#print axioms DLBrouwerDisproof.broom_has_deg3
#print axioms DLBrouwerDisproof.lollipopDist_isDist
#print axioms DLBrouwerDisproof.lollipop_has_triangle
#print axioms DLBrouwerDisproof.schur_majorization
#print axioms DLBrouwerDisproof.rayleigh_second_smallest
#print axioms DLBrouwerDisproof.path_dl_brouwer_disproof
#print axioms DLBrouwerDisproof.broom_dl_brouwer_disproof
#print axioms DLBrouwerDisproof.lollipop_dl_brouwer_disproof
#print axioms DLBrouwerDisproof.path_dl_cubic_disproof
#print axioms DLBrouwerDisproof.path_dq_cubic_disproof
#print axioms DLBrouwerDisproof.broom_dl_cubic_disproof
#print axioms DLBrouwerDisproof.broom_dq_cubic_disproof
#print axioms DLBrouwerDisproof.lollipop_dl_cubic_disproof
#print axioms DLBrouwerDisproof.lollipop_dq_cubic_disproof
