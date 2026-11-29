/-!
# Formal Disproof of Conjecture 28 (Period-8 Global Optimality on Signed Circulants $C_{8m}(1,2)$)

Standalone pure Lean 4 formalization (zero Mathlib, zero external imports, zero `sorry`,
zero `native_decide`, standard axioms only).

Refutes **Conjecture 28** of Vaibhav Suvagiya, *"Parity families and signed spectra:
kernel averaging, near-Ramanujan bounds, and exact circulant models"* (`arXiv:2607.17343v2`,
September 2026), at **every single integer $m \ge 4$** (in fact every $m \ge 1$).
-/

namespace SignedCirculantDisproof

/-! ## Section 1: Minimal Linearly Ordered Commutative Ring -/

class OrdCommRing (K : Type u) extends Zero K, One K, Add K, Neg K, Mul K, LE K, LT K where
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  zero_add : ∀ a : K, 0 + a = a
  neg_add_cancel : ∀ a : K, (-a) + a = 0
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  one_mul : ∀ a : K, 1 * a = a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  le_refl : ∀ a : K, a ≤ a
  le_trans : ∀ {a b c : K}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : K}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : K, a < b ↔ (a ≤ b ∧ ¬ b ≤ a)
  add_le_add_left : ∀ {a b : K}, a ≤ b → ∀ c : K, c + a ≤ c + b
  mul_pos : ∀ {a b : K}, (0 : K) < a → (0 : K) < b → (0 : K) < a * b
  zero_lt_one : (0 : K) < (1 : K)

section OrdCommRingLemmas

variable {K : Type u} [OrdCommRing K]

instance : Sub K := ⟨fun a b => a + (-b)⟩

theorem sub_eq_add_neg (a b : K) : a - b = a + (-b) := rfl

theorem add_zero (a : K) : a + 0 = a := by
  rw [OrdCommRing.add_comm, OrdCommRing.zero_add]

theorem add_neg_cancel (a : K) : a + (-a) = 0 := by
  rw [OrdCommRing.add_comm, OrdCommRing.neg_add_cancel]

theorem sub_self (a : K) : a - a = 0 := add_neg_cancel a

theorem mul_one (a : K) : a * 1 = a := by
  rw [OrdCommRing.mul_comm, OrdCommRing.one_mul]

theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [OrdCommRing.mul_comm, OrdCommRing.left_distrib,
      OrdCommRing.mul_comm c a, OrdCommRing.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg (fun x => (-a) + x) h
  rw [← OrdCommRing.add_assoc, ← OrdCommRing.add_assoc, OrdCommRing.neg_add_cancel,
      OrdCommRing.zero_add, OrdCommRing.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  rw [OrdCommRing.add_comm a c, OrdCommRing.add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  have h1 : a + (-a) = a + b := by rw [add_neg_cancel, h]
  exact add_left_cancel h1

theorem neg_zero : -(0 : K) = 0 :=
  neg_eq_of_add_eq_zero (OrdCommRing.zero_add 0)

theorem neg_neg (a : K) : -(-a) = a :=
  neg_eq_of_add_eq_zero (OrdCommRing.neg_add_cancel a)

theorem neg_add (a b : K) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + (-a + -b)
      = a + (b + (-a + -b)) := OrdCommRing.add_assoc _ _ _
    _ = a + (b + (-b + -a)) := by rw [OrdCommRing.add_comm (-a) (-b)]
    _ = a + ((b + -b) + -a) := by rw [← OrdCommRing.add_assoc b (-b) (-a)]
    _ = a + (0 + -a) := by rw [add_neg_cancel]
    _ = a + -a := by rw [OrdCommRing.zero_add]
    _ = 0 := add_neg_cancel a

theorem neg_sub (a b : K) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, OrdCommRing.add_comm, ← sub_eq_add_neg]

theorem mul_zero (a : K) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← OrdCommRing.left_distrib, OrdCommRing.zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : 0 * a = 0 := by
  rw [OrdCommRing.mul_comm, mul_zero]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← OrdCommRing.left_distrib, add_neg_cancel, mul_zero]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [OrdCommRing.mul_comm, mul_neg, OrdCommRing.mul_comm]

theorem neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, OrdCommRing.left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem eq_of_sub_eq_zero {a b : K} (h : a - b = 0) : a = b := by
  have h1 : a - b + b = 0 + b := congrArg (fun x => x + b) h
  rw [sub_eq_add_neg, OrdCommRing.add_assoc, OrdCommRing.neg_add_cancel, add_zero,
      OrdCommRing.zero_add] at h1
  exact h1

theorem sub_eq_zero_of_eq {a b : K} (h : a = b) : a - b = 0 := by
  rw [h, sub_self]

theorem le_of_lt {a b : K} (h : a < b) : a ≤ b :=
  ((OrdCommRing.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : K} (h : a < b) : ¬ (b ≤ a) :=
  ((OrdCommRing.lt_iff_le_not_le a b).mp h).2

theorem lt_irrefl (a : K) : ¬ (a < a) :=
  fun h => not_le_of_lt h (OrdCommRing.le_refl a)

theorem ne_of_lt {a b : K} (h : a < b) : a ≠ b :=
  fun heq => lt_irrefl a (heq ▸ h)

theorem lt_of_le_of_lt {a b c : K} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [OrdCommRing.lt_iff_le_not_le]
  refine ⟨OrdCommRing.le_trans h1 (le_of_lt h2), ?_⟩
  intro hca
  exact not_le_of_lt h2 (OrdCommRing.le_trans hca h1)

theorem lt_of_lt_of_le {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [OrdCommRing.lt_iff_le_not_le]
  refine ⟨OrdCommRing.le_trans (le_of_lt h1) h2, ?_⟩
  intro hca
  exact not_le_of_lt h1 (OrdCommRing.le_trans h2 hca)

theorem lt_trans {a b c : K} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_le_of_lt (le_of_lt h1) h2

theorem lt_of_le_of_ne {a b : K} (h1 : a ≤ b) (h2 : a ≠ b) : a < b := by
  rw [OrdCommRing.lt_iff_le_not_le]
  exact ⟨h1, fun hba => h2 (OrdCommRing.le_antisymm h1 hba)⟩

theorem lt_or_ge (a b : K) : a < b ∨ b ≤ a := by
  cases OrdCommRing.le_total a b with
  | inl hab =>
    by_cases hba : b ≤ a
    · exact Or.inr hba
    · exact Or.inl ((OrdCommRing.lt_iff_le_not_le a b).mpr ⟨hab, hba⟩)
  | inr hba => exact Or.inr hba

theorem add_le_add_right {a b : K} (h : a ≤ b) (c : K) : a + c ≤ b + c := by
  rw [OrdCommRing.add_comm a c, OrdCommRing.add_comm b c]
  exact OrdCommRing.add_le_add_left h c

theorem add_le_add {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  OrdCommRing.le_trans (add_le_add_right h1 c) (OrdCommRing.add_le_add_left h2 b)

theorem add_lt_add_left {a b : K} (h : a < b) (c : K) : c + a < c + b := by
  rw [OrdCommRing.lt_iff_le_not_le]
  refine ⟨OrdCommRing.add_le_add_left (le_of_lt h) c, ?_⟩
  intro hle
  have h1 := OrdCommRing.add_le_add_left hle (-c)
  rw [← OrdCommRing.add_assoc, ← OrdCommRing.add_assoc, OrdCommRing.neg_add_cancel,
      OrdCommRing.zero_add, OrdCommRing.zero_add] at h1
  exact not_le_of_lt h h1

theorem add_lt_add_right {a b : K} (h : a < b) (c : K) : a + c < b + c := by
  rw [OrdCommRing.add_comm a c, OrdCommRing.add_comm b c]
  exact add_lt_add_left h c

theorem add_lt_add {a b c d : K} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem add_pos {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a + b := by
  have h := add_lt_add ha hb
  rw [add_zero] at h
  exact h

theorem add_pos_of_pos_of_nonneg {a b : K} (ha : (0 : K) < a) (hb : (0 : K) ≤ b) : (0 : K) < a + b := by
  have h := lt_of_lt_of_le (add_lt_add_right ha 0) (OrdCommRing.add_le_add_left hb a)
  rw [add_zero] at h
  exact h

theorem add_pos_of_nonneg_of_pos {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) < b) : (0 : K) < a + b := by
  rw [OrdCommRing.add_comm]
  exact add_pos_of_pos_of_nonneg hb ha

theorem add_nonneg {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) : (0 : K) ≤ a + b := by
  have h := add_le_add ha hb
  rw [add_zero] at h
  exact h

theorem sub_nonneg_of_le {a b : K} (h : b ≤ a) : (0 : K) ≤ a - b := by
  have h1 := add_le_add_right h (-b)
  rw [add_neg_cancel, ← sub_eq_add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : K} (h : (0 : K) ≤ a - b) : b ≤ a := by
  have h1 := add_le_add_right h b
  rw [OrdCommRing.zero_add, sub_eq_add_neg, OrdCommRing.add_assoc, OrdCommRing.neg_add_cancel, add_zero] at h1
  exact h1

theorem sub_pos_of_lt {a b : K} (h : b < a) : (0 : K) < a - b := by
  have h1 := add_lt_add_right h (-b)
  rw [add_neg_cancel, ← sub_eq_add_neg] at h1
  exact h1

theorem lt_of_sub_pos {a b : K} (h : (0 : K) < a - b) : b < a := by
  have h1 := add_lt_add_right h b
  rw [OrdCommRing.zero_add, sub_eq_add_neg, OrdCommRing.add_assoc, OrdCommRing.neg_add_cancel, add_zero] at h1
  exact h1

theorem neg_le_neg {a b : K} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right (OrdCommRing.add_le_add_left h (-a)) (-b)
  rw [OrdCommRing.neg_add_cancel, OrdCommRing.zero_add, OrdCommRing.add_assoc, add_neg_cancel, add_zero] at h1
  exact h1

theorem neg_lt_neg {a b : K} (h : a < b) : -b < -a := by
  have h1 := add_lt_add_right (add_lt_add_left h (-a)) (-b)
  rw [OrdCommRing.neg_add_cancel, OrdCommRing.zero_add, OrdCommRing.add_assoc, add_neg_cancel, add_zero] at h1
  exact h1

theorem neg_pos_of_neg {a : K} (h : a < 0) : (0 : K) < -a := by
  have h1 := neg_lt_neg h
  rw [neg_zero] at h1
  exact h1

theorem mul_nonneg {a b : K} (ha : (0 : K) ≤ a) (hb : (0 : K) ≤ b) : (0 : K) ≤ a * b := by
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul]; exact OrdCommRing.le_refl 0
  · by_cases hb0 : b = 0
    · rw [hb0, mul_zero]; exact OrdCommRing.le_refl 0
    · exact le_of_lt (OrdCommRing.mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) (lt_of_le_of_ne hb (Ne.symm hb0)))

theorem mul_le_mul_of_nonneg_left {a b c : K} (h : a ≤ b) (hc : (0 : K) ≤ c) : c * a ≤ c * b := by
  apply le_of_sub_nonneg
  rw [← mul_sub]
  exact mul_nonneg hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : K} (h : a ≤ b) (hc : (0 : K) ≤ c) : a * c ≤ b * c := by
  rw [OrdCommRing.mul_comm a c, OrdCommRing.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : K} (h : a < b) (hc : (0 : K) < c) : c * a < c * b := by
  apply lt_of_sub_pos
  rw [← mul_sub]
  exact OrdCommRing.mul_pos hc (sub_pos_of_lt h)

theorem mul_lt_mul_of_pos_right {a b c : K} (h : a < b) (hc : (0 : K) < c) : a * c < b * c := by
  rw [OrdCommRing.mul_comm a c, OrdCommRing.mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem lt_of_mul_lt_mul_left {a b c : K} (h : c * a < c * b) (hc : (0 : K) < c) : a < b := by
  cases lt_or_ge a b with
  | inl hab => exact hab
  | inr hba =>
    have h1 := mul_le_mul_of_nonneg_left hba (le_of_lt hc)
    exact False.elim (not_le_of_lt h h1)

theorem lt_of_mul_lt_mul_right {a b c : K} (h : a * c < b * c) (hc : (0 : K) < c) : a < b := by
  rw [OrdCommRing.mul_comm a c, OrdCommRing.mul_comm b c] at h
  exact lt_of_mul_lt_mul_left h hc

theorem mul_eq_zero_of_pos_left {a b : K} (ha : (0 : K) < a) (h : a * b = 0) : b = 0 := by
  cases lt_or_ge b 0 with
  | inl hb =>
    have hneg : (0 : K) < a * (-b) := OrdCommRing.mul_pos ha (neg_pos_of_neg hb)
    rw [mul_neg, h, neg_zero] at hneg
    exact False.elim (lt_irrefl 0 hneg)
  | inr hb =>
    by_cases hb0 : b = 0
    · exact hb0
    · have hpos : (0 : K) < a * b := OrdCommRing.mul_pos ha (lt_of_le_of_ne hb (Ne.symm hb0))
      rw [h] at hpos
      exact False.elim (lt_irrefl 0 hpos)

theorem sq_nonneg (a : K) : (0 : K) ≤ a * a := by
  cases lt_or_ge a 0 with
  | inl ha =>
    rw [← neg_mul_neg]
    exact le_of_lt (OrdCommRing.mul_pos (neg_pos_of_neg ha) (neg_pos_of_neg ha))
  | inr ha => exact mul_nonneg ha ha

theorem sq_pos_of_ne_zero {a : K} (ha : a ≠ 0) : (0 : K) < a * a := by
  cases lt_or_ge a 0 with
  | inl h =>
    rw [← neg_mul_neg]
    exact OrdCommRing.mul_pos (neg_pos_of_neg h) (neg_pos_of_neg h)
  | inr h =>
    exact OrdCommRing.mul_pos (lt_of_le_of_ne h (Ne.symm ha)) (lt_of_le_of_ne h (Ne.symm ha))

theorem eq_zero_of_sq_eq_zero {a : K} (h : a * a = 0) : a = 0 := by
  by_cases ha : a = 0
  · exact ha
  · have hp := sq_pos_of_ne_zero ha
    rw [h] at hp
    exact False.elim (lt_irrefl 0 hp)

theorem eq_zero_of_eq_neg {a : K} (h : a = -a) : a = 0 := by
  have h2 : ((1 : K) + 1) * a = 0 := by
    rw [right_distrib, OrdCommRing.one_mul]
    calc a + a = a + (-a) := by conv => lhs; rhs; rw [h]
      _ = 0 := add_neg_cancel a
  exact mul_eq_zero_of_pos_left (add_pos OrdCommRing.zero_lt_one OrdCommRing.zero_lt_one) h2

/-- Embedding `Nat → K`. -/
def ofNat (K : Type u) [OrdCommRing K] : Nat → K
  | 0 => 0
  | n + 1 => ofNat K n + 1

theorem ofNat_zero : ofNat K 0 = 0 := rfl
theorem ofNat_succ (n : Nat) : ofNat K (n + 1) = ofNat K n + 1 := rfl

theorem ofNat_add (a b : Nat) : ofNat K (a + b) = ofNat K a + ofNat K b := by
  induction b with
  | zero => simp [ofNat_zero, add_zero]
  | succ b ih =>
    rw [Nat.add_succ, ofNat_succ, ofNat_succ, ih, OrdCommRing.add_assoc]

theorem ofNat_mul (a b : Nat) : ofNat K (a * b) = ofNat K a * ofNat K b := by
  induction b with
  | zero => simp [ofNat_zero, mul_zero]
  | succ b ih =>
    rw [Nat.mul_succ, ofNat_add, ofNat_succ, ih, OrdCommRing.left_distrib, mul_one]

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : K) < ofNat K n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [ofNat_succ, ofNat_zero, OrdCommRing.zero_add]
      exact OrdCommRing.zero_lt_one
    | succ m =>
      rw [ofNat_succ]
      exact add_pos (ih (Nat.succ_pos m)) OrdCommRing.zero_lt_one

theorem ofNat_nonneg (n : Nat) : (0 : K) ≤ ofNat K n := by
  cases n with
  | zero => exact OrdCommRing.le_refl 0
  | succ m => exact le_of_lt (ofNat_pos (Nat.succ_pos m))

/-- Embedding `Int → K`. -/
def ofInt (K : Type u) [OrdCommRing K] : Int → K
  | Int.ofNat n => ofNat K n
  | Int.negSucc n => -(ofNat K (n + 1))

theorem ofInt_ofNat (n : Nat) : ofInt K (Int.ofNat n) = ofNat K n := rfl
theorem ofInt_zero : ofInt K 0 = 0 := rfl
theorem ofInt_one : ofInt K 1 = 1 := by
  change ofNat K 0 + 1 = 1
  rw [ofNat_zero, OrdCommRing.zero_add]
theorem ofInt_neg_one : ofInt K (-1) = -1 := by
  change -(ofNat K 0 + 1) = -1
  rw [ofNat_zero, OrdCommRing.zero_add]

theorem ofInt_neg (a : Int) : ofInt K (-a) = -(ofInt K a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => simp [ofInt_zero, neg_zero]
    | succ m => rfl
  | negSucc n =>
    change ofNat K (n + 1) = -(-(ofNat K (n + 1)))
    rw [neg_neg]

private theorem ofNat_sub_aux (a b : Nat) :
    ofInt K (Int.ofNat a - Int.ofNat b) = ofNat K a - ofNat K b := by
  by_cases h : b ≤ a
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have heq : (Int.ofNat (b + k) - Int.ofNat b) = Int.ofNat k := by
      change ((b + k : Nat) : Int) - ((b : Nat) : Int) = ((k : Nat) : Int); omega
    rw [heq, ofInt_ofNat, ofNat_add, sub_eq_add_neg, OrdCommRing.add_comm (ofNat K b),
        OrdCommRing.add_assoc, add_neg_cancel, add_zero]
  · have hlt : a < b := Nat.lt_of_not_ge h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    have hb : b = a + (k + 1) := by omega
    have heq : (Int.ofNat a - Int.ofNat b) = Int.negSucc k := by
      change ((a : Nat) : Int) - ((b : Nat) : Int) = Int.negSucc k
      rw [Int.negSucc_eq]; omega
    rw [heq]
    change -(ofNat K (k + 1)) = ofNat K a - ofNat K b
    rw [hb, sub_eq_add_neg, ofNat_add a (k + 1), neg_add, ← OrdCommRing.add_assoc,
        add_neg_cancel, OrdCommRing.zero_add]

theorem ofInt_add (a b : Int) : ofInt K (a + b) = ofInt K a + ofInt K b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      have h : Int.ofNat m + Int.ofNat n = Int.ofNat (m + n) := rfl
      rw [h, ofInt_ofNat, ofInt_ofNat, ofInt_ofNat, ofNat_add]
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = Int.ofNat m - Int.ofNat (n + 1) := by
        change ((m : Nat) : Int) + Int.negSucc n = ((m : Nat) : Int) - ((n + 1 : Nat) : Int)
        rw [Int.negSucc_eq]; omega
      rw [h, ofNat_sub_aux]
      rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = Int.ofNat n - Int.ofNat (m + 1) := by
        change Int.negSucc m + ((n : Nat) : Int) = ((n : Nat) : Int) - ((m + 1 : Nat) : Int)
        rw [Int.negSucc_eq]; omega
      rw [h, ofNat_sub_aux, sub_eq_add_neg, OrdCommRing.add_comm]
      rfl
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [h]
      change -(ofNat K (m + n + 1 + 1)) = -(ofNat K (m + 1)) + -(ofNat K (n + 1))
      have hmn : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hmn, ofNat_add, neg_add]

theorem ofInt_sub (a b : Int) : ofInt K (a - b) = ofInt K a - ofInt K b := by
  rw [Int.sub_eq_add_neg, ofInt_add, ofInt_neg, ← sub_eq_add_neg]

theorem ofInt_mul (a b : Int) : ofInt K (a * b) = ofInt K a * ofInt K b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      have h : Int.ofNat m * Int.ofNat n = Int.ofNat (m * n) := rfl
      rw [h, ofInt_ofNat, ofInt_ofNat, ofInt_ofNat, ofNat_mul]
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        rw [Int.negSucc_eq, Int.mul_neg]; rfl
      rw [h, ofInt_neg, ofInt_ofNat, ofNat_mul]
      change -(ofNat K m * ofNat K (n + 1)) = ofNat K m * -(ofNat K (n + 1))
      rw [mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        rw [Int.negSucc_eq, Int.neg_mul]; rfl
      rw [h, ofInt_neg, ofInt_ofNat, ofNat_mul]
      change -(ofNat K (m + 1) * ofNat K n) = -(ofNat K (m + 1)) * ofNat K n
      rw [neg_mul]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg]; rfl
      rw [h, ofInt_ofNat, ofNat_mul]
      change ofNat K (m + 1) * ofNat K (n + 1) = -(ofNat K (m + 1)) * -(ofNat K (n + 1))
      rw [neg_mul_neg]

theorem ofInt_pos {a : Int} (ha : (0 : Int) < a) : (0 : K) < ofInt K a := by
  cases a with
  | ofNat n =>
    have hn : 0 < n := by change (0 : Int) < ((n : Nat) : Int) at ha; omega
    exact ofNat_pos hn
  | negSucc n => rw [Int.negSucc_eq] at ha; omega

theorem ofInt_nonneg {a : Int} (ha : (0 : Int) ≤ a) : (0 : K) ≤ ofInt K a := by
  cases a with
  | ofNat n => exact ofNat_nonneg n
  | negSucc n => rw [Int.negSucc_eq] at ha; omega

theorem ofInt_lt_ofInt {a b : Int} (h : a < b) : ofInt K a < ofInt K b := by
  apply lt_of_sub_pos
  rw [← ofInt_sub]
  exact ofInt_pos (by omega)

theorem ofInt_le_ofInt {a b : Int} (h : a ≤ b) : ofInt K a ≤ ofInt K b := by
  apply le_of_sub_nonneg
  rw [← ofInt_sub]
  exact ofInt_nonneg (by omega)

/-- Sanity check: `Int` itself is an `OrdCommRing`, so the axioms are consistent. -/
instance : OrdCommRing Int where
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add_cancel := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  le_refl := Int.le_refl
  le_trans := Int.le_trans
  le_antisymm := Int.le_antisymm
  le_total := Int.le_total
  lt_iff_le_not_le := fun a b => by omega
  add_le_add_left := fun h c => by omega
  mul_pos := fun ha hb => Int.mul_pos ha hb
  zero_lt_one := by decide

/-! ## Section 2: Finite Sums over `Fin n` -/

def finSum : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSum_zero (n : Nat) : finSum n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, add_zero]

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp only [finSum, add_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    let A := finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let B := finSum n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let c := f ⟨n, Nat.lt_succ_self n⟩
    let d := g ⟨n, Nat.lt_succ_self n⟩
    calc (A + B) + (c + d)
        = A + (B + (c + d)) := OrdCommRing.add_assoc _ _ _
      _ = A + ((B + c) + d) := by rw [← OrdCommRing.add_assoc B c d]
      _ = A + ((c + B) + d) := by rw [OrdCommRing.add_comm B c]
      _ = A + (c + (B + d)) := by rw [OrdCommRing.add_assoc c B d]
      _ = (A + c) + (B + d) := by rw [← OrdCommRing.add_assoc]

theorem finSum_neg {n : Nat} (f : Fin n → K) :
    finSum n (fun i => -f i) = -(finSum n f) := by
  induction n with
  | zero => simp only [finSum, neg_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), neg_add]

theorem finSum_sub {n : Nat} (f g : Fin n → K) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  simp only [sub_eq_add_neg]
  rw [finSum_add, finSum_neg]

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp only [finSum, mul_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), OrdCommRing.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp only [finSum, zero_mul]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), right_distrib]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → K) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← finSum_add]

theorem finSum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ i, (0 : K) ≤ f i) :
    (0 : K) ≤ finSum n f := by
  induction n with
  | zero => exact OrdCommRing.le_refl 0
  | succ n ih =>
    simp only [finSum]
    exact add_nonneg (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_le_finSum {n : Nat} {f g : Fin n → K} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  apply le_of_sub_nonneg
  rw [← finSum_sub]
  exact finSum_nonneg (fun i => sub_nonneg_of_le (h i))

theorem finSum_eq_zero_of_nonneg {n : Nat} {f : Fin n → K}
    (hnonneg : ∀ i, (0 : K) ≤ f i) (hsum : finSum n f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [finSum] at hsum
    have hs : (0 : K) ≤ finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
      finSum_nonneg (fun i => hnonneg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hlast : (0 : K) ≤ f ⟨n, Nat.lt_succ_self n⟩ := hnonneg ⟨n, Nat.lt_succ_self n⟩
    have hlast_eq : f ⟨n, Nat.lt_succ_self n⟩ = 0 := by
      by_cases h0 : f ⟨n, Nat.lt_succ_self n⟩ = 0
      · exact h0
      · have hp : (0 : K) < finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩ :=
          add_pos_of_nonneg_of_pos hs (lt_of_le_of_ne hlast (Ne.symm h0))
        rw [hsum] at hp
        exact False.elim (lt_irrefl 0 hp)
    have hs_eq : finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
      rw [hlast_eq, add_zero] at hsum
      exact hsum
    intro i
    by_cases hi : i.val < n
    · exact ih (fun j => hnonneg ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) hs_eq ⟨i.val, hi⟩
    · have hval : i.val = n := by omega
      have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hval
      rw [heq]; exact hlast_eq

theorem finSum_pos_of_nonneg_of_exists_pos {n : Nat} {f : Fin n → K}
    (hnonneg : ∀ i, (0 : K) ≤ f i) (hex : ∃ i, (0 : K) < f i) : (0 : K) < finSum n f := by
  have hge := finSum_nonneg hnonneg
  apply lt_of_le_of_ne hge
  intro heq
  obtain ⟨i, hi⟩ := hex
  have h0 := finSum_eq_zero_of_nonneg hnonneg (Eq.symm heq) i
  rw [h0] at hi
  exact lt_irrefl 0 hi

theorem finSum_single {n : Nat} (k : Fin n) (f : Fin n → K) (h : ∀ i, i ≠ k → f i = 0) :
    finSum n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum]
    by_cases hk : k.val < n
    · have hlast : f ⟨n, Nat.lt_succ_self n⟩ = 0 :=
        h ⟨n, Nat.lt_succ_self n⟩ (fun heq => by have hv : n = k.val := congrArg Fin.val heq; omega)
      rw [hlast, add_zero]
      exact ih ⟨k.val, hk⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i hi => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          (fun heq => hi (Fin.ext (by have hv : i.val = k.val := congrArg Fin.val heq; exact hv))))
    · have hkval : k.val = n := by omega
      have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hkval
      have hzero : finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := by
        rw [← finSum_zero n]
        apply finSum_congr
        intro i
        exact h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          (fun heq => by have hv : i.val = k.val := congrArg Fin.val heq; omega)
      rw [hzero, OrdCommRing.zero_add, hkeq]

/-- Splitting off the first term of a finite sum. -/
theorem finSum_succ_first (n : Nat) (f : Fin (n + 1) → K) :
    finSum (n + 1) f = f ⟨0, Nat.succ_pos n⟩ + finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  induction n with
  | zero =>
    simp only [finSum, OrdCommRing.zero_add, add_zero]
  | succ n ih =>
    change finSum (n + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ =
      f ⟨0, Nat.succ_pos (n + 1)⟩ +
      (finSum n (fun i => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩) + f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), OrdCommRing.add_assoc]

/-- Cyclic shift by 1 leaves a finite sum invariant. -/
theorem finSum_shift_one {N : Nat} (hN : 1 ≤ N) (f : Fin N → K) :
    finSum N (fun i => f ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩) = finSum N f := by
  cases N with
  | zero => omega
  | succ n =>
    conv => rhs; rw [finSum_succ_first]
    change finSum n (fun i => f ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) +
        f ⟨(n + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ = _
    have hfront : finSum n (fun i => f ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) =
        finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
      apply finSum_congr
      intro i
      congr 1
      apply Fin.ext
      exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
    have hlast' : f ⟨(n + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ = f ⟨0, Nat.succ_pos n⟩ := by
      congr 1; exact Fin.ext (Nat.mod_self (n + 1))
    rw [hfront, hlast', OrdCommRing.add_comm]

/-- Cyclic shift by `k` leaves a finite sum invariant. -/
theorem finSum_shift {N : Nat} (hN : 1 ≤ N) (k : Nat) (f : Fin N → K) :
    finSum N (fun i => f ⟨(i.val + k) % N, Nat.mod_lt _ (by omega)⟩) = finSum N f := by
  induction k with
  | zero =>
    apply finSum_congr
    intro i; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  | succ k ih =>
    have h1 := finSum_shift_one hN (fun i => f ⟨(i.val + k) % N, Nat.mod_lt _ (by omega)⟩)
    rw [ih] at h1
    rw [← h1]
    apply finSum_congr
    intro i
    congr 1
    apply Fin.ext
    have hmod : ((i.val + 1) % N + k) % N = (i.val + (k + 1)) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    exact hmod.symm

/-- Grouping a sum over `Fin (8 * m)` into `m` blocks of 8. -/
theorem finSum_blocks8 (m : Nat) (f : Fin (8 * m) → K) :
    finSum (8 * m) f =
      finSum m (fun b => finSum 8 (fun j => f ⟨8 * b.val + j.val, by omega⟩)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hsplit : ∀ (a : Nat) (g : Fin (a + 8) → K),
        finSum (a + 8) g =
          finSum a (fun i => g ⟨i.val, by omega⟩) +
          finSum 8 (fun j => g ⟨a + j.val, by omega⟩) := by
      intro a g
      simp only [finSum, Nat.add_zero]
      repeat rw [OrdCommRing.add_assoc]
      rw [OrdCommRing.zero_add]
    have h8 := hsplit (8 * m) f
    change finSum (8 * m + 8) f =
      finSum m (fun b => finSum 8 (fun j => f ⟨8 * b.val + j.val, by omega⟩)) +
      finSum 8 (fun j => f ⟨8 * m + j.val, by omega⟩)
    rw [h8, ih (fun i => f ⟨i.val, by omega⟩)]

/-- Evaluating `ofInt` sum. -/
theorem finSum_ofInt {n : Nat} (f : Fin n → Int) :
    finSum n (fun i => ofInt K (f i)) = ofInt K (finSum n f) := by
  induction n with
  | zero => exact ofInt_zero.symm
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), ← ofInt_add]

/-! ## Section 3: Circulant Graph $C_{8m}(1,2)$ and Twisted Period-8 Signing -/

private theorem mod_add_cancel {N i k : Nat} (hi : i < N) (hk : k ≤ N) :
    ((i + k) % N + (N - k)) % N = i := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : i + k + (N - k) = i + N := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private theorem mod_of_ge_lt {a N : Nat} (h1 : N ≤ a) (h2 : a < 2 * N) : a % N = a - N := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

private theorem mod_shift_ne_self {N i k : Nat} (hi : i < N) (hk1 : 1 ≤ k) (hk2 : k < N) :
    (i + k) % N ≠ i := by
  by_cases h : i + k < N
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [mod_of_ge_lt (by omega) (by omega)]; omega

private theorem mod_add_eq_iff {N i j k : Nat} (hi : i < N) (hj : j < N) (hk : k ≤ N) :
    (j + k) % N = i ↔ j = (i + (N - k)) % N := by
  constructor
  · intro h
    have h1 := mod_add_cancel hj hk
    rw [h] at h1
    exact h1.symm
  · intro h
    rw [h, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : i + (N - k) + k = i + N := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- Exact adjacency predicate of the circulant graph $C_{8m}(1, 2)$ on $\mathrm{Fin}(8m)$. -/
def circAdj (m : Nat) (hm : 1 ≤ m) (i j : Fin (8 * m)) : Bool :=
  let N := 8 * m
  have _ := hm
  ((i.val + 1) % N == j.val) || ((j.val + 1) % N == i.val) ||
  ((i.val + 2) % N == j.val) || ((j.val + 2) % N == i.val)

theorem circAdj_irrefl (m : Nat) (hm : 1 ≤ m) (i : Fin (8 * m)) :
    circAdj m hm i i = false := by
  unfold circAdj
  have h1 : (i.val + 1) % (8 * m) ≠ i.val := mod_shift_ne_self i.isLt (by omega) (by omega)
  have h2 : (i.val + 2) % (8 * m) ≠ i.val := mod_shift_ne_self i.isLt (by omega) (by omega)
  simp [h1, h2]

theorem circAdj_symm (m : Nat) (hm : 1 ≤ m) (i j : Fin (8 * m)) :
    circAdj m hm i j = circAdj m hm j i := by
  unfold circAdj
  let a := ((i.val + 1) % (8 * m) == j.val)
  let b := ((j.val + 1) % (8 * m) == i.val)
  let c := ((i.val + 2) % (8 * m) == j.val)
  let d := ((j.val + 2) % (8 * m) == i.val)
  change (((a || b) || c) || d) = (((b || a) || d) || c)
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- The four neighbors of vertex `i` in $C_{8m}(1,2)$: `i+1, i-1, i+2, i-2 (mod 8m)`. -/
def circNbr (m : Nat) (hm : 1 ≤ m) (i : Fin (8 * m)) : Fin 4 → Fin (8 * m)
  | ⟨0, _⟩ => ⟨(i.val + 1) % (8 * m), Nat.mod_lt _ (by omega)⟩
  | ⟨1, _⟩ => ⟨(i.val + (8 * m - 1)) % (8 * m), Nat.mod_lt _ (by omega)⟩
  | ⟨2, _⟩ => ⟨(i.val + 2) % (8 * m), Nat.mod_lt _ (by omega)⟩
  | ⟨3, _⟩ => ⟨(i.val + (8 * m - 2)) % (8 * m), Nat.mod_lt _ (by omega)⟩

private theorem mod_shift_distinct {N i a b : Nat} (hi : i < N) (ha : a < N) (hb : b < N) (hne : a ≠ b) :
    (i + a) % N ≠ (i + b) % N := by
  by_cases h1 : i + a < N <;> by_cases h2 : i + b < N
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega
  · rw [Nat.mod_eq_of_lt h1, mod_of_ge_lt (by omega) (by omega)]; omega
  · rw [mod_of_ge_lt (by omega) (by omega), Nat.mod_eq_of_lt h2]; omega
  · rw [mod_of_ge_lt (by omega) (by omega), mod_of_ge_lt (by omega) (by omega)]; omega

theorem circNbr_distinct (m : Nat) (hm : 1 ≤ m) (i : Fin (8 * m))
    (a b : Fin 4) (hab : a ≠ b) : circNbr m hm i a ≠ circNbr m hm i b := by
  have hi := i.isLt
  have hN : 8 ≤ 8 * m := by omega
  intro heq
  have hval := congrArg Fin.val heq
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => exact hab rfl
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ =>
    simp only [circNbr] at hval
    exact mod_shift_distinct hi (by omega) (by omega) (by omega) hval

theorem circAdj_iff_nbr (m : Nat) (hm : 1 ≤ m) (i j : Fin (8 * m)) :
    circAdj m hm i j = true ↔
      j = circNbr m hm i 0 ∨ j = circNbr m hm i 1 ∨
      j = circNbr m hm i 2 ∨ j = circNbr m hm i 3 := by
  have hi := i.isLt
  have hj := j.isLt
  unfold circAdj circNbr
  constructor
  · intro h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (((h | h) | h) | h)
    · exact Or.inl (Fin.ext h.symm)
    · exact Or.inr (Or.inl (Fin.ext ((mod_add_eq_iff hi hj (by omega)).mp h)))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h.symm)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext ((mod_add_eq_iff hi hj (by omega)).mp h))))
  · intro h
    simp only [Bool.or_eq_true, beq_iff_eq]
    rcases h with (rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr ((mod_add_eq_iff hi (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl)))
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ((mod_add_eq_iff hi (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl)

/-- Period-8 step-2 sign pattern of Theorem 26: `(+, +, -, +, -, -, +, -)`. -/
def pat8 (i : Nat) : Int :=
  match i % 8 with
  | 0 => 1
  | 1 => 1
  | 2 => -1
  | 3 => 1
  | 4 => -1
  | 5 => -1
  | 6 => 1
  | _ => -1

theorem pat8_pm1 (i : Nat) : pat8 i = 1 ∨ pat8 i = -1 := by
  unfold pat8
  have h : i % 8 < 8 := Nat.mod_lt i (by omega)
  match hmod : i % 8 with
  | 0 | 1 | 3 | 6 => exact Or.inl rfl
  | 2 | 4 | 5 | 7 => exact Or.inr rfl
  | k + 8 => omega

theorem pat8_shift4 (i : Nat) : pat8 (i + 4) = -pat8 i := by
  unfold pat8
  have h1 : (i + 4) % 8 = (i % 8 + 4) % 8 := by omega
  rw [h1]
  have h : i % 8 < 8 := Nat.mod_lt i (by omega)
  match hmod : i % 8 with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | k + 8 => omega

/-- Step-1 sign on edge `{i, (i+1) mod N}`: `+1` for `i < N-1`, `-1` for `i = N-1` (opposite holonomy). -/
def step1Sign (N i : Nat) : Int :=
  if i + 1 = N then -1 else 1

/-- Step-2 sign on edge `{i, (i+2) mod N}`: `pat8 i` for `i < N-2`, `-pat8 i` for `i ≥ N-2`. -/
def step2Sign (N i : Nat) : Int :=
  if i + 2 < N then pat8 i else -pat8 i

theorem step1Sign_pm1 (N i : Nat) : step1Sign N i = 1 ∨ step1Sign N i = -1 := by
  unfold step1Sign; split <;> simp

theorem step2Sign_pm1 (N i : Nat) : step2Sign N i = 1 ∨ step2Sign N i = -1 := by
  unfold step2Sign
  split
  · exact pat8_pm1 i
  · cases pat8_pm1 i with
    | inl h => rw [h]; exact Or.inr rfl
    | inr h => rw [h]; exact Or.inl rfl

/-- Exact signed adjacency matrix $A_{\tilde{\sigma}^{(8)}_m}$ on $C_{8m}(1, 2)$. -/
def twistedMat (m : Nat) (hm : 1 ≤ m) (i j : Fin (8 * m)) : Int :=
  let N := 8 * m
  have _ := hm
  if (i.val + 1) % N = j.val then step1Sign N i.val
  else if (j.val + 1) % N = i.val then step1Sign N j.val
  else if (i.val + 2) % N = j.val then step2Sign N i.val
  else if (j.val + 2) % N = i.val then step2Sign N j.val
  else 0

theorem twistedMat_symm (m : Nat) (hm : 1 ≤ m) (i j : Fin (8 * m)) :
    twistedMat m hm i j = twistedMat m hm j i := by
  have hi := i.isLt
  unfold twistedMat
  by_cases h1 : (i.val + 1) % (8 * m) = j.val
  · have h2 : (j.val + 1) % (8 * m) ≠ i.val := by
      rw [← h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      exact mod_shift_ne_self (k := 2) hi (by omega) (by omega)
    simp [h1, h2]
  · by_cases h2 : (j.val + 1) % (8 * m) = i.val
    · simp [h1, h2]
    · by_cases h3 : (i.val + 2) % (8 * m) = j.val
      · have h4 : (j.val + 2) % (8 * m) ≠ i.val := by
          rw [← h3, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          exact mod_shift_ne_self (k := 4) hi (by omega) (by omega)
        simp [h1, h2, h3, h4]
      · by_cases h4 : (j.val + 2) % (8 * m) = i.val
        · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3, h4]

theorem twistedMat_valid_signing (m : Nat) (hm : 1 ≤ m) (i j : Fin (8 * m)) :
    (circAdj m hm i j = true → twistedMat m hm i j = 1 ∨ twistedMat m hm i j = -1) ∧
    (circAdj m hm i j = false → twistedMat m hm i j = 0) := by
  unfold circAdj twistedMat
  constructor
  · intro h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    by_cases h1 : (i.val + 1) % (8 * m) = j.val
    · simp [h1]; exact step1Sign_pm1 _ _
    · by_cases h2 : (j.val + 1) % (8 * m) = i.val
      · simp [h1, h2]; exact step1Sign_pm1 _ _
      · by_cases h3 : (i.val + 2) % (8 * m) = j.val
        · simp [h1, h2, h3]; exact step2Sign_pm1 _ _
        · by_cases h4 : (j.val + 2) % (8 * m) = i.val
          · simp [h1, h2, h3, h4]; exact step2Sign_pm1 _ _
          · rcases h with (((h | h) | h) | h) <;> contradiction
  · intro h
    have hnot : ¬ ((i.val + 1) % (8 * m) = j.val ∨ (j.val + 1) % (8 * m) = i.val ∨
                   (i.val + 2) % (8 * m) = j.val ∨ (j.val + 2) % (8 * m) = i.val) := by
      intro hor
      have htrue : ((((i.val + 1) % (8 * m) == j.val) || ((j.val + 1) % (8 * m) == i.val)) ||
                    ((i.val + 2) % (8 * m) == j.val) || ((j.val + 2) % (8 * m) == i.val)) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq]
        rcases hor with (h1 | h2 | h3 | h4)
        · exact Or.inl (Or.inl (Or.inl h1))
        · exact Or.inl (Or.inl (Or.inr h2))
        · exact Or.inl (Or.inr h3)
        · exact Or.inr h4
      rw [htrue] at h; contradiction
    have h1 : (i.val + 1) % (8 * m) ≠ j.val := fun x => hnot (Or.inl x)
    have h2 : (j.val + 1) % (8 * m) ≠ i.val := fun x => hnot (Or.inr (Or.inl x))
    have h3 : (i.val + 2) % (8 * m) ≠ j.val := fun x => hnot (Or.inr (Or.inr (Or.inl x)))
    have h4 : (j.val + 2) % (8 * m) ≠ i.val := fun x => hnot (Or.inr (Or.inr (Or.inr x)))
    simp [h1, h2, h3, h4]

/-- Matrix-vector product `(A v)_i` for an integer matrix `A`. -/
def matVec (n : Nat) (A : Fin n → Fin n → Int) (v : Fin n → K) (i : Fin n) : K :=
  finSum n (fun j => ofInt K (A i j) * v j)

/-- Quadratic form `v^T A v` for an integer matrix `A`. -/
def quadForm (n : Nat) (A : Fin n → Fin n → Int) (v : Fin n → K) : K :=
  finSum n (fun i => v i * matVec n A v i)

/-- Squared Euclidean norm `∑_i v_i^2`. -/
def normSq (n : Nat) (v : Fin n → K) : K :=
  finSum n (fun i => v i * v i)

theorem normSq_nonneg (n : Nat) (v : Fin n → K) : (0 : K) ≤ normSq n v :=
  finSum_nonneg (fun i => sq_nonneg (v i))

theorem normSq_pos_of_ne_zero {n : Nat} {v : Fin n → K} (hv : ∃ i, v i ≠ 0) :
    (0 : K) < normSq n v := by
  obtain ⟨i, hi⟩ := hv
  exact finSum_pos_of_nonneg_of_exists_pos (fun j => sq_nonneg (v j)) ⟨i, sq_pos_of_ne_zero hi⟩

theorem twistedMat_row_sum (m : Nat) (hm : 1 ≤ m) (v : Fin (8 * m) → K) (i : Fin (8 * m)) :
    matVec (8 * m) (twistedMat m hm) v i =
      ofInt K (step1Sign (8 * m) i.val) * v (circNbr m hm i 0) +
      ofInt K (step1Sign (8 * m) (circNbr m hm i 1).val) * v (circNbr m hm i 1) +
      ofInt K (step2Sign (8 * m) i.val) * v (circNbr m hm i 2) +
      ofInt K (step2Sign (8 * m) (circNbr m hm i 3).val) * v (circNbr m hm i 3) := by
  have hi := i.isLt; have hN : 8 ≤ 8 * m := by omega
  let j0 := circNbr m hm i 0
  let j1 := circNbr m hm i 1
  let j2 := circNbr m hm i 2
  let j3 := circNbr m hm i 3
  have hd01 : j0 ≠ j1 := circNbr_distinct m hm i 0 1 (by decide)
  have hd02 : j0 ≠ j2 := circNbr_distinct m hm i 0 2 (by decide)
  have hd03 : j0 ≠ j3 := circNbr_distinct m hm i 0 3 (by decide)
  have hd12 : j1 ≠ j2 := circNbr_distinct m hm i 1 2 (by decide)
  have hd13 : j1 ≠ j3 := circNbr_distinct m hm i 1 3 (by decide)
  have hd23 : j2 ≠ j3 := circNbr_distinct m hm i 2 3 (by decide)
  let t0 : Fin (8 * m) → K := fun j => if j = j0 then ofInt K (step1Sign (8 * m) i.val) * v j else 0
  let t1 : Fin (8 * m) → K := fun j => if j = j1 then ofInt K (step1Sign (8 * m) j1.val) * v j else 0
  let t2 : Fin (8 * m) → K := fun j => if j = j2 then ofInt K (step2Sign (8 * m) i.val) * v j else 0
  let t3 : Fin (8 * m) → K := fun j => if j = j3 then ofInt K (step2Sign (8 * m) j3.val) * v j else 0
  have hpoint : ∀ j : Fin (8 * m),
      ofInt K (twistedMat m hm i j) * v j = ((t0 j + t1 j) + t2 j) + t3 j := by
    intro j
    have hj := j.isLt
    by_cases h0 : j = j0
    · subst h0
      have hmat : twistedMat m hm i j0 = step1Sign (8 * m) i.val := by
        unfold twistedMat; simp [j0, circNbr]
      simp [t0, t1, t2, t3, hd01, hd02, hd03, hmat, add_zero]
    · by_cases h1 : j = j1
      · subst h1
        have hmat : twistedMat m hm i j1 = step1Sign (8 * m) j1.val := by
          unfold twistedMat
          have ha : (i.val + 1) % (8 * m) ≠ j1.val := fun h => hd01 (Fin.ext h)
          have hb : (j1.val + 1) % (8 * m) = i.val :=
            (mod_add_eq_iff hi j1.isLt (by omega)).mpr rfl
          simp [ha, hb]
        simp [t0, t1, t2, t3, hd01.symm, hd12, hd13, hmat, OrdCommRing.zero_add, add_zero]
      · by_cases h2 : j = j2
        · subst h2
          have hmat : twistedMat m hm i j2 = step2Sign (8 * m) i.val := by
            unfold twistedMat
            have ha : (i.val + 1) % (8 * m) ≠ j2.val := fun h => hd02 (Fin.ext h)
            have hb : (j2.val + 1) % (8 * m) ≠ i.val := fun h =>
              hd12 ((Fin.ext ((mod_add_eq_iff hi j2.isLt (by omega)).mp h)).symm)
            have hc : (i.val + 2) % (8 * m) = j2.val := by simp [j2, circNbr]
            simp [ha, hb, hc]
          simp [t0, t1, t2, t3, hd02.symm, hd12.symm, hd23, hmat, OrdCommRing.zero_add, add_zero]
        · by_cases h3 : j = j3
          · subst h3
            have hmat : twistedMat m hm i j3 = step2Sign (8 * m) j3.val := by
              unfold twistedMat
              have ha : (i.val + 1) % (8 * m) ≠ j3.val := fun h => hd03 (Fin.ext h)
              have hb : (j3.val + 1) % (8 * m) ≠ i.val := fun h =>
                hd13 ((Fin.ext ((mod_add_eq_iff hi j3.isLt (by omega)).mp h)).symm)
              have hc : (i.val + 2) % (8 * m) ≠ j3.val := fun h => hd23 (Fin.ext h)
              have hd : (j3.val + 2) % (8 * m) = i.val :=
                (mod_add_eq_iff hi j3.isLt (by omega)).mpr rfl
              simp [ha, hb, hc, hd]
            simp [t0, t1, t2, t3, hd03.symm, hd13.symm, hd23.symm, hmat, OrdCommRing.zero_add, add_zero]
          · have hadj : circAdj m hm i j = false := by
              cases h : circAdj m hm i j
              · rfl
              · rw [circAdj_iff_nbr] at h
                rcases h with (rfl | rfl | rfl | rfl) <;> contradiction
            have hmat := (twistedMat_valid_signing m hm i j).2 hadj
            simp [t0, t1, t2, t3, h0, h1, h2, h3, hmat, ofInt_zero, zero_mul, add_zero]
  unfold matVec
  rw [finSum_congr hpoint, finSum_add, finSum_add, finSum_add]
  have hs0 : finSum (8 * m) t0 = ofInt K (step1Sign (8 * m) i.val) * v j0 := by
    rw [finSum_single j0 t0 (fun j hne => by simp [t0, hne])]; simp [t0]
  have hs1 : finSum (8 * m) t1 = ofInt K (step1Sign (8 * m) j1.val) * v j1 := by
    rw [finSum_single j1 t1 (fun j hne => by simp [t1, hne])]; simp [t1]
  have hs2 : finSum (8 * m) t2 = ofInt K (step2Sign (8 * m) i.val) * v j2 := by
    rw [finSum_single j2 t2 (fun j hne => by simp [t2, hne])]; simp [t2]
  have hs3 : finSum (8 * m) t3 = ofInt K (step2Sign (8 * m) j3.val) * v j3 := by
    rw [finSum_single j3 t3 (fun j hne => by simp [t3, hne])]; simp [t3]
  rw [hs0, hs1, hs2, hs3]

/-- Edge-sum formula for `v^T A v`: sums over all `8m` step-1 and `8m` step-2 edges (each counted twice). -/
theorem quadForm_twistedMat_eq_edgeSum (m : Nat) (hm : 1 ≤ m) (v : Fin (8 * m) → K) :
    quadForm (8 * m) (twistedMat m hm) v =
      finSum (8 * m) (fun i =>
        ofInt K (2 * step1Sign (8 * m) i.val) * (v i * v ⟨(i.val + 1) % (8 * m), Nat.mod_lt _ (by omega)⟩) +
        ofInt K (2 * step2Sign (8 * m) i.val) * (v i * v ⟨(i.val + 2) % (8 * m), Nat.mod_lt _ (by omega)⟩)) := by
  have hN : 1 ≤ 8 * m := by omega
  unfold quadForm
  have hrow : ∀ i : Fin (8 * m),
      v i * matVec (8 * m) (twistedMat m hm) v i =
        ((ofInt K (step1Sign (8 * m) i.val) * (v i * v (circNbr m hm i 0)) +
          ofInt K (step1Sign (8 * m) (circNbr m hm i 1).val) * (v (circNbr m hm i 1) * v i)) +
         ofInt K (step2Sign (8 * m) i.val) * (v i * v (circNbr m hm i 2))) +
        ofInt K (step2Sign (8 * m) (circNbr m hm i 3).val) * (v (circNbr m hm i 3) * v i) := by
    intro i
    rw [twistedMat_row_sum m hm v i]
    rw [OrdCommRing.left_distrib, OrdCommRing.left_distrib, OrdCommRing.left_distrib]
    congr 1; congr 1; congr 1
    · rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm (v i), OrdCommRing.mul_assoc]
    · rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm (v i), OrdCommRing.mul_assoc,
          OrdCommRing.mul_comm (v i)]
    · rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm (v i), OrdCommRing.mul_assoc]
    · rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm (v i), OrdCommRing.mul_assoc,
          OrdCommRing.mul_comm (v i)]
  rw [finSum_congr hrow, finSum_add, finSum_add, finSum_add]
  have hshift1 :
      finSum (8 * m) (fun i => ofInt K (step1Sign (8 * m) (circNbr m hm i 1).val) * (v (circNbr m hm i 1) * v i)) =
      finSum (8 * m) (fun i => ofInt K (step1Sign (8 * m) i.val) * (v i * v ⟨(i.val + 1) % (8 * m), Nat.mod_lt _ (by omega)⟩)) := by
    rw [← finSum_shift hN 1]
    apply finSum_congr
    intro i
    have hidx : circNbr m hm ⟨(i.val + 1) % (8 * m), Nat.mod_lt _ (by omega)⟩ 1 = i := by
      apply Fin.ext; simp only [circNbr]
      exact mod_add_cancel i.isLt (by omega)
    rw [hidx]
  have hshift2 :
      finSum (8 * m) (fun i => ofInt K (step2Sign (8 * m) (circNbr m hm i 3).val) * (v (circNbr m hm i 3) * v i)) =
      finSum (8 * m) (fun i => ofInt K (step2Sign (8 * m) i.val) * (v i * v ⟨(i.val + 2) % (8 * m), Nat.mod_lt _ (by omega)⟩)) := by
    rw [← finSum_shift hN 2]
    apply finSum_congr
    intro i
    have hidx : circNbr m hm ⟨(i.val + 2) % (8 * m), Nat.mod_lt _ (by omega)⟩ 3 = i := by
      apply Fin.ext; simp only [circNbr]
      exact mod_add_cancel i.isLt (by omega)
    rw [hidx]
  rw [hshift1, hshift2]
  have hc0 : (fun i : Fin (8 * m) => ofInt K (step1Sign (8 * m) i.val) * (v i * v (circNbr m hm i 0))) =
      (fun i : Fin (8 * m) => ofInt K (step1Sign (8 * m) i.val) * (v i * v ⟨(i.val + 1) % (8 * m), Nat.mod_lt _ (by omega)⟩)) := rfl
  have hc2 : (fun i : Fin (8 * m) => ofInt K (step2Sign (8 * m) i.val) * (v i * v (circNbr m hm i 2))) =
      (fun i : Fin (8 * m) => ofInt K (step2Sign (8 * m) i.val) * (v i * v ⟨(i.val + 2) % (8 * m), Nat.mod_lt _ (by omega)⟩)) := rfl
  rw [hc0, hc2]
  let S1 := finSum (8 * m) (fun i => ofInt K (step1Sign (8 * m) i.val) * (v i * v ⟨(i.val + 1) % (8 * m), Nat.mod_lt _ (by omega)⟩))
  let S2 := finSum (8 * m) (fun i => ofInt K (step2Sign (8 * m) i.val) * (v i * v ⟨(i.val + 2) % (8 * m), Nat.mod_lt _ (by omega)⟩))
  have hgoal : ((S1 + S1) + S2) + S2 = (S1 + S1) + (S2 + S2) := OrdCommRing.add_assoc _ _ _
  rw [hgoal, ← finSum_add, ← finSum_add, ← finSum_add]
  apply finSum_congr
  intro i
  congr 1
  · rw [← right_distrib, ← ofInt_add]
    have h2 : step1Sign (8 * m) i.val + step1Sign (8 * m) i.val = 2 * step1Sign (8 * m) i.val := by omega
    rw [h2]
  · rw [← right_distrib, ← ofInt_add]
    have h2 : step2Sign (8 * m) i.val + step2Sign (8 * m) i.val = 2 * step2Sign (8 * m) i.val := by omega
    rw [h2]

/-! ## Section 4: Exact Anti-Symmetry $\Phi^T A_{\tilde{\sigma}^{(8)}_m} \Phi = -A_{\tilde{\sigma}^{(8)}_m}$ -/

def phiSign (N i : Nat) : Int :=
  (if i % 2 = 0 then 1 else -1) * (if i + 4 < N then 1 else -1)

theorem phiSign_sq (N i : Nat) : phiSign N i * phiSign N i = 1 := by
  unfold phiSign
  split <;> split <;> decide

def applyPhi (m : Nat) (hm : 1 ≤ m) (v : Fin (8 * m) → K) (i : Fin (8 * m)) : K :=
  ofInt K (phiSign (8 * m) i.val) * v ⟨(i.val + 4) % (8 * m), Nat.mod_lt _ (by omega)⟩

theorem applyPhi_normSq (m : Nat) (hm : 1 ≤ m) (v : Fin (8 * m) → K) :
    normSq (8 * m) (applyPhi m hm v) = normSq (8 * m) v := by
  unfold normSq applyPhi
  have hpt : ∀ i : Fin (8 * m),
      (ofInt K (phiSign (8 * m) i.val) * v ⟨(i.val + 4) % (8 * m), Nat.mod_lt _ (by omega)⟩) *
      (ofInt K (phiSign (8 * m) i.val) * v ⟨(i.val + 4) % (8 * m), Nat.mod_lt _ (by omega)⟩) =
      v ⟨(i.val + 4) % (8 * m), Nat.mod_lt _ (by omega)⟩ *
      v ⟨(i.val + 4) % (8 * m), Nat.mod_lt _ (by omega)⟩ := by
    intro i
    let c := ofInt K (phiSign (8 * m) i.val)
    let x := v ⟨(i.val + 4) % (8 * m), Nat.mod_lt _ (by omega)⟩
    have hc2 : c * c = 1 := by
      rw [← ofInt_mul, phiSign_sq, ofInt_one]
    calc (c * x) * (c * x)
        = ((c * x) * c) * x := (OrdCommRing.mul_assoc _ _ _).symm
      _ = (c * (x * c)) * x := by rw [OrdCommRing.mul_assoc c x c]
      _ = (c * (c * x)) * x := by rw [OrdCommRing.mul_comm x c]
      _ = ((c * c) * x) * x := by rw [← OrdCommRing.mul_assoc c c x]
      _ = (1 * x) * x := by rw [hc2]
      _ = x * x := by rw [OrdCommRing.one_mul]
  rw [finSum_congr hpt]
  exact finSum_shift (by omega) 4 (fun i => v i * v i)

private theorem phiSign_step1 (m : Nat) (hm : 1 ≤ m) (i : Nat) (hi : i < 8 * m) :
    step1Sign (8 * m) i * phiSign (8 * m) i * phiSign (8 * m) ((i + 1) % (8 * m)) =
    -step1Sign (8 * m) ((i + 4) % (8 * m)) := by
  have hN : 8 ≤ 8 * m := by omega
  unfold step1Sign phiSign
  by_cases h1 : i + 1 = 8 * m
  · have hmod4 : (i + 4) % (8 * m) = 3 := by rw [mod_of_ge_lt (by omega) (by omega)]; omega
    have hev : i % 2 = 1 := by omega
    have hlt1 : ¬ (i + 4 < 8 * m) := by omega
    have hlt2 : 0 + 4 < 8 * m := by omega
    have hne : ¬ (3 + 1 = 8 * m) := by omega
    simp [h1, hmod4, hev, hlt1, hlt2, hne]
  · have hmod1 : (i + 1) % (8 * m) = i + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod1]
    by_cases h5 : i + 5 = 8 * m
    · have hmod4 : (i + 4) % (8 * m) = 8 * m - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hlt1 : i + 4 < 8 * m := by omega
      have hlt2 : ¬ (i + 1 + 4 < 8 * m) := by omega
      have hne4 : (8 * m - 1) + 1 = 8 * m := by omega
      have hev : i % 2 = 1 := by omega
      have hev2 : (i + 1) % 2 = 0 := by omega
      simp [h1, hmod4, hlt1, hlt2, hne4, hev, hev2]
    · by_cases hlt1 : i + 4 < 8 * m
      · have hlt2 : i + 1 + 4 < 8 * m := by omega
        have hmod4 : (i + 4) % (8 * m) = i + 4 := Nat.mod_eq_of_lt hlt1
        have hne4 : ¬ (i + 4 + 1 = 8 * m) := by omega
        by_cases hev : i % 2 = 0
        · have hev2 : (i + 1) % 2 ≠ 0 := by omega
          simp [h1, hlt1, hlt2, hmod4, hne4, hev, hev2]
        · have hev2 : (i + 1) % 2 = 0 := by omega
          simp [h1, hlt1, hlt2, hmod4, hne4, hev, hev2]
      · have hlt2 : ¬ (i + 1 + 4 < 8 * m) := by omega
        have hmod4 : (i + 4) % (8 * m) = i + 4 - 8 * m := mod_of_ge_lt (by omega) (by omega)
        have hne4 : ¬ (i + 4 - 8 * m + 1 = 8 * m) := by omega
        by_cases hev : i % 2 = 0
        · have hev2 : (i + 1) % 2 ≠ 0 := by omega
          simp [h1, hlt1, hlt2, hmod4, hne4, hev, hev2]
        · have hev2 : (i + 1) % 2 = 0 := by omega
          simp [h1, hlt1, hlt2, hmod4, hne4, hev, hev2]

private theorem phiSign_step2 (m : Nat) (hm : 1 ≤ m) (i : Nat) (hi : i < 8 * m) :
    step2Sign (8 * m) i * phiSign (8 * m) i * phiSign (8 * m) ((i + 2) % (8 * m)) =
    -step2Sign (8 * m) ((i + 4) % (8 * m)) := by
  have hN : 8 ≤ 8 * m := by omega
  have hpat : pat8 ((i + 4) % (8 * m)) = -pat8 i := by
    have hmod8 : ((i + 4) % (8 * m)) % 8 = (i + 4) % 8 :=
      Nat.mod_mod_of_dvd (i + 4) ⟨m, rfl⟩
    unfold pat8 at *
    have hs := pat8_shift4 i
    unfold pat8 at hs
    rw [hmod8, hs]
  unfold step2Sign phiSign
  have hpar : ((i + 2) % (8 * m)) % 2 = i % 2 := by
    rw [Nat.mod_mod_of_dvd (i + 2) ⟨4 * m, by omega⟩]; omega
  rw [hpar]
  have hpar_sq : (if i % 2 = 0 then (1 : Int) else -1) * (if i % 2 = 0 then (1 : Int) else -1) = 1 := by
    split <;> decide
  have hrearr : ∀ (a b c d : Int), a * (b * c) * (b * d) = a * (b * b) * (c * d) := by
    intro a b c d
    calc a * (b * c) * (b * d)
        = (a * b * c) * (b * d) := by rw [Int.mul_assoc a b c]
      _ = (a * b) * (c * (b * d)) := Int.mul_assoc _ _ _
      _ = (a * b) * (b * (c * d)) := by rw [← Int.mul_assoc c b d, Int.mul_comm c b, Int.mul_assoc b c d]
      _ = ((a * b) * b) * (c * d) := (Int.mul_assoc _ _ _).symm
      _ = a * (b * b) * (c * d) := by rw [Int.mul_assoc a b b]
  rw [hrearr, hpar_sq, Int.mul_one]
  by_cases hA : i + 6 < 8 * m
  · have h1 : i + 2 < 8 * m := by omega
    have h2 : i + 4 < 8 * m := by omega
    have h3 : (i + 2) % (8 * m) + 4 < 8 * m := by rw [Nat.mod_eq_of_lt h1]; omega
    have h4 : (i + 4) % (8 * m) + 2 < 8 * m := by rw [Nat.mod_eq_of_lt h2]; omega
    simp [h1, h2, h3, h4, hpat]
  · by_cases hB : i + 4 < 8 * m
    · have h1 : i + 2 < 8 * m := by omega
      have h2 : ¬ ((i + 2) % (8 * m) + 4 < 8 * m) := by rw [Nat.mod_eq_of_lt h1]; omega
      have h3 : ¬ ((i + 4) % (8 * m) + 2 < 8 * m) := by rw [Nat.mod_eq_of_lt hB]; omega
      simp [h1, hB, h2, h3, hpat]
    · by_cases hC : i + 2 < 8 * m
      · have h2 : ¬ ((i + 2) % (8 * m) + 4 < 8 * m) := by rw [Nat.mod_eq_of_lt hC]; omega
        have h3 : (i + 4) % (8 * m) + 2 < 8 * m := by rw [mod_of_ge_lt (by omega) (by omega)]; omega
        simp [hC, hB, h2, h3, hpat]
      · have h2 : (i + 2) % (8 * m) + 4 < 8 * m := by rw [mod_of_ge_lt (by omega) (by omega)]; omega
        have h3 : (i + 4) % (8 * m) + 2 < 8 * m := by rw [mod_of_ge_lt (by omega) (by omega)]; omega
        simp [hC, hB, h2, h3, hpat]

theorem applyPhi_quad_form (m : Nat) (hm : 1 ≤ m) (v : Fin (8 * m) → K) :
    quadForm (8 * m) (twistedMat m hm) (applyPhi m hm v) =
    -quadForm (8 * m) (twistedMat m hm) v := by
  rw [quadForm_twistedMat_eq_edgeSum, quadForm_twistedMat_eq_edgeSum, ← finSum_neg]
  rw [← finSum_shift (by omega) 4 (fun i =>
    -(ofInt K (2 * step1Sign (8 * m) i.val) * (v i * v ⟨(i.val + 1) % (8 * m), Nat.mod_lt _ (by omega)⟩) +
      ofInt K (2 * step2Sign (8 * m) i.val) * (v i * v ⟨(i.val + 2) % (8 * m), Nat.mod_lt _ (by omega)⟩)))]
  apply finSum_congr
  intro i
  have hi := i.isLt
  rw [neg_add]
  unfold applyPhi
  have hidx1 : (((i.val + 1) % (8 * m)) + 4) % (8 * m) = (((i.val + 4) % (8 * m)) + 1) % (8 * m) := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((i.val + 4) % (8 * m)), Nat.mod_mod, ← Nat.add_mod]
  have hidx2 : (((i.val + 2) % (8 * m)) + 4) % (8 * m) = (((i.val + 4) % (8 * m)) + 2) % (8 * m) := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((i.val + 4) % (8 * m)), Nat.mod_mod, ← Nat.add_mod]
  have hv1 : v ⟨((i.val + 1) % (8 * m) + 4) % (8 * m), Nat.mod_lt _ (by omega)⟩ =
      v ⟨((i.val + 4) % (8 * m) + 1) % (8 * m), Nat.mod_lt _ (by omega)⟩ := by
    congr 1; exact Fin.ext hidx1
  have hv2 : v ⟨((i.val + 2) % (8 * m) + 4) % (8 * m), Nat.mod_lt _ (by omega)⟩ =
      v ⟨((i.val + 4) % (8 * m) + 2) % (8 * m), Nat.mod_lt _ (by omega)⟩ := by
    congr 1; exact Fin.ext hidx2
  rw [hv1, hv2]
  have hrearr : ∀ (a b c x y : K), a * ((b * x) * (c * y)) = (a * b * c) * (x * y) := by
    intro a b c x y
    calc a * ((b * x) * (c * y))
        = a * (b * (x * (c * y))) := by rw [OrdCommRing.mul_assoc b x]
      _ = a * (b * ((c * y) * x)) := by rw [OrdCommRing.mul_comm x (c * y)]
      _ = a * (b * (c * (y * x))) := by rw [OrdCommRing.mul_assoc c y x]
      _ = a * (b * (c * (x * y))) := by rw [OrdCommRing.mul_comm y x]
      _ = (a * b) * (c * (x * y)) := by rw [← OrdCommRing.mul_assoc a b]
      _ = ((a * b) * c) * (x * y) := by rw [← OrdCommRing.mul_assoc (a * b) c]
  rw [hrearr, hrearr]
  congr 1
  · rw [← ofInt_mul, ← ofInt_mul, ← neg_mul, ← ofInt_neg]
    congr 1
    have h1 := phiSign_step1 m hm i.val hi
    have h2 : 2 * step1Sign (8 * m) i.val * phiSign (8 * m) i.val * phiSign (8 * m) ((i.val + 1) % (8 * m)) =
              2 * (step1Sign (8 * m) i.val * phiSign (8 * m) i.val * phiSign (8 * m) ((i.val + 1) % (8 * m))) := by
      rw [Int.mul_assoc 2, Int.mul_assoc 2]
    rw [h2, h1, Int.mul_neg]
  · rw [← ofInt_mul, ← ofInt_mul, ← neg_mul, ← ofInt_neg]
    congr 1
    have h1 := phiSign_step2 m hm i.val hi
    have h2 : 2 * step2Sign (8 * m) i.val * phiSign (8 * m) i.val * phiSign (8 * m) ((i.val + 2) % (8 * m)) =
              2 * (step2Sign (8 * m) i.val * phiSign (8 * m) i.val * phiSign (8 * m) ((i.val + 2) % (8 * m))) := by
      rw [Int.mul_assoc 2, Int.mul_assoc 2]
    rw [h2, h1, Int.mul_neg]

/-! ## Section 5: Root Localization of $f(x) = x^4 - 2x^3 - 6x^2 + 12x - 4$ -/

def fPoly (x : K) : K :=
  x * x * x * x - ofInt K 2 * (x * x * x) - ofInt K 6 * (x * x) + ofInt K 12 * x - ofInt K 4

private theorem add_pair_swap (a b c d : K) : (a + b) + (c + d) = (a + c) + (b + d) := by
  calc (a + b) + (c + d) = a + (b + (c + d)) := OrdCommRing.add_assoc _ _ _
    _ = a + ((c + d) + b) := by rw [OrdCommRing.add_comm b]
    _ = a + (c + (d + b)) := by rw [OrdCommRing.add_assoc c d b]
    _ = (a + c) + (b + d) := by rw [← OrdCommRing.add_assoc a c, OrdCommRing.add_comm d b]

private theorem add5_comb (p4 p3 p2 p1 p0 q4 q3 q2 q1 q0 : K) :
    (p4 + p3 + p2 + p1 + p0) + (q4 + q3 + q2 + q1 + q0) =
    (p4 + q4) + (p3 + q3) + (p2 + q2) + (p1 + q1) + (p0 + q0) := by
  calc (p4 + p3 + p2 + p1 + p0) + (q4 + q3 + q2 + q1 + q0)
      = ((p4 + p3 + p2 + p1) + (q4 + q3 + q2 + q1)) + (p0 + q0) := add_pair_swap _ _ _ _
    _ = (((p4 + p3 + p2) + (q4 + q3 + q2)) + (p1 + q1)) + (p0 + q0) := by rw [add_pair_swap (p4+p3+p2)]
    _ = ((((p4 + p3) + (q4 + q3)) + (p2 + q2)) + (p1 + q1)) + (p0 + q0) := by rw [add_pair_swap (p4+p3)]
    _ = ((p4 + q4) + (p3 + q3) + (p2 + q2) + (p1 + q1)) + (p0 + q0) := by rw [add_pair_swap p4]

private theorem poly4_lincomb (t : K) (a4 a3 a2 a1 a0 b3 b2 b1 b0 c2 c1 c0 d1 d0 e0 : Int) :
    (ofInt K a4 * (t * t * t * t) + ofInt K a3 * (t * t * t) + ofInt K a2 * (t * t) + ofInt K a1 * t + ofInt K a0) -
    (ofInt K b3 * (t * t * t) + ofInt K b2 * (t * t) + ofInt K b1 * t + ofInt K b0) -
    (ofInt K c2 * (t * t) + ofInt K c1 * t + ofInt K c0) +
    (ofInt K d1 * t + ofInt K d0) - ofInt K e0 =
    ofInt K a4 * (t * t * t * t) + ofInt K (a3 - b3) * (t * t * t) +
    ofInt K (a2 - b2 - c2) * (t * t) + ofInt K (a1 - b1 - c1 + d1) * t +
    ofInt K (a0 - b0 - c0 + d0 - e0) := by
  let x4 := t * t * t * t; let x3 := t * t * t; let x2 := t * t
  have hB : -(ofInt K b3 * x3 + ofInt K b2 * x2 + ofInt K b1 * t + ofInt K b0) =
      0 + -(ofInt K b3 * x3) + -(ofInt K b2 * x2) + -(ofInt K b1 * t) + -(ofInt K b0) := by
    rw [OrdCommRing.zero_add]; simp only [neg_add]
  have hC : -(ofInt K c2 * x2 + ofInt K c1 * t + ofInt K c0) =
      0 + 0 + -(ofInt K c2 * x2) + -(ofInt K c1 * t) + -(ofInt K c0) := by
    rw [OrdCommRing.zero_add, OrdCommRing.zero_add]; simp only [neg_add]
  have hD : ofInt K d1 * t + ofInt K d0 = 0 + 0 + 0 + ofInt K d1 * t + ofInt K d0 := by
    simp only [OrdCommRing.zero_add]
  have hE : -(ofInt K e0) = 0 + 0 + 0 + 0 + -(ofInt K e0) := by
    simp only [OrdCommRing.zero_add]
  change (ofInt K a4 * x4 + ofInt K a3 * x3 + ofInt K a2 * x2 + ofInt K a1 * t + ofInt K a0) +
      -(ofInt K b3 * x3 + ofInt K b2 * x2 + ofInt K b1 * t + ofInt K b0) +
      -(ofInt K c2 * x2 + ofInt K c1 * t + ofInt K c0) +
      (ofInt K d1 * t + ofInt K d0) + -(ofInt K e0) =
      ofInt K a4 * x4 + ofInt K (a3 - b3) * x3 + ofInt K (a2 - b2 - c2) * x2 +
      ofInt K (a1 - b1 - c1 + d1) * t + ofInt K (a0 - b0 - c0 + d0 - e0)
  rw [hB, add5_comb, hC, add5_comb, hD, add5_comb, hE, add5_comb]
  simp only [add_zero, Int.sub_eq_add_neg, ofInt_add, ofInt_neg, right_distrib, neg_mul]

private theorem poly4_shift_expand (t : K) (c : Int) :
    let u := t + ofInt K c
    u * u * u * u =
      t * t * t * t + ofInt K (4 * c) * (t * t * t) + ofInt K (6 * c * c) * (t * t) +
      ofInt K (4 * c * c * c) * t + ofInt K (c * c * c * c) ∧
    u * u * u =
      t * t * t + ofInt K (3 * c) * (t * t) + ofInt K (3 * c * c) * t + ofInt K (c * c * c) ∧
    u * u =
      t * t + ofInt K (2 * c) * t + ofInt K (c * c) := by
  have hp2 : (t + ofInt K c) * (t + ofInt K c) =
      t * t + ofInt K (2 * c) * t + ofInt K (c * c) := by
    rw [OrdCommRing.left_distrib, right_distrib, right_distrib]
    have h1 : t * ofInt K c = ofInt K c * t := OrdCommRing.mul_comm _ _
    have h2 : ofInt K c * ofInt K c = ofInt K (c * c) := (ofInt_mul c c).symm
    have h3 : ofInt K c * t + ofInt K c * t = ofInt K (2 * c) * t := by
      rw [← right_distrib, ← ofInt_add]; congr 2; try omega
    rw [h1, h2, ← OrdCommRing.add_assoc, OrdCommRing.add_assoc (t * t), h3]
  have hp3 : (t + ofInt K c) * (t + ofInt K c) * (t + ofInt K c) =
      t * t * t + ofInt K (3 * c) * (t * t) + ofInt K (3 * c * c) * t + ofInt K (c * c * c) := by
    rw [hp2, OrdCommRing.left_distrib]
    repeat rw [right_distrib]
    have c1 : ofInt K (2 * c) * t * t = ofInt K (2 * c) * (t * t) := OrdCommRing.mul_assoc _ _ _
    have c2 : t * t * ofInt K c = ofInt K c * (t * t) := OrdCommRing.mul_comm _ _
    have c4 : ofInt K (2 * c) * t * ofInt K c = ofInt K (2 * c * c) * t := by
      rw [OrdCommRing.mul_comm (ofInt K (2 * c) * t), ← OrdCommRing.mul_assoc, ← ofInt_mul]
      congr 2; rw [Int.mul_comm, Int.mul_assoc]
    have c5 : ofInt K (c * c) * ofInt K c = ofInt K (c * c * c) := (ofInt_mul _ _).symm
    rw [c1, c2, c4, c5]
    have h3a : ofInt K (2 * c) * (t * t) + ofInt K c * (t * t) = ofInt K (3 * c) * (t * t) := by
      rw [← right_distrib, ← ofInt_add]; congr 2; omega
    have h3b : ofInt K (c * c) * t + ofInt K (2 * c * c) * t = ofInt K (3 * c * c) * t := by
      rw [← right_distrib, ← ofInt_add]; congr 2
      rw [Int.mul_assoc 2 c c, Int.mul_assoc 3 c c]
      have h12 : (1 : Int) * (c * c) + 2 * (c * c) = 3 * (c * c) := by rw [← Int.add_mul]; rfl
      rw [Int.one_mul] at h12; exact h12
    let A0 := t * t * t; let A1 := ofInt K (2 * c) * (t * t); let A2 := ofInt K (c * c) * t
    let B1 := ofInt K c * (t * t); let B2 := ofInt K (2 * c * c) * t; let B3 := ofInt K (c * c * c)
    calc (A0 + A1 + A2) + (B1 + B2 + B3)
        = ((A0 + A1 + A2) + (B1 + B2)) + B3 := (OrdCommRing.add_assoc _ _ _).symm
      _ = (A0 + ((A1 + A2) + (B1 + B2))) + B3 := by
          congr 1; rw [OrdCommRing.add_assoc A0 A1 A2, OrdCommRing.add_assoc A0]
      _ = (A0 + ((A1 + B1) + (A2 + B2))) + B3 := by rw [add_pair_swap A1 A2 B1 B2]
      _ = ((A0 + (A1 + B1)) + (A2 + B2)) + B3 := by congr 1; rw [← OrdCommRing.add_assoc A0]
      _ = A0 + ofInt K (3 * c) * (t * t) + ofInt K (3 * c * c) * t + B3 := by rw [h3a, h3b]
  have hp4 : (t + ofInt K c) * (t + ofInt K c) * (t + ofInt K c) * (t + ofInt K c) =
      t * t * t * t + ofInt K (4 * c) * (t * t * t) + ofInt K (6 * c * c) * (t * t) +
      ofInt K (4 * c * c * c) * t + ofInt K (c * c * c * c) := by
    rw [hp3, OrdCommRing.left_distrib]
    repeat rw [right_distrib]
    have d1 : ofInt K (3 * c) * (t * t) * t = ofInt K (3 * c) * (t * t * t) := OrdCommRing.mul_assoc _ _ _
    have d2 : ofInt K (3 * c * c) * t * t = ofInt K (3 * c * c) * (t * t) := OrdCommRing.mul_assoc _ _ _
    have d3 : t * t * t * ofInt K c = ofInt K c * (t * t * t) := OrdCommRing.mul_comm _ _
    have d4 : ofInt K (3 * c) * (t * t) * ofInt K c = ofInt K (3 * c * c) * (t * t) := by
      rw [OrdCommRing.mul_comm (ofInt K (3 * c) * (t * t)), ← OrdCommRing.mul_assoc, ← ofInt_mul]
      congr 2; rw [Int.mul_comm, Int.mul_assoc]
    have d5 : ofInt K (3 * c * c) * t * ofInt K c = ofInt K (3 * c * c * c) * t := by
      rw [OrdCommRing.mul_comm (ofInt K (3 * c * c) * t), ← OrdCommRing.mul_assoc, ← ofInt_mul]
      congr 2; rw [Int.mul_comm]
    have d6 : ofInt K (c * c * c) * ofInt K c = ofInt K (c * c * c * c) := (ofInt_mul _ _).symm
    rw [d1, d2, d3, d4, d5, d6]
    have e1 : ofInt K (3 * c) * (t * t * t) + ofInt K c * (t * t * t) = ofInt K (4 * c) * (t * t * t) := by
      rw [← right_distrib, ← ofInt_add]; congr 2; omega
    have e2 : ofInt K (3 * c * c) * (t * t) + ofInt K (3 * c * c) * (t * t) = ofInt K (6 * c * c) * (t * t) := by
      rw [← right_distrib, ← ofInt_add]; congr 2
      rw [Int.mul_assoc 3 c c, Int.mul_assoc 6 c c, ← Int.add_mul]; rfl
    have e3 : ofInt K (c * c * c) * t + ofInt K (3 * c * c * c) * t = ofInt K (4 * c * c * c) * t := by
      rw [← right_distrib, ← ofInt_add]; congr 2
      rw [Int.mul_assoc 3 c c, Int.mul_assoc 3 (c * c) c, Int.mul_assoc 4 c c, Int.mul_assoc 4 (c * c) c]
      have h13 : (1 : Int) * (c * c * c) + 3 * (c * c * c) = 4 * (c * c * c) := by rw [← Int.add_mul]; rfl
      rw [Int.one_mul] at h13; exact h13
    let t4 := t * t * t * t
    let t3a := ofInt K (3 * c) * (t * t * t); let t3b := ofInt K c * (t * t * t)
    let t2a := ofInt K (3 * c * c) * (t * t); let t2b := ofInt K (3 * c * c) * (t * t)
    let t1a := ofInt K (c * c * c) * t; let t1b := ofInt K (3 * c * c * c) * t
    let t0 := ofInt K (c * c * c * c)
    calc (t4 + t3a + t2a + t1a) + (t3b + t2b + t1b + t0)
        = ((t4 + (t3a + t2a + t1a)) + (t3b + t2b + t1b)) + t0 := by
          rw [← OrdCommRing.add_assoc (t4 + t3a + t2a + t1a),
              OrdCommRing.add_assoc t4 t3a t2a, OrdCommRing.add_assoc t4 (t3a + t2a) t1a]
      _ = (t4 + ((t3a + t2a + t1a) + (t3b + t2b + t1b))) + t0 := by congr 1; rw [OrdCommRing.add_assoc t4]
      _ = (t4 + ((t3a + t3b) + (t2a + t2b) + (t1a + t1b))) + t0 := by
          rw [add_pair_swap (t3a + t2a) t1a (t3b + t2b) t1b, add_pair_swap t3a t2a t3b t2b]
      _ = t4 + ofInt K (4 * c) * (t * t * t) + ofInt K (6 * c * c) * (t * t) +
          ofInt K (4 * c * c * c) * t + t0 := by
          rw [e1, e2, e3]; congr 1; rw [← OrdCommRing.add_assoc t4, ← OrdCommRing.add_assoc t4]
  exact ⟨hp4, hp3, hp2⟩

/-- Exact monotonicity of `fPoly` on `[5/2, ∞)` (stated without division as `5 ≤ 2*x`). -/
theorem fPoly_strictMono {x y : K} (hx : ofInt K 5 ≤ ofInt K 2 * x) (hxy : x < y) :
    fPoly x < fPoly y := by
  -- Scale by 16 > 0: 16 * fPoly z = (2z)^4 - 4(2z)^3 - 24(2z)^2 + 96(2z) - 64
  -- With u = 2z = t + 5, this equals t^4 + 16 t^3 + 66 t^2 + 56 t - 59, strictly increasing for t ≥ 0!
  have h16_pos : (0 : K) < ofInt K 16 := ofInt_pos (by decide)
  apply lt_of_mul_lt_mul_left _ h16_pos
  have h16 : ∀ z : K, ofInt K 16 * fPoly z =
      let t := ofInt K 2 * z - ofInt K 5
      t * t * t * t + ofInt K 16 * (t * t * t) + ofInt K 66 * (t * t) + ofInt K 56 * t - ofInt K 59 := by
    intro z
    let t := ofInt K 2 * z - ofInt K 5
    have hu : ofInt K 2 * z = t + ofInt K 5 := by
      simp only [t, sub_eq_add_neg, OrdCommRing.add_assoc, OrdCommRing.neg_add_cancel, add_zero]
    unfold fPoly
    have hu2 : (ofInt K 2 * z) * (ofInt K 2 * z) = ofInt K 4 * (z * z) := by
      calc (ofInt K 2 * z) * (ofInt K 2 * z)
          = ofInt K 2 * (z * (ofInt K 2 * z)) := OrdCommRing.mul_assoc _ _ _
        _ = ofInt K 2 * ((ofInt K 2 * z) * z) := by rw [OrdCommRing.mul_comm z]
        _ = ofInt K 2 * (ofInt K 2 * (z * z)) := by rw [OrdCommRing.mul_assoc]
        _ = (ofInt K 2 * ofInt K 2) * (z * z) := (OrdCommRing.mul_assoc _ _ _).symm
        _ = ofInt K 4 * (z * z) := by rw [← ofInt_mul]; rfl
    have hu3 : (ofInt K 2 * z) * (ofInt K 2 * z) * (ofInt K 2 * z) = ofInt K 8 * (z * z * z) := by
      rw [hu2]
      calc ofInt K 4 * (z * z) * (ofInt K 2 * z)
          = ofInt K 4 * ((z * z) * (ofInt K 2 * z)) := OrdCommRing.mul_assoc _ _ _
        _ = ofInt K 4 * ((ofInt K 2 * z) * (z * z)) := by rw [OrdCommRing.mul_comm (z * z)]
        _ = ofInt K 4 * (ofInt K 2 * (z * (z * z))) := by rw [OrdCommRing.mul_assoc]
        _ = (ofInt K 4 * ofInt K 2) * (z * z * z) := by
            rw [← OrdCommRing.mul_assoc (ofInt K 4), OrdCommRing.mul_assoc z z z]
        _ = ofInt K 8 * (z * z * z) := by rw [← ofInt_mul]; rfl
    have hu4 : (ofInt K 2 * z) * (ofInt K 2 * z) * (ofInt K 2 * z) * (ofInt K 2 * z) =
        ofInt K 16 * (z * z * z * z) := by
      rw [hu3]
      calc ofInt K 8 * (z * z * z) * (ofInt K 2 * z)
          = ofInt K 8 * ((z * z * z) * (ofInt K 2 * z)) := OrdCommRing.mul_assoc _ _ _
        _ = ofInt K 8 * ((ofInt K 2 * z) * (z * z * z)) := by rw [OrdCommRing.mul_comm (z * z * z)]
        _ = ofInt K 8 * (ofInt K 2 * (z * (z * z * z))) := by rw [OrdCommRing.mul_assoc]
        _ = (ofInt K 8 * ofInt K 2) * (z * z * z * z) := by
            rw [← OrdCommRing.mul_assoc (ofInt K 8), OrdCommRing.mul_comm z (z * z * z)]
        _ = ofInt K 16 * (z * z * z * z) := by rw [← ofInt_mul]; rfl
    have hstep1 : ofInt K 16 * (z * z * z * z - ofInt K 2 * (z * z * z) - ofInt K 6 * (z * z) + ofInt K 12 * z - ofInt K 4) =
        (ofInt K 2 * z) * (ofInt K 2 * z) * (ofInt K 2 * z) * (ofInt K 2 * z) -
        ofInt K 4 * ((ofInt K 2 * z) * (ofInt K 2 * z) * (ofInt K 2 * z)) -
        ofInt K 24 * ((ofInt K 2 * z) * (ofInt K 2 * z)) +
        ofInt K 96 * (ofInt K 2 * z) - ofInt K 64 := by
      rw [hu4, hu3, hu2, mul_sub, OrdCommRing.left_distrib, mul_sub, mul_sub]
      repeat rw [← OrdCommRing.mul_assoc]
      have c1 : ofInt K 16 * ofInt K 2 = ofInt K 4 * ofInt K 8 := by rw [← ofInt_mul, ← ofInt_mul]; rfl
      have c2 : ofInt K 16 * ofInt K 6 = ofInt K 24 * ofInt K 4 := by rw [← ofInt_mul, ← ofInt_mul]; rfl
      have c3 : ofInt K 16 * ofInt K 12 = ofInt K 96 * ofInt K 2 := by rw [← ofInt_mul, ← ofInt_mul]; rfl
      have c4 : ofInt K 16 * ofInt K 4 = ofInt K 64 := by rw [← ofInt_mul]; rfl
      rw [c1, c2, c3, c4]
    conv => lhs; rw [hstep1, hu]
    obtain ⟨hp4, hp3, hp2⟩ := poly4_shift_expand t 5
    conv => lhs; rw [hp4, hp3, hp2]
    have m2 : ∀ a b : Int, ofInt K a * (ofInt K b * (t * t)) = ofInt K (a * b) * (t * t) := by
      intro a b; rw [← OrdCommRing.mul_assoc, ← ofInt_mul]
    have m1 : ∀ a b : Int, ofInt K a * (ofInt K b * t) = ofInt K (a * b) * t := by
      intro a b; rw [← OrdCommRing.mul_assoc, ← ofInt_mul]
    have m0 : ∀ a b : Int, ofInt K a * ofInt K b = ofInt K (a * b) := fun a b => (ofInt_mul a b).symm
    conv => lhs; repeat rw [OrdCommRing.left_distrib]
    conv => lhs; rw [m2 4 (3 * 5), m1 4 (3 * 5 * 5), m0 4 (5 * 5 * 5),
                     m1 24 (2 * 5), m0 24 (5 * 5), m0 96 5]
    have h1t : t * t * t * t = ofInt K 1 * (t * t * t * t) := by rw [ofInt_one, OrdCommRing.one_mul]
    conv => lhs; rw [h1t]
    change (ofInt K 1 * (t * t * t * t) + ofInt K 20 * (t * t * t) + ofInt K 150 * (t * t) +
            ofInt K 500 * t + ofInt K 625) -
           (ofInt K 4 * (t * t * t) + ofInt K 60 * (t * t) + ofInt K 300 * t + ofInt K 500) -
           (ofInt K 24 * (t * t) + ofInt K 240 * t + ofInt K 600) +
           (ofInt K 96 * t + ofInt K 480) - ofInt K 64 = _
    rw [poly4_lincomb t 1 20 150 500 625 4 60 300 500 24 240 600 96 480 64]
    rw [ofInt_one, OrdCommRing.one_mul]
    change t * t * t * t + ofInt K 16 * (t * t * t) + ofInt K 66 * (t * t) + ofInt K 56 * t +
        ofInt K (-59) = _
    rw [ofInt_neg 59]; rfl
  rw [h16 x, h16 y]
  let t1 := ofInt K 2 * x - ofInt K 5
  let t2 := ofInt K 2 * y - ofInt K 5
  have ht1 : (0 : K) ≤ t1 := sub_nonneg_of_le hx
  have ht12 : t1 < t2 := add_lt_add_right (mul_lt_mul_of_pos_left hxy (ofInt_pos (by decide))) (-ofInt K 5)
  have ht2 : (0 : K) < t2 := lt_of_le_of_lt ht1 ht12
  have hsq : t1 * t1 < t2 * t2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt ht12) ht1) (mul_lt_mul_of_pos_right ht12 ht2)
  have hcu : t1 * t1 * t1 < t2 * t2 * t2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt ht12) (mul_nonneg ht1 ht1))
      (mul_lt_mul_of_pos_right hsq ht2)
  have hqu : t1 * t1 * t1 * t1 < t2 * t2 * t2 * t2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt ht12) (mul_nonneg (mul_nonneg ht1 ht1) ht1))
      (mul_lt_mul_of_pos_right hcu ht2)
  apply add_lt_add_right
  exact add_lt_add (add_lt_add (add_lt_add hqu
    (mul_lt_mul_of_pos_left hcu (ofInt_pos (by decide))))
    (mul_lt_mul_of_pos_left hsq (ofInt_pos (by decide))))
    (mul_lt_mul_of_pos_left ht12 (ofInt_pos (by decide)))

/-- Uniqueness of the root of `fPoly` in `[5/2, ∞)`. -/
theorem fPoly_root_unique {r1 r2 : K}
    (hr1 : fPoly r1 = 0) (hge1 : ofInt K 5 ≤ ofInt K 2 * r1)
    (hr2 : fPoly r2 = 0) (hge2 : ofInt K 5 ≤ ofInt K 2 * r2) : r1 = r2 := by
  cases lt_or_ge r1 r2 with
  | inl hlt =>
    have hf := fPoly_strictMono hge1 hlt
    rw [hr1, hr2] at hf; exact False.elim (lt_irrefl 0 hf)
  | inr hge =>
    by_cases heq : r1 = r2
    · exact heq
    · have hf := fPoly_strictMono hge2 (lt_of_le_of_ne hge (Ne.symm heq))
      rw [hr1, hr2] at hf; exact False.elim (lt_irrefl 0 hf)

/-- Tight integer-scaled bracket `27936 < 10000 * r < 27937` for the root `r ≥ 5/2` of `fPoly`. -/
theorem fPoly_root_bracket {r : K} (hroot : fPoly r = 0) (hr : ofInt K 5 ≤ ofInt K 2 * r) :
    ofInt K 27936 < ofInt K 10000 * r ∧ ofInt K 10000 * r < ofInt K 27937 := by
  let F : K → K := fun u =>
    u * u * u * u - ofInt K 20000 * (u * u * u) - ofInt K 600000000 * (u * u) +
    ofInt K 12000000000000 * u - ofInt K 40000000000000000
  have hscale : ∀ z : K, ofInt K (10000 ^ 4) * fPoly z = F (ofInt K 10000 * z) := by
    intro z
    unfold fPoly; dsimp only [F]
    have c2 : ofInt K 10000 * ofInt K 10000 = ofInt K 100000000 := by rw [← ofInt_mul]; rfl
    have c3 : ofInt K 100000000 * ofInt K 10000 = ofInt K 1000000000000 := by rw [← ofInt_mul]; rfl
    have c4 : ofInt K 1000000000000 * ofInt K 10000 = ofInt K (10000 ^ 4) := by rw [← ofInt_mul]; rfl
    have hu2 : (ofInt K 10000 * z) * (ofInt K 10000 * z) = ofInt K 100000000 * (z * z) := by
      calc (ofInt K 10000 * z) * (ofInt K 10000 * z)
          = ofInt K 10000 * (z * (ofInt K 10000 * z)) := OrdCommRing.mul_assoc _ _ _
        _ = ofInt K 10000 * ((ofInt K 10000 * z) * z) := by rw [OrdCommRing.mul_comm z]
        _ = ofInt K 10000 * (ofInt K 10000 * (z * z)) := by rw [OrdCommRing.mul_assoc]
        _ = (ofInt K 10000 * ofInt K 10000) * (z * z) := (OrdCommRing.mul_assoc _ _ _).symm
        _ = ofInt K 100000000 * (z * z) := by rw [c2]
    have hu3 : (ofInt K 10000 * z) * (ofInt K 10000 * z) * (ofInt K 10000 * z) =
        ofInt K 1000000000000 * (z * z * z) := by
      rw [hu2]
      calc ofInt K 100000000 * (z * z) * (ofInt K 10000 * z)
          = ofInt K 100000000 * ((z * z) * (ofInt K 10000 * z)) := OrdCommRing.mul_assoc _ _ _
        _ = ofInt K 100000000 * ((ofInt K 10000 * z) * (z * z)) := by rw [OrdCommRing.mul_comm (z * z)]
        _ = ofInt K 100000000 * (ofInt K 10000 * (z * (z * z))) := by rw [OrdCommRing.mul_assoc]
        _ = (ofInt K 100000000 * ofInt K 10000) * (z * z * z) := by
            rw [← OrdCommRing.mul_assoc (ofInt K 100000000), OrdCommRing.mul_assoc z z z]
        _ = ofInt K 1000000000000 * (z * z * z) := by rw [c3]
    have hu4 : (ofInt K 10000 * z) * (ofInt K 10000 * z) * (ofInt K 10000 * z) * (ofInt K 10000 * z) =
        ofInt K (10000 ^ 4) * (z * z * z * z) := by
      rw [hu3]
      calc ofInt K 1000000000000 * (z * z * z) * (ofInt K 10000 * z)
          = ofInt K 1000000000000 * ((z * z * z) * (ofInt K 10000 * z)) := OrdCommRing.mul_assoc _ _ _
        _ = ofInt K 1000000000000 * ((ofInt K 10000 * z) * (z * z * z)) := by rw [OrdCommRing.mul_comm (z * z * z)]
        _ = ofInt K 1000000000000 * (ofInt K 10000 * (z * (z * z * z))) := by rw [OrdCommRing.mul_assoc]
        _ = (ofInt K 1000000000000 * ofInt K 10000) * (z * z * z * z) := by
            rw [← OrdCommRing.mul_assoc (ofInt K 1000000000000), OrdCommRing.mul_comm z (z * z * z)]
        _ = ofInt K (10000 ^ 4) * (z * z * z * z) := by rw [c4]
    rw [hu4, hu3, hu2, mul_sub, OrdCommRing.left_distrib, mul_sub, mul_sub]
    repeat rw [← OrdCommRing.mul_assoc]
    have k1 : ofInt K (10000 ^ 4) * ofInt K 2 = ofInt K 20000 * ofInt K 1000000000000 := by
      rw [← ofInt_mul, ← ofInt_mul]; rfl
    have k2 : ofInt K (10000 ^ 4) * ofInt K 6 = ofInt K 600000000 * ofInt K 100000000 := by
      rw [← ofInt_mul, ← ofInt_mul]; rfl
    have k3 : ofInt K (10000 ^ 4) * ofInt K 12 = ofInt K 12000000000000 * ofInt K 10000 := by
      rw [← ofInt_mul, ← ofInt_mul]; rfl
    have k4 : ofInt K (10000 ^ 4) * ofInt K 4 = ofInt K 40000000000000000 := by
      rw [← ofInt_mul]; rfl
    rw [k1, k2, k3, k4]
  have hF_r : F (ofInt K 10000 * r) = 0 := by
    have h := hscale r; rw [hroot, mul_zero] at h; exact h.symm
  have hF_int : ∀ n : Int, F (ofInt K n) =
      ofInt K (n * n * n * n - 20000 * (n * n * n) - 600000000 * (n * n) +
               12000000000000 * n - 40000000000000000) := by
    intro n; simp only [F, ofInt_sub, ofInt_add, ofInt_mul]
  have hF_lo : F (ofInt K 27936) < 0 := by
    rw [hF_int, ← ofInt_zero]; exact ofInt_lt_ofInt (by decide)
  have hF_hi : (0 : K) < F (ofInt K 27937) := by
    rw [hF_int, ← ofInt_zero]; exact ofInt_lt_ofInt (by decide)
  have hF_mono : ∀ {u1 u2 : K}, ofInt K 25000 ≤ u1 → u1 < u2 → F u1 < F u2 := by
    intro u1 u2 hu1 hu12
    have hshift : ∀ t : K, F (t + ofInt K 25000) =
        t * t * t * t + ofInt K 80000 * (t * t * t) + ofInt K 1650000000 * (t * t) +
        ofInt K 7000000000000 * t - ofInt K 36875000000000000 := by
      intro t; dsimp only [F]
      obtain ⟨hp4, hp3, hp2⟩ := poly4_shift_expand t 25000
      rw [hp4, hp3, hp2]
      repeat rw [OrdCommRing.left_distrib]
      have m2 : ∀ a b : Int, ofInt K a * (ofInt K b * (t * t)) = ofInt K (a * b) * (t * t) := by
        intro a b; rw [← OrdCommRing.mul_assoc, ← ofInt_mul]
      have m1 : ∀ a b : Int, ofInt K a * (ofInt K b * t) = ofInt K (a * b) * t := by
        intro a b; rw [← OrdCommRing.mul_assoc, ← ofInt_mul]
      have m0 : ∀ a b : Int, ofInt K a * ofInt K b = ofInt K (a * b) := fun a b => (ofInt_mul a b).symm
      rw [m2 20000 (3 * 25000), m1 20000 (3 * 25000 * 25000), m0 20000 (25000 * 25000 * 25000),
          m1 600000000 (2 * 25000), m0 600000000 (25000 * 25000), m0 12000000000000 25000]
      have h1t : t * t * t * t = ofInt K 1 * (t * t * t * t) := by rw [ofInt_one, OrdCommRing.one_mul]
      rw [h1t]
      change (ofInt K 1 * (t * t * t * t) + ofInt K 100000 * (t * t * t) + ofInt K 3750000000 * (t * t) +
              ofInt K 62500000000000 * t + ofInt K 390625000000000000) -
             (ofInt K 20000 * (t * t * t) + ofInt K 1500000000 * (t * t) +
              ofInt K 37500000000000 * t + ofInt K 312500000000000000) -
             (ofInt K 600000000 * (t * t) + ofInt K 30000000000000 * t + ofInt K 375000000000000000) +
             (ofInt K 12000000000000 * t + ofInt K 300000000000000000) - ofInt K 40000000000000000 = _
      rw [poly4_lincomb t 1 100000 3750000000 62500000000000 390625000000000000
               20000 1500000000 37500000000000 312500000000000000
               600000000 30000000000000 375000000000000000
               12000000000000 300000000000000000 40000000000000000]
      rw [ofInt_one, OrdCommRing.one_mul]
      change t * t * t * t + ofInt K 80000 * (t * t * t) + ofInt K 1650000000 * (t * t) +
          ofInt K 7000000000000 * t + ofInt K (-36875000000000000) = _
      rw [ofInt_neg 36875000000000000]; rfl
    let t1 := u1 - ofInt K 25000
    let t2 := u2 - ofInt K 25000
    have ht1 : (0 : K) ≤ t1 := sub_nonneg_of_le hu1
    have ht12 : t1 < t2 := add_lt_add_right hu12 (-ofInt K 25000)
    have ht2 : (0 : K) < t2 := lt_of_le_of_lt ht1 ht12
    have hu1_eq : u1 = t1 + ofInt K 25000 := by
      simp only [t1, sub_eq_add_neg, OrdCommRing.add_assoc, OrdCommRing.neg_add_cancel, add_zero]
    have hu2_eq : u2 = t2 + ofInt K 25000 := by
      simp only [t2, sub_eq_add_neg, OrdCommRing.add_assoc, OrdCommRing.neg_add_cancel, add_zero]
    rw [hu1_eq, hu2_eq, hshift t1, hshift t2]
    have hsq : t1 * t1 < t2 * t2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt ht12) ht1) (mul_lt_mul_of_pos_right ht12 ht2)
    have hcu : t1 * t1 * t1 < t2 * t2 * t2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt ht12) (mul_nonneg ht1 ht1))
        (mul_lt_mul_of_pos_right hsq ht2)
    have hqu : t1 * t1 * t1 * t1 < t2 * t2 * t2 * t2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt ht12) (mul_nonneg (mul_nonneg ht1 ht1) ht1))
        (mul_lt_mul_of_pos_right hcu ht2)
    apply add_lt_add_right
    exact add_lt_add (add_lt_add (add_lt_add hqu
      (mul_lt_mul_of_pos_left hcu (ofInt_pos (by decide))))
      (mul_lt_mul_of_pos_left hsq (ofInt_pos (by decide))))
      (mul_lt_mul_of_pos_left ht12 (ofInt_pos (by decide)))
  have hu_ge : ofInt K 25000 ≤ ofInt K 10000 * r := by
    have h1 := mul_le_mul_of_nonneg_left hr (ofInt_nonneg (a := 5000) (by decide))
    rw [← OrdCommRing.mul_assoc, ← ofInt_mul, ← ofInt_mul] at h1
    exact h1
  constructor
  · cases lt_or_ge (ofInt K 27936) (ofInt K 10000 * r) with
    | inl hlt => exact hlt
    | inr hge =>
      by_cases heq : ofInt K 10000 * r = ofInt K 27936
      · rw [heq] at hF_r; rw [hF_r] at hF_lo; exact False.elim (lt_irrefl 0 hF_lo)
      · have hlt := hF_mono hu_ge (lt_of_le_of_ne hge heq)
        rw [hF_r] at hlt
        exact False.elim (lt_irrefl 0 (lt_trans hlt hF_lo))
  · cases lt_or_ge (ofInt K 10000 * r) (ofInt K 27937) with
    | inl hlt => exact hlt
    | inr hge =>
      by_cases heq : ofInt K 27937 = ofInt K 10000 * r
      · rw [← heq] at hF_r; rw [hF_r] at hF_hi; exact False.elim (lt_irrefl 0 hF_hi)
      · have h27 : ofInt K 25000 ≤ ofInt K 27937 := ofInt_le_ofInt (by decide)
        have hlt := hF_mono h27 (lt_of_le_of_ne hge heq)
        rw [hF_r] at hlt
        exact False.elim (lt_irrefl 0 (lt_trans hF_hi hlt))

theorem fPoly_root_gt_279_100 {r : K} (hroot : fPoly r = 0) (hr : ofInt K 5 ≤ ofInt K 2 * r) :
    ofInt K 279 < ofInt K 100 * r := by
  have h1 := (fPoly_root_bracket hroot hr).1
  have h2 : ofInt K 100 * ofInt K 279 < ofInt K 100 * (ofInt K 100 * r) := by
    rw [← ofInt_mul, ← OrdCommRing.mul_assoc, ← ofInt_mul]
    exact lt_trans (ofInt_lt_ofInt (by decide)) h1
  exact lt_of_mul_lt_mul_left h2 (ofInt_pos (by decide))

/-! ## Section 6: Exact $\mathbb{Z}[r]/(r^4 - 2r^3 - 6r^2 + 12r - 4)$ Arithmetic and Universal All-$m$ KYP Certificate -/

/-- Element `c0 + c1*r + c2*r^2 + c3*r^3` in the quotient ring $\mathbb{Z}[r]/(r^4 - 2r^3 - 6r^2 + 12r - 4)$. -/
structure Zr where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq, Repr

namespace Zr

def zero : Zr := ⟨0, 0, 0, 0⟩
def one : Zr := ⟨1, 0, 0, 0⟩
def ofInt (n : Int) : Zr := ⟨n, 0, 0, 0⟩
def rGen : Zr := ⟨0, 1, 0, 0⟩

def add (a b : Zr) : Zr := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩
def neg (a : Zr) : Zr := ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩
def sub (a b : Zr) : Zr := add a (neg b)
def smul (s : Int) (a : Zr) : Zr := ⟨s * a.c0, s * a.c1, s * a.c2, s * a.c3⟩

/-- Multiply by `r` and reduce using `r^4 = 2r^3 + 6r^2 - 12r + 4`. -/
def mulR (a : Zr) : Zr :=
  ⟨4 * a.c3, a.c0 - 12 * a.c3, a.c1 + 6 * a.c3, a.c2 + 2 * a.c3⟩

/-- Multiplication in $\mathbb{Z}[r]/(r^4 - 2r^3 - 6r^2 + 12r - 4)$ via Horner's rule on `mulR`. -/
def mul (a b : Zr) : Zr :=
  add (smul a.c0 b)
    (mulR (add (smul a.c1 b)
      (mulR (add (smul a.c2 b)
        (mulR (smul a.c3 b))))))

/-- Integer-scaled interval lower bound for `10^12 * eval(a)` when `lo ≤ 10000 * r ≤ hi` (`0 < lo`). -/
def intervalLB10000 (a : Zr) (lo hi : Int) : Int :=
  let t0 := a.c0 * (10000 * 10000 * 10000)
  let t1 := (if 0 ≤ a.c1 then a.c1 * lo else a.c1 * hi) * (10000 * 10000)
  let t2 := (if 0 ≤ a.c2 then a.c2 * (lo * lo) else a.c2 * (hi * hi)) * 10000
  let t3 := if 0 ≤ a.c3 then a.c3 * (lo * lo * lo) else a.c3 * (hi * hi * hi)
  t0 + t1 + t2 + t3

end Zr

/-- Evaluate a `Zr` element at `r : K`. -/
def evalZr (r : K) (a : Zr) : K :=
  ofInt K a.c0 + ofInt K a.c1 * r + ofInt K a.c2 * (r * r) + ofInt K a.c3 * (r * r * r)

theorem evalZr_zero (r : K) : evalZr r Zr.zero = 0 := by
  unfold evalZr Zr.zero
  simp only [ofInt_zero, zero_mul, add_zero]

theorem evalZr_ofInt (r : K) (n : Int) : evalZr r (Zr.ofInt n) = ofInt K n := by
  unfold evalZr Zr.ofInt
  simp only [ofInt_zero, zero_mul, add_zero]

theorem evalZr_rGen (r : K) : evalZr r Zr.rGen = r := by
  unfold evalZr Zr.rGen
  simp only [ofInt_zero, ofInt_one, OrdCommRing.zero_add, OrdCommRing.one_mul, zero_mul, add_zero]

theorem evalZr_add (r : K) (a b : Zr) : evalZr r (Zr.add a b) = evalZr r a + evalZr r b := by
  unfold evalZr Zr.add
  simp only [ofInt_add, right_distrib]
  have h4 : ∀ p0 p1 p2 p3 q0 q1 q2 q3 : K,
      (p0 + q0) + (p1 + q1) + (p2 + q2) + (p3 + q3) =
      (p0 + p1 + p2 + p3) + (q0 + q1 + q2 + q3) := by
    intro p0 p1 p2 p3 q0 q1 q2 q3
    rw [add_pair_swap (p0 + p1 + p2) p3 (q0 + q1 + q2) q3,
        add_pair_swap (p0 + p1) p2 (q0 + q1) q2,
        add_pair_swap p0 p1 q0 q1]
  exact h4 _ _ _ _ _ _ _ _

theorem evalZr_neg (r : K) (a : Zr) : evalZr r (Zr.neg a) = -(evalZr r a) := by
  unfold evalZr Zr.neg
  simp only [ofInt_neg, neg_mul, neg_add]

theorem evalZr_sub (r : K) (a b : Zr) : evalZr r (Zr.sub a b) = evalZr r a - evalZr r b := by
  unfold Zr.sub
  rw [evalZr_add, evalZr_neg, ← sub_eq_add_neg]

theorem evalZr_smul (r : K) (s : Int) (a : Zr) : evalZr r (Zr.smul s a) = ofInt K s * evalZr r a := by
  unfold evalZr Zr.smul
  simp only [ofInt_mul, OrdCommRing.left_distrib, OrdCommRing.mul_assoc]

theorem evalZr_mulR {r : K} (hroot : fPoly r = 0) (a : Zr) :
    evalZr r (Zr.mulR a) = r * evalZr r a := by
  -- From fPoly r = 0, we have r^4 = 2r^3 + 6r^2 - 12r + 4
  have hr4 : r * r * r * r =
      ofInt K 4 + -(ofInt K 12 * r) + ofInt K 6 * (r * r) + ofInt K 2 * (r * r * r) := by
    unfold fPoly at hroot
    have h1 := eq_of_sub_eq_zero hroot
    -- r^4 - 2r^3 - 6r^2 + 12r = 4
    -- Rewrite using add_left/right
    apply eq_of_sub_eq_zero
    have hneg : -(ofInt K 4 + -(ofInt K 12 * r) + ofInt K 6 * (r * r) + ofInt K 2 * (r * r * r)) =
        -ofInt K 2 * (r * r * r) + -ofInt K 6 * (r * r) + ofInt K 12 * r + -ofInt K 4 := by
      simp only [neg_add, neg_neg, neg_mul]
      let t0 := -ofInt K 4; let t1 := ofInt K 12 * r
      let t2 := -(ofInt K 6 * (r * r)); let t3 := -(ofInt K 2 * (r * r * r))
      calc t0 + t1 + t2 + t3
          = t3 + (t0 + t1 + t2) := OrdCommRing.add_comm _ _
        _ = t3 + (t2 + (t0 + t1)) := by rw [OrdCommRing.add_comm (t0 + t1) t2]
        _ = t3 + (t2 + (t1 + t0)) := by rw [OrdCommRing.add_comm t0 t1]
        _ = ((t3 + t2) + t1) + t0 := by rw [← OrdCommRing.add_assoc t3 t2, ← OrdCommRing.add_assoc]
    rw [sub_eq_add_neg, hneg]
    calc r * r * r * r + (-ofInt K 2 * (r * r * r) + -ofInt K 6 * (r * r) + ofInt K 12 * r + -ofInt K 4)
        = (r * r * r * r + -ofInt K 2 * (r * r * r) + -ofInt K 6 * (r * r) + ofInt K 12 * r) + -ofInt K 4 := by
          repeat rw [OrdCommRing.add_assoc]
      _ = r * r * r * r - ofInt K 2 * (r * r * r) - ofInt K 6 * (r * r) + ofInt K 12 * r - ofInt K 4 := by
          simp only [sub_eq_add_neg, neg_mul]
      _ = 0 := hroot
  -- Now expand r * evalZr r a and substitute hr4
  unfold evalZr Zr.mulR
  repeat rw [OrdCommRing.left_distrib]
  have t0 : r * ofInt K a.c0 = ofInt K a.c0 * r := OrdCommRing.mul_comm _ _
  have t1 : r * (ofInt K a.c1 * r) = ofInt K a.c1 * (r * r) := by
    rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm r, OrdCommRing.mul_assoc]
  have t2 : r * (ofInt K a.c2 * (r * r)) = ofInt K a.c2 * (r * r * r) := by
    rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm r, OrdCommRing.mul_assoc, OrdCommRing.mul_assoc]
  have t3 : r * (ofInt K a.c3 * (r * r * r)) = ofInt K a.c3 * (r * r * r * r) := by
    rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm r, OrdCommRing.mul_assoc, OrdCommRing.mul_comm r (r * r * r)]
  rw [t0, t1, t2, t3, hr4]
  repeat rw [OrdCommRing.left_distrib]
  repeat rw [mul_neg]
  have m0 : ofInt K a.c3 * ofInt K 4 = ofInt K (4 * a.c3) := by
    rw [← ofInt_mul, Int.mul_comm]
  have m1 : -(ofInt K a.c3 * (ofInt K 12 * r)) = -(ofInt K (12 * a.c3) * r) := by
    rw [← OrdCommRing.mul_assoc, ← ofInt_mul, Int.mul_comm]
  have m2 : ofInt K a.c3 * (ofInt K 6 * (r * r)) = ofInt K (6 * a.c3) * (r * r) := by
    rw [← OrdCommRing.mul_assoc, ← ofInt_mul, Int.mul_comm]
  have m3 : ofInt K a.c3 * (ofInt K 2 * (r * r * r)) = ofInt K (2 * a.c3) * (r * r * r) := by
    rw [← OrdCommRing.mul_assoc, ← ofInt_mul, Int.mul_comm]
  rw [m0, m1, m2, m3]
  simp only [Int.sub_eq_add_neg, ofInt_add, ofInt_neg, right_distrib, neg_mul]
  let p0 := ofInt K (4 * a.c3)
  let p1 := ofInt K a.c0 * r; let q1 := -(ofInt K (12 * a.c3) * r)
  let p2 := ofInt K a.c1 * (r * r); let q2 := ofInt K (6 * a.c3) * (r * r)
  let p3 := ofInt K a.c2 * (r * r * r); let q3 := ofInt K (2 * a.c3) * (r * r * r)
  have hcomb : p0 + (p1 + q1) + (p2 + q2) + (p3 + q3) =
      (p1 + p2 + p3) + (p0 + q1 + q2 + q3) := by
    have h0 : p1 + p2 + p3 = 0 + p1 + p2 + p3 := by rw [OrdCommRing.zero_add]
    rw [h0, add_pair_swap (0 + p1 + p2) p3 (p0 + q1 + q2) q3,
        add_pair_swap (0 + p1) p2 (p0 + q1) q2,
        add_pair_swap 0 p1 p0 q1, OrdCommRing.zero_add]
  exact hcomb

theorem evalZr_mul {r : K} (hroot : fPoly r = 0) (a b : Zr) :
    evalZr r (Zr.mul a b) = evalZr r a * evalZr r b := by
  unfold Zr.mul
  rw [evalZr_add, evalZr_smul, evalZr_mulR hroot, evalZr_add, evalZr_smul,
      evalZr_mulR hroot, evalZr_add, evalZr_smul, evalZr_mulR hroot, evalZr_smul]
  let B := evalZr r b
  change ofInt K a.c0 * B + r * (ofInt K a.c1 * B + r * (ofInt K a.c2 * B + r * (ofInt K a.c3 * B))) =
    (ofInt K a.c0 + ofInt K a.c1 * r + ofInt K a.c2 * (r * r) + ofInt K a.c3 * (r * r * r)) * B
  repeat rw [OrdCommRing.left_distrib]
  repeat rw [right_distrib]
  have h1 : r * (ofInt K a.c1 * B) = ofInt K a.c1 * r * B := by
    rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm r]
  have h2 : r * (r * (ofInt K a.c2 * B)) = ofInt K a.c2 * (r * r) * B := by
    calc r * (r * (ofInt K a.c2 * B))
        = (r * r) * (ofInt K a.c2 * B) := (OrdCommRing.mul_assoc _ _ _).symm
      _ = ((r * r) * ofInt K a.c2) * B := (OrdCommRing.mul_assoc _ _ _).symm
      _ = (ofInt K a.c2 * (r * r)) * B := by rw [OrdCommRing.mul_comm (r * r)]
  have h3 : r * (r * (r * (ofInt K a.c3 * B))) = ofInt K a.c3 * (r * r * r) * B := by
    calc r * (r * (r * (ofInt K a.c3 * B)))
        = r * ((r * r) * (ofInt K a.c3 * B)) := by congr 1; exact (OrdCommRing.mul_assoc r r _).symm
      _ = (r * (r * r)) * (ofInt K a.c3 * B) := (OrdCommRing.mul_assoc _ _ _).symm
      _ = ((r * r * r) * ofInt K a.c3) * B := by
          rw [← OrdCommRing.mul_assoc r r r, ← OrdCommRing.mul_assoc]
      _ = (ofInt K a.c3 * (r * r * r)) * B := by rw [OrdCommRing.mul_comm (r * r * r)]
  rw [h1, h2, h3]
  repeat rw [OrdCommRing.add_assoc]

/-- Interval positivity lemma: if `27936 < 10000 * r < 27937` and `intervalLB10000 a 27936 27937 > 0`,
    then `evalZr r a > 0`. -/
theorem evalZr_pos_of_intervalLB {r : K}
    (hlo : ofInt K 27936 < ofInt K 10000 * r) (hhi : ofInt K 10000 * r < ofInt K 27937)
    (a : Zr) (hlb : (0 : Int) < Zr.intervalLB10000 a 27936 27937) : (0 : K) < evalZr r a := by
  let u := ofInt K 10000 * r
  have h10000_pos : (0 : K) < ofInt K 10000 := ofInt_pos (by decide)
  have hscale_pos : (0 : K) < ofInt K (10000 * 10000 * 10000) := ofInt_pos (by decide)
  have hu_pos : (0 : K) < u := lt_trans (ofInt_pos (by decide)) hlo
  have hlo_pos : (0 : K) < ofInt K 27936 := ofInt_pos (by decide)
  have hhi_pos : (0 : K) < ofInt K 27937 := ofInt_pos (by decide)
  -- Power bounds on u:
  have hu2_lo : ofInt K (27936 * 27936) < u * u := by
    rw [ofInt_mul]
    exact lt_trans (mul_lt_mul_of_pos_right hlo hlo_pos) (mul_lt_mul_of_pos_left hlo hu_pos)
  have hu2_hi : u * u < ofInt K (27937 * 27937) := by
    rw [ofInt_mul]
    exact lt_trans (mul_lt_mul_of_pos_right hhi hu_pos) (mul_lt_mul_of_pos_left hhi hhi_pos)
  have hu3_lo : ofInt K (27936 * 27936 * 27936) < u * u * u := by
    rw [ofInt_mul]
    exact lt_trans (mul_lt_mul_of_pos_right hu2_lo hlo_pos)
      (mul_lt_mul_of_pos_left hlo (OrdCommRing.mul_pos hu_pos hu_pos))
  have hu3_hi : u * u * u < ofInt K (27937 * 27937 * 27937) := by
    rw [ofInt_mul]
    exact lt_trans (mul_lt_mul_of_pos_right hu2_hi hu_pos)
      (mul_lt_mul_of_pos_left hhi (ofInt_pos (by decide)))
  -- Bound each term `ofInt c * power` from below:
  have hterm : ∀ (c l h : Int) (x : K),
      ofInt K l ≤ x → x ≤ ofInt K h →
      ofInt K (if 0 ≤ c then c * l else c * h) ≤ ofInt K c * x := by
    intro c l h x hl hh
    by_cases hc : 0 ≤ c
    · simp only [hc, ite_true, ofInt_mul]
      exact mul_le_mul_of_nonneg_left hl (ofInt_nonneg hc)
    · simp only [hc, ite_false, ofInt_mul]
      have hnegc : 0 ≤ -c := by omega
      have h1 := mul_le_mul_of_nonneg_left hh (ofInt_nonneg hnegc)
      rw [ofInt_neg, neg_mul, neg_mul] at h1
      have h2 := neg_le_neg h1
      rw [neg_neg, neg_neg] at h2
      exact h2
  have hb1 : ofInt K ((if 0 ≤ a.c1 then a.c1 * 27936 else a.c1 * 27937) * (10000 * 10000)) ≤
      ofInt K (10000 * 10000) * (ofInt K a.c1 * u) := by
    rw [ofInt_mul, OrdCommRing.mul_comm _ (ofInt K (10000 * 10000))]
    exact mul_le_mul_of_nonneg_left (hterm a.c1 27936 27937 u (le_of_lt hlo) (le_of_lt hhi))
      (ofInt_nonneg (by decide))
  have hb2 : ofInt K ((if 0 ≤ a.c2 then a.c2 * (27936 * 27936) else a.c2 * (27937 * 27937)) * 10000) ≤
      ofInt K 10000 * (ofInt K a.c2 * (u * u)) := by
    rw [ofInt_mul, OrdCommRing.mul_comm _ (ofInt K 10000)]
    exact mul_le_mul_of_nonneg_left (hterm a.c2 (27936 * 27936) (27937 * 27937) (u * u)
      (le_of_lt hu2_lo) (le_of_lt hu2_hi)) (ofInt_nonneg (by decide))
  have hb3 : ofInt K (if 0 ≤ a.c3 then a.c3 * (27936 * 27936 * 27936) else a.c3 * (27937 * 27937 * 27937)) ≤
      ofInt K a.c3 * (u * u * u) :=
    hterm a.c3 (27936 * 27936 * 27936) (27937 * 27937 * 27937) (u * u * u)
      (le_of_lt hu3_lo) (le_of_lt hu3_hi)
  -- Compare 10^12 * evalZr r a with intervalLB10000:
  have hscaled : ofInt K (10000 * 10000 * 10000) * evalZr r a =
      ofInt K (a.c0 * (10000 * 10000 * 10000)) +
      ofInt K (10000 * 10000) * (ofInt K a.c1 * u) +
      ofInt K 10000 * (ofInt K a.c2 * (u * u)) +
      ofInt K a.c3 * (u * u * u) := by
    unfold evalZr
    repeat rw [OrdCommRing.left_distrib]
    have ht0 : ofInt K (10000 * 10000 * 10000) * ofInt K a.c0 =
        ofInt K (a.c0 * (10000 * 10000 * 10000)) := by
      rw [← ofInt_mul, Int.mul_comm]
    have ht1 : ofInt K (10000 * 10000 * 10000) * (ofInt K a.c1 * r) =
        ofInt K (10000 * 10000) * (ofInt K a.c1 * u) := by
      dsimp only [u]
      calc ofInt K (10000 * 10000 * 10000) * (ofInt K a.c1 * r)
          = (ofInt K (10000 * 10000) * ofInt K 10000) * (ofInt K a.c1 * r) := by rw [ofInt_mul]
        _ = ofInt K (10000 * 10000) * (ofInt K 10000 * (ofInt K a.c1 * r)) := OrdCommRing.mul_assoc _ _ _
        _ = ofInt K (10000 * 10000) * (ofInt K a.c1 * (ofInt K 10000 * r)) := by
            rw [← OrdCommRing.mul_assoc (ofInt K 10000), OrdCommRing.mul_comm (ofInt K 10000), OrdCommRing.mul_assoc]
    have hu2 : u * u = ofInt K (10000 * 10000) * (r * r) := by
      dsimp only [u]
      rw [ofInt_mul]
      calc (ofInt K 10000 * r) * (ofInt K 10000 * r)
          = ofInt K 10000 * (r * (ofInt K 10000 * r)) := OrdCommRing.mul_assoc _ _ _
        _ = ofInt K 10000 * ((ofInt K 10000 * r) * r) := by rw [OrdCommRing.mul_comm r]
        _ = ofInt K 10000 * (ofInt K 10000 * (r * r)) := by rw [OrdCommRing.mul_assoc]
        _ = (ofInt K 10000 * ofInt K 10000) * (r * r) := (OrdCommRing.mul_assoc _ _ _).symm
    have ht2 : ofInt K (10000 * 10000 * 10000) * (ofInt K a.c2 * (r * r)) =
        ofInt K 10000 * (ofInt K a.c2 * (u * u)) := by
      rw [hu2]
      calc ofInt K (10000 * 10000 * 10000) * (ofInt K a.c2 * (r * r))
          = (ofInt K 10000 * ofInt K (10000 * 10000)) * (ofInt K a.c2 * (r * r)) := by
            rw [← ofInt_mul, Int.mul_comm]
        _ = ofInt K 10000 * (ofInt K (10000 * 10000) * (ofInt K a.c2 * (r * r))) := OrdCommRing.mul_assoc _ _ _
        _ = ofInt K 10000 * (ofInt K a.c2 * (ofInt K (10000 * 10000) * (r * r))) := by
            rw [← OrdCommRing.mul_assoc (ofInt K (10000 * 10000)),
                OrdCommRing.mul_comm (ofInt K (10000 * 10000)), OrdCommRing.mul_assoc]
    have ht3 : ofInt K (10000 * 10000 * 10000) * (ofInt K a.c3 * (r * r * r)) =
        ofInt K a.c3 * (u * u * u) := by
      have hu3 : u * u * u = ofInt K (10000 * 10000 * 10000) * (r * r * r) := by
        rw [hu2]; dsimp only [u]
        calc ofInt K (10000 * 10000) * (r * r) * (ofInt K 10000 * r)
            = ofInt K (10000 * 10000) * ((r * r) * (ofInt K 10000 * r)) := OrdCommRing.mul_assoc _ _ _
          _ = ofInt K (10000 * 10000) * ((ofInt K 10000 * r) * (r * r)) := by rw [OrdCommRing.mul_comm (r * r)]
          _ = ofInt K (10000 * 10000) * (ofInt K 10000 * (r * (r * r))) := by rw [OrdCommRing.mul_assoc]
          _ = (ofInt K (10000 * 10000) * ofInt K 10000) * (r * r * r) := by
              rw [← OrdCommRing.mul_assoc (ofInt K (10000 * 10000)), OrdCommRing.mul_assoc r r r]
          _ = ofInt K (10000 * 10000 * 10000) * (r * r * r) := by rw [← ofInt_mul]
      rw [hu3, ← OrdCommRing.mul_assoc, OrdCommRing.mul_comm (ofInt K (10000 * 10000 * 10000)), OrdCommRing.mul_assoc]
    rw [ht0, ht1, ht2, ht3]
  have hge : ofInt K (Zr.intervalLB10000 a 27936 27937) ≤ ofInt K (10000 * 10000 * 10000) * evalZr r a := by
    rw [hscaled]
    unfold Zr.intervalLB10000
    simp only [ofInt_add]
    exact add_le_add (add_le_add (add_le_add (OrdCommRing.le_refl _) hb1) hb2) hb3
  have hpos : (0 : K) < ofInt K (10000 * 10000 * 10000) * evalZr r a :=
    lt_of_lt_of_le (ofInt_pos hlb) hge
  rw [← mul_zero (ofInt K (10000 * 10000 * 10000))] at hpos
  exact lt_of_mul_lt_mul_left hpos hscale_pos

/-! ### Exact $10 \times 10$ KYP Certificate Data -/

def kypM : Int := 1310442487475617200
def kypM5 : Int := 262088497495123440

def kypQ5 (a b : Fin 2) : Zr :=
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨-9, 24, 2, -3⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨-5, 0, 0, 0⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨-5, 0, 0, 0⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨-90, 70, 15, -10⟩

/-- The main part `W5_main` of `5 * W` (representing `5 * (rI - B0)` and `-5 * B1`). -/
def kypW5Main (i j : Fin 10) : Zr :=
  if i.val < 8 ∧ j.val < 8 then
    if i.val = j.val then Zr.smul 5 Zr.rGen
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then Zr.ofInt (-5)
    else if i.val + 2 = j.val then Zr.ofInt (-5 * pat8 i.val)
    else if j.val + 2 = i.val then Zr.ofInt (-5 * pat8 j.val)
    else Zr.zero
  else if (i.val = 6 ∧ j.val = 8) ∨ (i.val = 8 ∧ j.val = 6) then Zr.ofInt (-5)
  else if (i.val = 7 ∧ j.val = 8) ∨ (i.val = 8 ∧ j.val = 7) then Zr.ofInt (-5)
  else if (i.val = 7 ∧ j.val = 9) ∨ (i.val = 9 ∧ j.val = 7) then Zr.ofInt 5
  else Zr.zero

/-- The telescoping part `W5_tel` of `5 * W` (representing `-Q5` on `{0,1}` and `+Q5` on `{8,9}`). -/
def kypW5Tel (i j : Fin 10) : Zr :=
  if hi : i.val < 2 then
    if hj : j.val < 2 then Zr.neg (kypQ5 ⟨i.val, hi⟩ ⟨j.val, hj⟩) else Zr.zero
  else if hi8 : 8 ≤ i.val then
    if hj8 : 8 ≤ j.val then kypQ5 ⟨i.val - 8, by omega⟩ ⟨j.val - 8, by omega⟩ else Zr.zero
  else Zr.zero

def kypW5 (i j : Fin 10) : Zr := Zr.add (kypW5Main i j) (kypW5Tel i j)

def kypS : Fin 9 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 15
  | ⟨4, _⟩ => 20
  | ⟨5, _⟩ => 205
  | ⟨6, _⟩ => 1121
  | ⟨7, _⟩ => 2876
  | ⟨8, _⟩ => 1

def kypMult : Fin 9 → Int
  | ⟨0, _⟩ => 262088497495123440
  | ⟨1, _⟩ => 81902655467226075
  | ⟨2, _⟩ => 327610621868904300
  | ⟨3, _⟩ => 17472566499674896
  | ⟨4, _⟩ => 1092035406229681
  | ⟨5, _⟩ => 7795612656012
  | ⟨6, _⟩ => 5086896240
  | ⟨7, _⟩ => 141330075
  | ⟨8, _⟩ => 91129519295940

def kypP : Fin 9 → Zr
  | ⟨0, _⟩ => ⟨9, -19, -2, 3⟩
  | ⟨1, _⟩ => ⟨18, -13, -3, 2⟩
  | ⟨2, _⟩ => ⟨-64, 46, 12, -7⟩
  | ⟨3, _⟩ => ⟨187, -415, -43, 60⟩
  | ⟨4, _⟩ => ⟨-10, 8, 2, -1⟩
  | ⟨5, _⟩ => ⟨30, -32, -6, 5⟩
  | ⟨6, _⟩ => ⟨-327, 293, 76, -33⟩
  | ⟨7, _⟩ => ⟨-350, 1285, 614, -299⟩
  | ⟨8, _⟩ => ⟨-4344, 5994, -648, -183⟩

def kypKer : Fin 10 → Zr
  | ⟨0, _⟩ => ⟨17, -13, -3, 2⟩
  | ⟨1, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨2, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨3, _⟩ => ⟨17, -13, -3, 2⟩
  | ⟨4, _⟩ => ⟨35, -27, -6, 4⟩
  | ⟨5, _⟩ => ⟨-29, 20, 5, -3⟩
  | ⟨6, _⟩ => ⟨-29, 20, 5, -3⟩
  | ⟨7, _⟩ => ⟨35, -27, -6, 4⟩
  | ⟨8, _⟩ => ⟨17, -13, -3, 2⟩
  | ⟨9, _⟩ => ⟨1, 0, 0, 0⟩

def kypU : Fin 9 → Fin 10 → Zr
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨-17, 13, 3, -2⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨4, 0, 0, 0⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨4, -10, 0, 1⟩
  | ⟨1, _⟩, ⟨3, _⟩ => ⟨4, -10, 0, 1⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨2, _⟩, ⟨3, _⟩ => ⟨209, -464, -48, 67⟩
  | ⟨2, _⟩, ⟨4, _⟩ => ⟨-78, 173, 18, -25⟩
  | ⟨3, _⟩, ⟨3, _⟩ => ⟨15, 0, 0, 0⟩
  | ⟨3, _⟩, ⟨4, _⟩ => ⟨-50, 30, 10, -5⟩
  | ⟨3, _⟩, ⟨5, _⟩ => ⟨-51, 41, 8, -7⟩
  | ⟨4, _⟩, ⟨4, _⟩ => ⟨20, 0, 0, 0⟩
  | ⟨4, _⟩, ⟨5, _⟩ => ⟨86, -116, -18, 17⟩
  | ⟨4, _⟩, ⟨6, _⟩ => ⟨-42, 72, 6, -9⟩
  | ⟨5, _⟩, ⟨5, _⟩ => ⟨205, 0, 0, 0⟩
  | ⟨5, _⟩, ⟨6, _⟩ => ⟨-139, -14, 14, -5⟩
  | ⟨5, _⟩, ⟨7, _⟩ => ⟨154, -224, -22, 43⟩
  | ⟨6, _⟩, ⟨6, _⟩ => ⟨1121, 0, 0, 0⟩
  | ⟨6, _⟩, ⟨7, _⟩ => ⟨1138, -1840, 220, 101⟩
  | ⟨6, _⟩, ⟨8, _⟩ => ⟨3391, -4811, -363, 562⟩
  | ⟨7, _⟩, ⟨7, _⟩ => ⟨2876, 0, 0, 0⟩
  | ⟨7, _⟩, ⟨8, _⟩ => ⟨-8720, 3714, 1464, -705⟩
  | ⟨7, _⟩, ⟨9, _⟩ => ⟨14832, -9494, -2316, 1463⟩
  | ⟨8, _⟩, ⟨8, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨8, _⟩, ⟨9, _⟩ => ⟨-17, 13, 3, -2⟩
  | _, _ => ⟨0, 0, 0, 0⟩

def zrFinSum : (n : Nat) → (Fin n → Zr) → Zr
  | 0, _ => Zr.zero
  | n + 1, f => Zr.add (zrFinSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

theorem evalZr_zrFinSum (r : K) {n : Nat} (f : Fin n → Zr) :
    evalZr r (zrFinSum n f) = finSum n (fun i => evalZr r (f i)) := by
  induction n with
  | zero => exact evalZr_zero r
  | succ n ih =>
    simp only [zrFinSum, finSum]
    rw [evalZr_add, ih]

/-- Kernel-checked $10 \times 10$ pure-integer $LDL^T$ identity in $\mathbb{Z}[r]/(f(r))$ (zero `native_decide`). -/
theorem kyp_ldlt_exact : ∀ (i j : Fin 10),
    Zr.smul kypM5 (kypW5 i j) =
      zrFinSum 9 (fun k => Zr.smul (kypMult k) (Zr.mul (kypP k) (Zr.mul (kypU k i) (kypU k j)))) := by
  decide

theorem kyp_u_upper : ∀ (k : Fin 9) (i : Fin 10), i.val < k.val → kypU k i = Zr.zero := by
  decide

theorem kyp_u_diag : ∀ (k : Fin 9), kypU k ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩ = Zr.ofInt (kypS k) := by
  decide

theorem kyp_s_pos : ∀ (k : Fin 9), (0 : Int) < kypS k := by
  decide

theorem kyp_mult_pos : ∀ (k : Fin 9), (0 : Int) < kypMult k := by
  decide

theorem kyp_p_interval_pos : ∀ (k : Fin 9), (0 : Int) < Zr.intervalLB10000 (kypP k) 27936 27937 := by
  decide

theorem kyp_ker_null : ∀ (k : Fin 9),
    zrFinSum 10 (fun i => Zr.mul (kypU k i) (kypKer i)) = Zr.zero := by
  decide

theorem kyp_ker_1 : kypKer ⟨1, by decide⟩ = Zr.ofInt 1 := rfl
theorem kyp_ker_9 : kypKer ⟨9, by decide⟩ = Zr.ofInt 1 := rfl
theorem kypM_eq_5_mul : kypM = kypM5 * 5 := rfl

/-- Evaluate a `Zr`-valued $10 \times 10$ quadratic form on `y : Fin 10 → K`. -/
def quad10 (r : K) (M : Fin 10 → Fin 10 → Zr) (y : Fin 10 → K) : K :=
  finSum 10 (fun i => finSum 10 (fun j => evalZr r (M i j) * (y i * y j)))

/-- Exact SOS identity on a single $10$-coordinate block:
    `kypM5 * y^T W5 y = ∑_{k=0}^8 (kypMult k * eval(kypP k)) * (∑_i eval(kypU k i) * y i)^2`. -/
theorem kyp_block_sos_eq {r : K} (hroot : fPoly r = 0) (y : Fin 10 → K) :
    ofInt K kypM5 * quad10 r kypW5 y =
      finSum 9 (fun k =>
        (ofInt K (kypMult k) * evalZr r (kypP k)) *
        (finSum 10 (fun i => evalZr r (kypU k i) * y i) *
         finSum 10 (fun i => evalZr r (kypU k i) * y i))) := by
  unfold quad10
  rw [← finSum_mul_left]
  have h1 : ∀ i : Fin 10,
      ofInt K kypM5 * finSum 10 (fun j => evalZr r (kypW5 i j) * (y i * y j)) =
      finSum 10 (fun j => finSum 9 (fun k =>
        (ofInt K (kypMult k) * evalZr r (kypP k)) *
        ((evalZr r (kypU k i) * y i) * (evalZr r (kypU k j) * y j)))) := by
    intro i
    rw [← finSum_mul_left]
    apply finSum_congr; intro j
    rw [← OrdCommRing.mul_assoc, ← evalZr_smul, kyp_ldlt_exact i j, evalZr_zrFinSum, ← finSum_mul_right]
    apply finSum_congr; intro k
    rw [evalZr_smul, evalZr_mul hroot, evalZr_mul hroot, ← OrdCommRing.mul_assoc (ofInt K (kypMult k))]
    let c := ofInt K (kypMult k) * evalZr r (kypP k)
    let ui := evalZr r (kypU k i); let uj := evalZr r (kypU k j)
    calc c * (ui * uj) * (y i * y j)
        = c * ((ui * uj) * (y i * y j)) := OrdCommRing.mul_assoc _ _ _
      _ = c * ((ui * y i) * (uj * y j)) := by
          congr 1
          calc (ui * uj) * (y i * y j)
              = ui * (uj * (y i * y j)) := OrdCommRing.mul_assoc _ _ _
            _ = ui * ((y i * y j) * uj) := by rw [OrdCommRing.mul_comm uj]
            _ = ui * (y i * (y j * uj)) := by rw [OrdCommRing.mul_assoc (y i)]
            _ = (ui * y i) * (uj * y j) := by rw [← OrdCommRing.mul_assoc ui, OrdCommRing.mul_comm (y j) uj]
  rw [finSum_congr h1]
  have hswap1 : finSum 10 (fun i => finSum 10 (fun j => finSum 9 (fun k =>
        (ofInt K (kypMult k) * evalZr r (kypP k)) *
        ((evalZr r (kypU k i) * y i) * (evalZr r (kypU k j) * y j))))) =
      finSum 9 (fun k => finSum 10 (fun i => finSum 10 (fun j =>
        (ofInt K (kypMult k) * evalZr r (kypP k)) *
        ((evalZr r (kypU k i) * y i) * (evalZr r (kypU k j) * y j))))) := by
    have hinner : ∀ i : Fin 10,
        finSum 10 (fun j => finSum 9 (fun k =>
          (ofInt K (kypMult k) * evalZr r (kypP k)) *
          ((evalZr r (kypU k i) * y i) * (evalZr r (kypU k j) * y j)))) =
        finSum 9 (fun k => finSum 10 (fun j =>
          (ofInt K (kypMult k) * evalZr r (kypP k)) *
          ((evalZr r (kypU k i) * y i) * (evalZr r (kypU k j) * y j)))) := fun i => finSum_comm _
    rw [finSum_congr hinner]
    exact finSum_comm _
  rw [hswap1]
  apply finSum_congr; intro k
  have hfac : ∀ i : Fin 10,
      finSum 10 (fun j =>
        (ofInt K (kypMult k) * evalZr r (kypP k)) *
        ((evalZr r (kypU k i) * y i) * (evalZr r (kypU k j) * y j))) =
      (ofInt K (kypMult k) * evalZr r (kypP k)) *
      ((evalZr r (kypU k i) * y i) * finSum 10 (fun j => evalZr r (kypU k j) * y j)) := by
    intro i
    rw [finSum_mul_left, finSum_mul_left]
  rw [finSum_congr hfac, finSum_mul_left, finSum_mul_right]

/-- Kernel characterization: if all 9 linear forms vanish on `y`, then `y_j = eval(kypKer j) * y_9`
    for all `j : Fin 10` (and in particular `y_1 = y_9`). -/
theorem kyp_ker_characterization {r : K} (hroot : fPoly r = 0) (y : Fin 10 → K)
    (hnull : ∀ k : Fin 9, finSum 10 (fun i => evalZr r (kypU k i) * y i) = 0) :
    ∀ j : Fin 10, y j = evalZr r (kypKer j) * y ⟨9, by decide⟩ := by
  let z : Fin 10 → K := fun j => y j - evalZr r (kypKer j) * y ⟨9, by decide⟩
  have hz9 : z ⟨9, by decide⟩ = 0 := by
    dsimp only [z]
    rw [kyp_ker_9, evalZr_ofInt, ofInt_one, OrdCommRing.one_mul, sub_self]
  have hz_null : ∀ k : Fin 9, finSum 10 (fun i => evalZr r (kypU k i) * z i) = 0 := by
    intro k
    have hpt : ∀ i : Fin 10,
        evalZr r (kypU k i) * z i =
        evalZr r (kypU k i) * y i - evalZr r (Zr.mul (kypU k i) (kypKer i)) * y ⟨9, by decide⟩ := by
      intro i
      dsimp only [z]
      rw [mul_sub, evalZr_mul hroot, OrdCommRing.mul_assoc]
    rw [finSum_congr hpt, finSum_sub, hnull k, finSum_mul_right, ← evalZr_zrFinSum,
        kyp_ker_null k, evalZr_zero, zero_mul, sub_self]
  -- Strong downward induction: ∀ n, ∀ j : Fin 10, 9 - j.val ≤ n → z j = 0
  have hz_zero : ∀ n : Nat, ∀ j : Fin 10, 9 - j.val ≤ n → z j = 0 := by
    intro n
    induction n with
    | zero =>
      intro j hj
      have hjv : j.val = 9 := by omega
      have hj9 : j = ⟨9, by decide⟩ := Fin.ext hjv
      rw [hj9]; exact hz9
    | succ n ih =>
      intro j hj
      by_cases hle : 9 - j.val ≤ n
      · exact ih j hle
      · have hjval : j.val = 8 - n := by omega
        have hnlt : 8 - n < 9 := by omega
        let k : Fin 9 := ⟨8 - n, hnlt⟩
        have hk := hz_null k
        have hsingle : finSum 10 (fun i => evalZr r (kypU k i) * z i) =
            evalZr r (kypU k ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩) *
            z ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩ := by
          apply finSum_single ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩
          intro i hne
          by_cases hlt : i.val < k.val
          · rw [kyp_u_upper k i hlt, evalZr_zero, zero_mul]
          · have hnv : i.val ≠ k.val := fun h => hne (Fin.ext h)
            have hzi : z i = 0 := ih i (by dsimp only [k] at *; omega)
            rw [hzi, mul_zero]
        rw [hsingle, kyp_u_diag k, evalZr_ofInt] at hk
        have hzk := mul_eq_zero_of_pos_left (ofInt_pos (kyp_s_pos k)) hk
        have heq : j = ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩ := Fin.ext (by dsimp only [k]; omega)
        rw [heq]; exact hzk
  intro j
  exact eq_of_sub_eq_zero (hz_zero 9 j (by omega))

/-! ### Block-Telescoping Identity for Arbitrary $m \ge 1$ -/

/-- Exact indicator matrix of the 16 intra/inter-block edges in one 8-vertex cell. -/
def edgeMat10 (i j : Fin 10) : Int :=
  finSum 8 (fun k =>
    (if i.val = k.val ∧ j.val = k.val + 1 then 1 else 0) +
    (if i.val = k.val + 1 ∧ j.val = k.val then 1 else 0) +
    (if i.val = k.val ∧ j.val = k.val + 2 then pat8 k.val else 0) +
    (if i.val = k.val + 2 ∧ j.val = k.val then pat8 k.val else 0))

/-- Diagonal part of `kypW5Main`: `5*r` on coordinates `0..7`, `0` elsewhere. -/
def kypW5Diag (i j : Fin 10) : Zr :=
  if i = j ∧ i.val < 8 then Zr.smul 5 Zr.rGen else Zr.zero

theorem kypW5Main_decomp : ∀ (i j : Fin 10),
    kypW5Main i j = Zr.add (kypW5Diag i j) (Zr.ofInt (-5 * edgeMat10 i j)) := by
  decide

theorem quad10_add (r : K) (M N : Fin 10 → Fin 10 → Zr) (y : Fin 10 → K) :
    quad10 r (fun i j => Zr.add (M i j) (N i j)) y = quad10 r M y + quad10 r N y := by
  unfold quad10
  have h1 : ∀ i : Fin 10,
      finSum 10 (fun j => evalZr r (Zr.add (M i j) (N i j)) * (y i * y j)) =
      finSum 10 (fun j => evalZr r (M i j) * (y i * y j)) +
      finSum 10 (fun j => evalZr r (N i j) * (y i * y j)) := by
    intro i
    rw [← finSum_add]
    apply finSum_congr; intro j
    rw [evalZr_add, right_distrib]
  rw [finSum_congr h1, finSum_add]

theorem quad10_diag (r : K) (y : Fin 10 → K) :
    quad10 r kypW5Diag y = ofInt K 5 * (r * finSum 8 (fun j => y ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ * y ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩)) := by
  unfold quad10 kypW5Diag
  have hinner : ∀ i : Fin 10,
      finSum 10 (fun j => evalZr r (if i = j ∧ i.val < 8 then Zr.smul 5 Zr.rGen else Zr.zero) * (y i * y j)) =
      if i.val < 8 then ofInt K 5 * (r * (y i * y i)) else 0 := by
    intro i
    by_cases hi : i.val < 8
    · conv => rhs; simp only [hi, ite_true]
      rw [finSum_single i]
      · simp only [hi, and_self, ite_true, evalZr_smul, evalZr_rGen, OrdCommRing.mul_assoc]
      · intro j hne
        have hneq : ¬ (i = j ∧ i.val < 8) := fun h => hne h.1.symm
        simp only [hneq, ite_false, evalZr_zero, zero_mul]
    · conv => rhs; simp only [hi, ite_false]
      conv => rhs; rw [← finSum_zero 10]
      apply finSum_congr; intro j
      have hneq : ¬ (i = j ∧ i.val < 8) := fun h => hi h.2
      simp only [hneq, ite_false, evalZr_zero, zero_mul]
  rw [finSum_congr hinner]
  have hdrop : finSum 10 (fun i : Fin 10 => if i.val < 8 then ofInt K 5 * (r * (y i * y i)) else 0) =
      finSum 8 (fun j : Fin 8 => ofInt K 5 * (r * (y ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ * y ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩))) := by
    change (finSum 8 (fun j : Fin 8 => if j.val < 8 then ofInt K 5 * (r * (y ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ * y ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩)) else 0) +
        (if (8 : Nat) < 8 then ofInt K 5 * (r * (y ⟨8, by decide⟩ * y ⟨8, by decide⟩)) else 0)) +
        (if (9 : Nat) < 8 then ofInt K 5 * (r * (y ⟨9, by decide⟩ * y ⟨9, by decide⟩)) else 0) = _
    have h8f : ¬ ((8 : Nat) < 8) := by decide
    have h9f : ¬ ((9 : Nat) < 8) := by decide
    simp only [h8f, h9f, ite_false, add_zero]
    apply finSum_congr; intro j; simp only [j.isLt, ite_true]
  rw [hdrop, finSum_mul_left, finSum_mul_left]

private theorem quad10_pair_indicator (a b : Fin 10) (c : Int) (y : Fin 10 → K) :
    finSum 10 (fun i => finSum 10 (fun j =>
      ofInt K (if i.val = a.val ∧ j.val = b.val then c else 0) * (y i * y j))) =
    ofInt K c * (y a * y b) := by
  have hinner : ∀ i : Fin 10,
      finSum 10 (fun j => ofInt K (if i.val = a.val ∧ j.val = b.val then c else 0) * (y i * y j)) =
      if i = a then ofInt K c * (y a * y b) else 0 := by
    intro i
    by_cases hia : i = a
    · subst hia
      simp only [ite_true]
      rw [finSum_single b]
      · simp only [and_self, ite_true]
      · intro j hne
        have hjb : j.val ≠ b.val := fun h => hne (Fin.ext h)
        simp only [hjb, and_false, ite_false, ofInt_zero, zero_mul]
    · simp only [hia, ite_false]
      conv => rhs; rw [← finSum_zero 10]
      apply finSum_congr; intro j
      have hnv : i.val ≠ a.val := fun h => hia (Fin.ext h)
      simp only [hnv, false_and, ite_false, ofInt_zero, zero_mul]
  rw [finSum_congr hinner, finSum_single a]
  · simp only [ite_true]
  · intro i hne; simp only [hne, ite_false]

theorem quad10_edgeMat10 (r : K) (y : Fin 10 → K) :
    quad10 r (fun i j => Zr.ofInt (-5 * edgeMat10 i j)) y =
    -(ofInt K 5 * finSum 8 (fun k =>
      ofInt K 2 * (y ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩ * y ⟨k.val + 1, by omega⟩) +
      ofInt K (2 * pat8 k.val) * (y ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩ * y ⟨k.val + 2, by omega⟩))) := by
  unfold quad10
  have hstep1 : finSum 10 (fun i => finSum 10 (fun j =>
        evalZr r (Zr.ofInt (-5 * edgeMat10 i j)) * (y i * y j))) =
      ofInt K (-5) * finSum 10 (fun i => finSum 10 (fun j =>
        ofInt K (edgeMat10 i j) * (y i * y j))) := by
    rw [← finSum_mul_left]
    apply finSum_congr; intro i
    rw [← finSum_mul_left]
    apply finSum_congr; intro j
    rw [evalZr_ofInt, ofInt_mul, OrdCommRing.mul_assoc]
  rw [hstep1, ofInt_neg, neg_mul]
  congr 1
  -- Expand edgeMat10 and swap sums over i, j with k : Fin 8
  have hswap : finSum 10 (fun i => finSum 10 (fun j => ofInt K (edgeMat10 i j) * (y i * y j))) =
      finSum 8 (fun k => finSum 10 (fun i => finSum 10 (fun j =>
        ofInt K ((if i.val = k.val ∧ j.val = k.val + 1 then 1 else 0) +
                 (if i.val = k.val + 1 ∧ j.val = k.val then 1 else 0) +
                 (if i.val = k.val ∧ j.val = k.val + 2 then pat8 k.val else 0) +
                 (if i.val = k.val + 2 ∧ j.val = k.val then pat8 k.val else 0)) * (y i * y j)))) := by
    have h1 : ∀ i : Fin 10,
        finSum 10 (fun j => ofInt K (edgeMat10 i j) * (y i * y j)) =
        finSum 8 (fun k => finSum 10 (fun j =>
          ofInt K ((if i.val = k.val ∧ j.val = k.val + 1 then 1 else 0) +
                   (if i.val = k.val + 1 ∧ j.val = k.val then 1 else 0) +
                   (if i.val = k.val ∧ j.val = k.val + 2 then pat8 k.val else 0) +
                   (if i.val = k.val + 2 ∧ j.val = k.val then pat8 k.val else 0)) * (y i * y j))) := by
      intro i
      have h2 : ∀ j : Fin 10,
          ofInt K (edgeMat10 i j) * (y i * y j) =
          finSum 8 (fun k =>
            ofInt K ((if i.val = k.val ∧ j.val = k.val + 1 then 1 else 0) +
                     (if i.val = k.val + 1 ∧ j.val = k.val then 1 else 0) +
                     (if i.val = k.val ∧ j.val = k.val + 2 then pat8 k.val else 0) +
                     (if i.val = k.val + 2 ∧ j.val = k.val then pat8 k.val else 0)) * (y i * y j)) := by
        intro j; unfold edgeMat10; rw [← finSum_ofInt, finSum_mul_right]
      rw [finSum_congr h2, finSum_comm]
    rw [finSum_congr h1, finSum_comm]
  rw [hswap]
  congr 1
  apply finSum_congr; intro k
  have h4split : ∀ i : Fin 10,
      finSum 10 (fun j =>
        ofInt K ((if i.val = k.val ∧ j.val = k.val + 1 then 1 else 0) +
                 (if i.val = k.val + 1 ∧ j.val = k.val then 1 else 0) +
                 (if i.val = k.val ∧ j.val = k.val + 2 then pat8 k.val else 0) +
                 (if i.val = k.val + 2 ∧ j.val = k.val then pat8 k.val else 0)) * (y i * y j)) =
      ((finSum 10 (fun j => ofInt K (if i.val = k.val ∧ j.val = k.val + 1 then 1 else 0) * (y i * y j)) +
        finSum 10 (fun j => ofInt K (if i.val = k.val + 1 ∧ j.val = k.val then 1 else 0) * (y i * y j))) +
       finSum 10 (fun j => ofInt K (if i.val = k.val ∧ j.val = k.val + 2 then pat8 k.val else 0) * (y i * y j))) +
      finSum 10 (fun j => ofInt K (if i.val = k.val + 2 ∧ j.val = k.val then pat8 k.val else 0) * (y i * y j)) := by
    intro i
    repeat rw [← finSum_add]
    apply finSum_congr; intro j
    simp only [ofInt_add, right_distrib]
  rw [finSum_congr h4split, finSum_add, finSum_add, finSum_add]
  let k0 : Fin 10 := ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩
  let k1 : Fin 10 := ⟨k.val + 1, by omega⟩
  let k2 : Fin 10 := ⟨k.val + 2, by omega⟩
  rw [quad10_pair_indicator k0 k1 1 y, quad10_pair_indicator k1 k0 1 y,
      quad10_pair_indicator k0 k2 (pat8 k.val) y, quad10_pair_indicator k2 k0 (pat8 k.val) y]
  rw [OrdCommRing.mul_comm (y k1) (y k0), OrdCommRing.mul_comm (y k2) (y k0)]
  rw [OrdCommRing.add_assoc]
  congr 1
  · rw [← right_distrib, ← ofInt_add]; rfl
  · rw [← right_distrib, ← ofInt_add]
    congr 2; omega

/-- Quadratic form of the $2 \times 2$ interface matrix `kypQ5`. -/
def quadQ5 (r : K) (x0 x1 : K) : K :=
  evalZr r (kypQ5 ⟨0, by decide⟩ ⟨0, by decide⟩) * (x0 * x0) +
  evalZr r (kypQ5 ⟨0, by decide⟩ ⟨1, by decide⟩) * (x0 * x1) +
  evalZr r (kypQ5 ⟨1, by decide⟩ ⟨0, by decide⟩) * (x1 * x0) +
  evalZr r (kypQ5 ⟨1, by decide⟩ ⟨1, by decide⟩) * (x1 * x1)

theorem quadQ5_neg (r : K) (x0 x1 : K) : quadQ5 r (-x0) (-x1) = quadQ5 r x0 x1 := by
  unfold quadQ5
  simp only [neg_mul_neg]

private theorem finSum10_eval (f : Fin 10 → K) :
    finSum 10 f =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
      f ⟨8, by decide⟩ + f ⟨9, by decide⟩ := by
  simp only [finSum, OrdCommRing.zero_add]

theorem quad10_tel (r : K) (y : Fin 10 → K) :
    quad10 r kypW5Tel y =
      quadQ5 r (y ⟨8, by decide⟩) (y ⟨9, by decide⟩) -
      quadQ5 r (y ⟨0, by decide⟩) (y ⟨1, by decide⟩) := by
  unfold quad10 quadQ5
  have hrow : ∀ i : Fin 10,
      finSum 10 (fun j => evalZr r (kypW5Tel i j) * (y i * y j)) =
      if hi : i.val < 2 then
        -(evalZr r (kypQ5 ⟨i.val, hi⟩ ⟨0, by decide⟩) * (y i * y ⟨0, by decide⟩)) +
        -(evalZr r (kypQ5 ⟨i.val, hi⟩ ⟨1, by decide⟩) * (y i * y ⟨1, by decide⟩))
      else if hi8 : 8 ≤ i.val then
        evalZr r (kypQ5 ⟨i.val - 8, by omega⟩ ⟨0, by decide⟩) * (y i * y ⟨8, by decide⟩) +
        evalZr r (kypQ5 ⟨i.val - 8, by omega⟩ ⟨1, by decide⟩) * (y i * y ⟨9, by decide⟩)
      else 0 := by
    intro i
    rw [finSum10_eval]
    unfold kypW5Tel
    by_cases hi : i.val < 2
    · simp only [hi, dite_true]
      have h0 : (0 : Nat) < 2 := by decide
      have h1 : (1 : Nat) < 2 := by decide
      have h2 : ¬ ((2 : Nat) < 2) := by decide
      have h3 : ¬ ((3 : Nat) < 2) := by decide
      have h4 : ¬ ((4 : Nat) < 2) := by decide
      have h5 : ¬ ((5 : Nat) < 2) := by decide
      have h6 : ¬ ((6 : Nat) < 2) := by decide
      have h7 : ¬ ((7 : Nat) < 2) := by decide
      have h8 : ¬ ((8 : Nat) < 2) := by decide
      have h9 : ¬ ((9 : Nat) < 2) := by decide
      simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, dite_true, dite_false,
                 evalZr_zero, evalZr_neg, zero_mul, neg_mul, add_zero]
    · by_cases hi8 : 8 ≤ i.val
      · simp only [hi, hi8, dite_false, dite_true]
        have h0 : ¬ (8 ≤ (0 : Nat)) := by decide
        have h1 : ¬ (8 ≤ (1 : Nat)) := by decide
        have h2 : ¬ (8 ≤ (2 : Nat)) := by decide
        have h3 : ¬ (8 ≤ (3 : Nat)) := by decide
        have h4 : ¬ (8 ≤ (4 : Nat)) := by decide
        have h5 : ¬ (8 ≤ (5 : Nat)) := by decide
        have h6 : ¬ (8 ≤ (6 : Nat)) := by decide
        have h7 : ¬ (8 ≤ (7 : Nat)) := by decide
        have h8 : 8 ≤ (8 : Nat) := by decide
        have h9 : 8 ≤ (9 : Nat) := by decide
        simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, dite_true, dite_false,
                   evalZr_zero, zero_mul, OrdCommRing.zero_add]
      · simp only [hi, hi8, dite_false, evalZr_zero, zero_mul, add_zero]
  rw [finSum_congr hrow, finSum10_eval]
  have h0 : (0 : Nat) < 2 := by decide
  have h1 : (1 : Nat) < 2 := by decide
  have h2 : ¬ ((2 : Nat) < 2) := by decide
  have h3 : ¬ ((3 : Nat) < 2) := by decide
  have h4 : ¬ ((4 : Nat) < 2) := by decide
  have h5 : ¬ ((5 : Nat) < 2) := by decide
  have h6 : ¬ ((6 : Nat) < 2) := by decide
  have h7 : ¬ ((7 : Nat) < 2) := by decide
  have h8 : ¬ ((8 : Nat) < 2) := by decide
  have h9 : ¬ ((9 : Nat) < 2) := by decide
  have g2 : ¬ (8 ≤ (2 : Nat)) := by decide
  have g3 : ¬ (8 ≤ (3 : Nat)) := by decide
  have g4 : ¬ (8 ≤ (4 : Nat)) := by decide
  have g5 : ¬ (8 ≤ (5 : Nat)) := by decide
  have g6 : ¬ (8 ≤ (6 : Nat)) := by decide
  have g7 : ¬ (8 ≤ (7 : Nat)) := by decide
  have g8 : 8 ≤ (8 : Nat) := by decide
  have g9 : 8 ≤ (9 : Nat) := by decide
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, g2, g3, g4, g5, g6, g7, g8, g9,
             dite_true, dite_false, add_zero]
  let a00 := evalZr r (kypQ5 ⟨0, by decide⟩ ⟨0, by decide⟩) * (y ⟨0, by decide⟩ * y ⟨0, by decide⟩)
  let a01 := evalZr r (kypQ5 ⟨0, by decide⟩ ⟨1, by decide⟩) * (y ⟨0, by decide⟩ * y ⟨1, by decide⟩)
  let a10 := evalZr r (kypQ5 ⟨1, by decide⟩ ⟨0, by decide⟩) * (y ⟨1, by decide⟩ * y ⟨0, by decide⟩)
  let a11 := evalZr r (kypQ5 ⟨1, by decide⟩ ⟨1, by decide⟩) * (y ⟨1, by decide⟩ * y ⟨1, by decide⟩)
  let b00 := evalZr r (kypQ5 ⟨0, by decide⟩ ⟨0, by decide⟩) * (y ⟨8, by decide⟩ * y ⟨8, by decide⟩)
  let b01 := evalZr r (kypQ5 ⟨0, by decide⟩ ⟨1, by decide⟩) * (y ⟨8, by decide⟩ * y ⟨9, by decide⟩)
  let b10 := evalZr r (kypQ5 ⟨1, by decide⟩ ⟨0, by decide⟩) * (y ⟨9, by decide⟩ * y ⟨8, by decide⟩)
  let b11 := evalZr r (kypQ5 ⟨1, by decide⟩ ⟨1, by decide⟩) * (y ⟨9, by decide⟩ * y ⟨9, by decide⟩)
  change (-a00 + -a01) + (-a10 + -a11) + (b00 + b01) + (b10 + b11) =
    (b00 + b01 + b10 + b11) - (a00 + a01 + a10 + a11)
  rw [OrdCommRing.add_assoc ((-a00 + -a01) + (-a10 + -a11)),
      OrdCommRing.add_comm ((-a00 + -a01) + (-a10 + -a11)),
      ← neg_add a00 a01, ← neg_add a10 a11, ← neg_add (a00 + a01) (a10 + a11), sub_eq_add_neg]
  congr 1
  · rw [← OrdCommRing.add_assoc (b00 + b01)]
  · congr 1; rw [← OrdCommRing.add_assoc (a00 + a01)]

/-- The 10-coordinate local block vector `y^(b)` for block `b : Fin m` with anti-periodic boundary `v_m = -v_0`. -/
def blockVec (m : Nat) (hm : 1 ≤ m) (v : Fin (8 * m) → K) (b : Fin m) (j : Fin 10) : K :=
  if hj : j.val < 8 then
    v ⟨8 * b.val + j.val, by omega⟩
  else if hb : b.val + 1 < m then
    v ⟨8 * (b.val + 1) + (j.val - 8), by omega⟩
  else
    -(v ⟨j.val - 8, by omega⟩)

/-- **Universal Block-Telescoping Identity** for EVERY `m ≥ 1`:
    `5 * (r * normSq v - quadForm A v) = ∑_{b : Fin m} quad10 r kypW5 (blockVec m hm v b)`. -/
theorem kyp_telescope (m : Nat) (hm : 1 ≤ m) (r : K) (v : Fin (8 * m) → K) :
    ofInt K 5 * (r * normSq (8 * m) v - quadForm (8 * m) (twistedMat m hm) v) =
      finSum m (fun b => quad10 r kypW5 (blockVec m hm v b)) := by
  have hsplit : ∀ b : Fin m,
      quad10 r kypW5 (blockVec m hm v b) =
      quad10 r kypW5Main (blockVec m hm v b) + quad10 r kypW5Tel (blockVec m hm v b) :=
    fun b => quad10_add r kypW5Main kypW5Tel (blockVec m hm v b)
  rw [finSum_congr hsplit, finSum_add]
  -- Part A: Telescoping sum vanishes identically!
  have htel_zero : finSum m (fun b => quad10 r kypW5Tel (blockVec m hm v b)) = 0 := by
    let g : Fin m → K := fun b =>
      quadQ5 r (v ⟨8 * b.val, by omega⟩) (v ⟨8 * b.val + 1, by omega⟩)
    have hterm : ∀ b : Fin m,
        quad10 r kypW5Tel (blockVec m hm v b) =
        g ⟨(b.val + 1) % m, Nat.mod_lt _ (by omega)⟩ - g b := by
      intro b
      rw [quad10_tel]
      have h0 : blockVec m hm v b ⟨0, by decide⟩ = v ⟨8 * b.val, by omega⟩ := by
        unfold blockVec; simp
      have h1 : blockVec m hm v b ⟨1, by decide⟩ = v ⟨8 * b.val + 1, by omega⟩ := by
        unfold blockVec; simp
      rw [h0, h1]
      by_cases hb : b.val + 1 < m
      · have hmod : (b.val + 1) % m = b.val + 1 := Nat.mod_eq_of_lt hb
        have h8 : blockVec m hm v b ⟨8, by decide⟩ = v ⟨8 * ((b.val + 1) % m), by omega⟩ := by
          unfold blockVec; simp [hb, hmod]
        have h9 : blockVec m hm v b ⟨9, by decide⟩ = v ⟨8 * ((b.val + 1) % m) + 1, by omega⟩ := by
          unfold blockVec; simp [hb, hmod]
        rw [h8, h9]
      · have hbm : b.val + 1 = m := by omega
        have hmod : (b.val + 1) % m = 0 := by rw [hbm, Nat.mod_self]
        have h8 : blockVec m hm v b ⟨8, by decide⟩ = -(v ⟨8 * ((b.val + 1) % m), by omega⟩) := by
          unfold blockVec; simp [hb, hmod]
        have h9 : blockVec m hm v b ⟨9, by decide⟩ = -(v ⟨8 * ((b.val + 1) % m) + 1, by omega⟩) := by
          unfold blockVec; simp [hb, hmod]
        rw [h8, h9, quadQ5_neg]
    rw [finSum_congr hterm, finSum_sub, finSum_shift_one hm g, sub_self]
  rw [htel_zero, add_zero]
  -- Part B: Main sum equals 5 * (r * normSq v - quadForm A v)
  have hmain_b : ∀ b : Fin m,
      quad10 r kypW5Main (blockVec m hm v b) =
      ofInt K 5 * (r * finSum 8 (fun j => v ⟨8 * b.val + j.val, by omega⟩ * v ⟨8 * b.val + j.val, by omega⟩)) -
      ofInt K 5 * finSum 8 (fun k =>
        ofInt K (2 * step1Sign (8 * m) (8 * b.val + k.val)) *
          (v ⟨8 * b.val + k.val, by omega⟩ * v ⟨(8 * b.val + k.val + 1) % (8 * m), Nat.mod_lt _ (by omega)⟩) +
        ofInt K (2 * step2Sign (8 * m) (8 * b.val + k.val)) *
          (v ⟨8 * b.val + k.val, by omega⟩ * v ⟨(8 * b.val + k.val + 2) % (8 * m), Nat.mod_lt _ (by omega)⟩)) := by
    intro b
    have hdec : quad10 r kypW5Main (blockVec m hm v b) =
        quad10 r kypW5Diag (blockVec m hm v b) +
        quad10 r (fun i j => Zr.ofInt (-5 * edgeMat10 i j)) (blockVec m hm v b) := by
      have hcongr : quad10 r kypW5Main (blockVec m hm v b) =
          quad10 r (fun i j => Zr.add (kypW5Diag i j) (Zr.ofInt (-5 * edgeMat10 i j))) (blockVec m hm v b) := by
        unfold quad10
        apply finSum_congr; intro i
        apply finSum_congr; intro j
        rw [kypW5Main_decomp i j]
      rw [hcongr, quad10_add]
    rw [hdec, quad10_diag, quad10_edgeMat10, ← sub_eq_add_neg]
    have hdiag_eq : ofInt K 5 * (r * finSum 8 (fun j =>
          blockVec m hm v b ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ *
          blockVec m hm v b ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩)) =
        ofInt K 5 * (r * finSum 8 (fun j => v ⟨8 * b.val + j.val, by omega⟩ * v ⟨8 * b.val + j.val, by omega⟩)) := by
      apply congrArg (ofInt K 5 * ·)
      apply congrArg (r * ·)
      apply finSum_congr; intro j; unfold blockVec; simp [j.isLt]
    rw [hdiag_eq]
    apply congrArg (fun x => ofInt K 5 * (r * finSum 8 (fun j => v ⟨8 * b.val + j.val, by omega⟩ * v ⟨8 * b.val + j.val, by omega⟩)) - ofInt K 5 * x)
    apply finSum_congr; intro k
    have hk := k.isLt; have hb_lt := b.isLt
    have hvk : blockVec m hm v b ⟨k.val, Nat.lt_trans hk (by decide)⟩ = v ⟨8 * b.val + k.val, by omega⟩ := by
      unfold blockVec; simp [hk]
    rw [hvk]
    congr 1
    · -- Step-1 term
      by_cases hk7 : k.val < 7
      · have hlt : 8 * b.val + k.val + 1 < 8 * m := by omega
        have hsign : step1Sign (8 * m) (8 * b.val + k.val) = 1 := by unfold step1Sign; simp [show 8 * b.val + k.val + 1 ≠ 8 * m by omega]
        have hmod : (8 * b.val + k.val + 1) % (8 * m) = 8 * b.val + (k.val + 1) := by rw [Nat.mod_eq_of_lt hlt]; omega
        have hv1 : blockVec m hm v b ⟨k.val + 1, by omega⟩ = v ⟨(8 * b.val + k.val + 1) % (8 * m), Nat.mod_lt _ (by omega)⟩ := by
          unfold blockVec; simp [show k.val + 1 < 8 by omega]; congr 1; exact Fin.ext hmod.symm
        rw [hsign, Int.mul_one, hv1]
      · have hk_eq : k.val = 7 := by omega
        by_cases hbm : b.val + 1 < m
        · have hlt : 8 * b.val + k.val + 1 < 8 * m := by omega
          have hsign : step1Sign (8 * m) (8 * b.val + k.val) = 1 := by unfold step1Sign; simp [show 8 * b.val + k.val + 1 ≠ 8 * m by omega]
          have hmod : (8 * b.val + k.val + 1) % (8 * m) = 8 * (b.val + 1) := by rw [Nat.mod_eq_of_lt hlt]; omega
          have hv1 : blockVec m hm v b ⟨k.val + 1, by omega⟩ = v ⟨(8 * b.val + k.val + 1) % (8 * m), Nat.mod_lt _ (by omega)⟩ := by
            unfold blockVec; simp [hk_eq, hbm]; congr 1; apply Fin.ext; dsimp only; rw [← hk_eq]; exact hmod.symm
          rw [hsign, Int.mul_one, hv1]
        · have hbe : b.val + 1 = m := by omega
          have heqN : 8 * b.val + k.val + 1 = 8 * m := by omega
          have hsign : step1Sign (8 * m) (8 * b.val + k.val) = -1 := by unfold step1Sign; simp [heqN]
          have hmod : (8 * b.val + k.val + 1) % (8 * m) = 0 := by rw [heqN, Nat.mod_self]
          have hv1 : blockVec m hm v b ⟨k.val + 1, by omega⟩ = -(v ⟨(8 * b.val + k.val + 1) % (8 * m), Nat.mod_lt _ (by omega)⟩) := by
            unfold blockVec; simp [hk_eq, hbm]; congr 2; apply Fin.ext; dsimp only; rw [← hk_eq]; exact hmod.symm
          rw [hsign, hv1, mul_neg, mul_neg, ← neg_mul, ← ofInt_neg]; rfl
    · -- Step-2 term
      have hpat_eq : pat8 (8 * b.val + k.val) = pat8 k.val := by
        unfold pat8
        have hmod8 : (8 * b.val + k.val) % 8 = k.val % 8 := by omega
        rw [hmod8]
      by_cases hk6 : k.val < 6
      · have hlt : 8 * b.val + k.val + 2 < 8 * m := by omega
        have hsign : step2Sign (8 * m) (8 * b.val + k.val) = pat8 k.val := by
          unfold step2Sign; simp [hlt, hpat_eq]
        have hmod : (8 * b.val + k.val + 2) % (8 * m) = 8 * b.val + (k.val + 2) := by rw [Nat.mod_eq_of_lt hlt]; omega
        have hv2 : blockVec m hm v b ⟨k.val + 2, by omega⟩ = v ⟨(8 * b.val + k.val + 2) % (8 * m), Nat.mod_lt _ (by omega)⟩ := by
          unfold blockVec; simp [show k.val + 2 < 8 by omega]; congr 1; exact Fin.ext hmod.symm
        rw [hsign, hv2]
      · by_cases hbm : b.val + 1 < m
        · have hlt : 8 * b.val + k.val + 2 < 8 * m := by omega
          have hsign : step2Sign (8 * m) (8 * b.val + k.val) = pat8 k.val := by
            unfold step2Sign; simp [hlt, hpat_eq]
          have hmod : (8 * b.val + k.val + 2) % (8 * m) = 8 * (b.val + 1) + (k.val + 2 - 8) := by
            rw [Nat.mod_eq_of_lt hlt]; omega
          have hv2 : blockVec m hm v b ⟨k.val + 2, by omega⟩ = v ⟨(8 * b.val + k.val + 2) % (8 * m), Nat.mod_lt _ (by omega)⟩ := by
            unfold blockVec; simp [show ¬ (k.val + 2 < 8) by omega, hbm]; congr 1; exact Fin.ext hmod.symm
          rw [hsign, hv2]
        · have hbe : b.val + 1 = m := by omega
          have hgeN : 8 * m ≤ 8 * b.val + k.val + 2 := by omega
          have hsign : step2Sign (8 * m) (8 * b.val + k.val) = -pat8 k.val := by
            unfold step2Sign; simp [show ¬ (8 * b.val + k.val + 2 < 8 * m) by omega, hpat_eq]
          have hmod : (8 * b.val + k.val + 2) % (8 * m) = k.val + 2 - 8 := by
            rw [mod_of_ge_lt hgeN (by omega)]; omega
          have hv2 : blockVec m hm v b ⟨k.val + 2, by omega⟩ = -(v ⟨(8 * b.val + k.val + 2) % (8 * m), Nat.mod_lt _ (by omega)⟩) := by
            unfold blockVec; simp [show ¬ (k.val + 2 < 8) by omega, hbm]; congr 2; exact Fin.ext hmod.symm
          rw [hsign, hv2, mul_neg, mul_neg, ← neg_mul, ← ofInt_neg, Int.mul_neg]
  rw [finSum_congr hmain_b, finSum_sub, finSum_mul_left, finSum_mul_left, finSum_mul_left]
  rw [← mul_sub (ofInt K 5)]
  congr 1
  unfold normSq
  rw [finSum_blocks8 m (fun i => v i * v i), quadForm_twistedMat_eq_edgeSum m hm v, finSum_blocks8 m]

/-! ### Theorem 1: Universal All-$m \ge 1$ Spectral Radius Disproof -/

/-- **Strict upper quadratic-form bound** for EVERY $m \ge 1$:
    `v^T A_{\tilde{\sigma}^{(8)}_m} v < r_* * ||v||^2` for all nonzero `v ∈ K^{8m}`. -/
theorem twisted_period8_upper_quadForm (m : Nat) (hm : 1 ≤ m) {r : K}
    (hroot : fPoly r = 0) (hr : ofInt K 5 ≤ ofInt K 2 * r)
    (v : Fin (8 * m) → K) (hv : ∃ i, v i ≠ 0) :
    quadForm (8 * m) (twistedMat m hm) v < r * normSq (8 * m) v := by
  have ⟨hlo, hhi⟩ := fPoly_root_bracket hroot hr
  have h5pos : (0 : K) < ofInt K 5 := ofInt_pos (by decide)
  have hM5pos : (0 : K) < ofInt K kypM5 := ofInt_pos (by decide)
  have hcoef_pos : ∀ k : Fin 9, (0 : K) < ofInt K (kypMult k) * evalZr r (kypP k) := fun k =>
    OrdCommRing.mul_pos (ofInt_pos (kyp_mult_pos k))
      (evalZr_pos_of_intervalLB hlo hhi (kypP k) (kyp_p_interval_pos k))
  -- Show `kypM5 * (5 * (r * normSq v - quadForm A v)) > 0`
  have hbig_nonneg : (0 : K) ≤ ofInt K kypM5 * (ofInt K 5 * (r * normSq (8 * m) v - quadForm (8 * m) (twistedMat m hm) v)) := by
    rw [kyp_telescope m hm r v, ← finSum_mul_left]
    apply finSum_nonneg; intro b
    rw [kyp_block_sos_eq hroot]
    exact finSum_nonneg (fun k => mul_nonneg (le_of_lt (hcoef_pos k)) (sq_nonneg _))
  have hbig_ne : ofInt K kypM5 * (ofInt K 5 * (r * normSq (8 * m) v - quadForm (8 * m) (twistedMat m hm) v)) ≠ 0 := by
    intro hzero
    rw [kyp_telescope m hm r v, ← finSum_mul_left] at hzero
    have hblock_nonneg : ∀ b : Fin m, (0 : K) ≤ ofInt K kypM5 * quad10 r kypW5 (blockVec m hm v b) := by
      intro b; rw [kyp_block_sos_eq hroot]
      exact finSum_nonneg (fun k => mul_nonneg (le_of_lt (hcoef_pos k)) (sq_nonneg _))
    have hall_b := finSum_eq_zero_of_nonneg hblock_nonneg hzero
    -- For every block b, all 9 linear forms vanish, so y^(b)_j = kypKer_j * y^(b)_9 and y^(b)_1 = y^(b)_9!
    have hker_b : ∀ b : Fin m, ∀ j : Fin 10,
        blockVec m hm v b j = evalZr r (kypKer j) * blockVec m hm v b ⟨9, by decide⟩ := by
      intro b
      have hb0 := hall_b b
      rw [kyp_block_sos_eq hroot] at hb0
      have hterm0 := finSum_eq_zero_of_nonneg
        (fun k => mul_nonneg (le_of_lt (hcoef_pos k)) (sq_nonneg _)) hb0
      apply kyp_ker_characterization hroot
      intro k
      have hk0 := mul_eq_zero_of_pos_left (hcoef_pos k) (hterm0 k)
      exact eq_zero_of_sq_eq_zero hk0
    have hy1_eq_y9 : ∀ b : Fin m,
        blockVec m hm v b ⟨1, by decide⟩ = blockVec m hm v b ⟨9, by decide⟩ := by
      intro b
      have h1 := hker_b b ⟨1, by decide⟩
      rw [kyp_ker_1, evalZr_ofInt, ofInt_one, OrdCommRing.one_mul] at h1
      exact h1
    -- Induction on b < m: v(8*b + 1) = v(1)
    have hconst : ∀ (t : Nat) (ht : t < m), v ⟨8 * t + 1, by omega⟩ = v ⟨1, by omega⟩ := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        have heq := hy1_eq_y9 ⟨t, by omega⟩
        have hl : blockVec m hm v ⟨t, by omega⟩ ⟨1, by decide⟩ = v ⟨8 * t + 1, by omega⟩ := by
          unfold blockVec; simp
        have hr' : blockVec m hm v ⟨t, by omega⟩ ⟨9, by decide⟩ = v ⟨8 * (t + 1) + 1, by omega⟩ := by
          unfold blockVec; simp [ht]
        rw [hl, hr'] at heq
        rw [← heq, ih (by omega)]
    -- At the last block b = m - 1, anti-periodic boundary forces v(1) = -v(1) -> v(1) = 0!
    have hlast := hy1_eq_y9 ⟨m - 1, by omega⟩
    have hl_last : blockVec m hm v ⟨m - 1, by omega⟩ ⟨1, by decide⟩ = v ⟨8 * (m - 1) + 1, by omega⟩ := by
      unfold blockVec; simp
    have hr_last : blockVec m hm v ⟨m - 1, by omega⟩ ⟨9, by decide⟩ = -(v ⟨1, by omega⟩) := by
      unfold blockVec; simp [show ¬ (m - 1 + 1 < m) by omega]
    rw [hl_last, hr_last, hconst (m - 1) (by omega)] at hlast
    have hv1_zero : v ⟨1, by omega⟩ = 0 := eq_zero_of_eq_neg hlast
    -- Hence y^(b)_9 = 0 for EVERY b : Fin m!
    have hy9_zero : ∀ b : Fin m, blockVec m hm v b ⟨9, by decide⟩ = 0 := by
      intro b
      rw [← hy1_eq_y9 b]
      have hl : blockVec m hm v b ⟨1, by decide⟩ = v ⟨8 * b.val + 1, by omega⟩ := by
        unfold blockVec; simp
      rw [hl, hconst b.val b.isLt, hv1_zero]
    -- Hence v(i) = 0 for EVERY i : Fin (8 * m), contradicting hv!
    obtain ⟨i, hi⟩ := hv
    let b : Fin m := ⟨i.val / 8, by omega⟩
    let j : Fin 10 := ⟨i.val % 8, by omega⟩
    have hj8 : j.val < 8 := Nat.mod_lt i.val (by omega)
    have hbi : blockVec m hm v b j = v i := by
      unfold blockVec; simp only [hj8, dite_true]; congr 1; apply Fin.ext; dsimp only [b, j]; omega
    have hvi0 : v i = 0 := by
      rw [← hbi, hker_b b j, hy9_zero b, mul_zero]
    exact hi hvi0
  have hbig_pos : (0 : K) < ofInt K kypM5 * (ofInt K 5 * (r * normSq (8 * m) v - quadForm (8 * m) (twistedMat m hm) v)) :=
    lt_of_le_of_ne hbig_nonneg (Ne.symm hbig_ne)
  rw [← mul_zero (ofInt K kypM5)] at hbig_pos
  have h5_pos := lt_of_mul_lt_mul_left hbig_pos hM5pos
  rw [← mul_zero (ofInt K 5)] at h5_pos
  exact lt_of_sub_pos (lt_of_mul_lt_mul_left h5_pos h5pos)

/-- **Two-sided quadratic-form bound** for EVERY $m \ge 1$ (combining upper bound + anti-symmetry $\Phi$):
    `-r_* * ||v||^2 < v^T A_{\tilde{\sigma}^{(8)}_m} v < r_* * ||v||^2` for all nonzero `v ∈ K^{8m}`. -/
theorem twisted_period8_quadForm_bounds (m : Nat) (hm : 1 ≤ m) {r : K}
    (hroot : fPoly r = 0) (hr : ofInt K 5 ≤ ofInt K 2 * r)
    (v : Fin (8 * m) → K) (hv : ∃ i, v i ≠ 0) :
    -(r * normSq (8 * m) v) < quadForm (8 * m) (twistedMat m hm) v ∧
    quadForm (8 * m) (twistedMat m hm) v < r * normSq (8 * m) v := by
  refine ⟨?_, twisted_period8_upper_quadForm m hm hroot hr v hv⟩
  -- Apply upper bound to `applyPhi m hm v` (which is also nonzero!)
  have hphi_ne : ∃ i, applyPhi m hm v i ≠ 0 := by
    obtain ⟨j, hj⟩ := hv
    let i : Fin (8 * m) := ⟨(j.val + (8 * m - 4)) % (8 * m), Nat.mod_lt _ (by omega)⟩
    refine ⟨i, ?_⟩
    unfold applyPhi
    have hidx : (i.val + 4) % (8 * m) = j.val := by
      dsimp only [i]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : j.val + (8 * m - 4) + 4 = j.val + 8 * m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have hvj : v ⟨(i.val + 4) % (8 * m), Nat.mod_lt _ (by omega)⟩ = v j := by
      congr 1; exact Fin.ext hidx
    rw [hvj]
    intro h0
    have hsq : ofInt K (phiSign (8 * m) i.val) * (ofInt K (phiSign (8 * m) i.val) * v j) = 0 := by
      rw [h0, mul_zero]
    rw [← OrdCommRing.mul_assoc, ← ofInt_mul, phiSign_sq, ofInt_one, OrdCommRing.one_mul] at hsq
    exact hj hsq
  have hup := twisted_period8_upper_quadForm m hm hroot hr (applyPhi m hm v) hphi_ne
  rw [applyPhi_quad_form, applyPhi_normSq] at hup
  have hneg := neg_lt_neg hup
  rw [neg_neg] at hneg
  exact hneg

/-- Helper: real symmetry of an integer matrix implies `w^T (A u) = u^T (A w)`. -/
theorem symm_bilinear {n : Nat} {A : Fin n → Fin n → Int}
    (hsymm : ∀ i j, A i j = A j i) (u w : Fin n → K) :
    finSum n (fun i => w i * matVec n A u i) = finSum n (fun i => u i * matVec n A w i) := by
  unfold matVec
  have hL : ∀ i, w i * finSum n (fun j => ofInt K (A i j) * u j) =
      finSum n (fun j => ofInt K (A i j) * (w i * u j)) := by
    intro i; rw [← finSum_mul_left]; apply finSum_congr; intro j
    rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm (w i), OrdCommRing.mul_assoc]
  have hR : ∀ j, u j * finSum n (fun i => ofInt K (A j i) * w i) =
      finSum n (fun i => ofInt K (A i j) * (w i * u j)) := by
    intro j; rw [← finSum_mul_left]; apply finSum_congr; intro i
    rw [hsymm j i, ← OrdCommRing.mul_assoc, OrdCommRing.mul_comm (u j), OrdCommRing.mul_assoc,
        OrdCommRing.mul_comm (u j)]
  rw [finSum_congr hL, finSum_congr hR, finSum_comm]

/-- Helper: for any real symmetric matrix `A`, every complex eigenvalue `α + iβ ∈ K[i]` is real (`β = 0`),
    and both `u` and `w` are real eigenvectors for `α`. -/
theorem symm_complex_eigenvalue_is_real {n : Nat} {A : Fin n → Fin n → Int}
    (hsymm : ∀ i j, A i j = A j i) {α β : K} {u w : Fin n → K}
    (hne : (∃ i, u i ≠ 0) ∨ (∃ i, w i ≠ 0))
    (hre : ∀ i, matVec n A u i = α * u i - β * w i)
    (him : ∀ i, matVec n A w i = β * u i + α * w i) :
    β = 0 ∧ (∀ i, matVec n A u i = α * u i) ∧ (∀ i, matVec n A w i = α * w i) := by
  have hsym := symm_bilinear hsymm u w
  have hL : finSum n (fun i => w i * matVec n A u i) =
      α * finSum n (fun i => w i * u i) - β * normSq n w := by
    have hpt : ∀ i, w i * matVec n A u i = α * (w i * u i) - β * (w i * w i) := by
      intro i; rw [hre i, mul_sub]
      congr 1
      · rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm (w i), OrdCommRing.mul_assoc]
      · rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm (w i), OrdCommRing.mul_assoc]
    rw [finSum_congr hpt, finSum_sub, finSum_mul_left, finSum_mul_left]; rfl
  have hR : finSum n (fun i => u i * matVec n A w i) =
      β * normSq n u + α * finSum n (fun i => w i * u i) := by
    have hpt : ∀ i, u i * matVec n A w i = β * (u i * u i) + α * (w i * u i) := by
      intro i; rw [him i, OrdCommRing.left_distrib]
      congr 1
      · rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm (u i), OrdCommRing.mul_assoc]
      · rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm (u i), OrdCommRing.mul_assoc,
            OrdCommRing.mul_comm (u i)]
    rw [finSum_congr hpt, finSum_add, finSum_mul_left, finSum_mul_left]; rfl
  rw [hL, hR] at hsym
  have hnorm_pos : (0 : K) < normSq n u + normSq n w := by
    cases hne with
    | inl hu => exact add_pos_of_pos_of_nonneg (normSq_pos_of_ne_zero hu) (normSq_nonneg n w)
    | inr hw => exact add_pos_of_nonneg_of_pos (normSq_nonneg n u) (normSq_pos_of_ne_zero hw)
  have hβnorm : (normSq n u + normSq n w) * β = 0 := by
    rw [right_distrib, OrdCommRing.mul_comm (normSq n u), OrdCommRing.mul_comm (normSq n w)]
    -- From `S - β*nw = β*nu + S`, cancel S to get `β*nu + β*nw = 0`!
    let S := α * finSum n (fun i => w i * u i)
    have h1 : S + (-(β * normSq n w)) = S + (β * normSq n u) := by
      rw [OrdCommRing.add_comm S (β * normSq n u)]
      exact hsym
    have h2 := add_left_cancel h1
    have h3 : β * normSq n u + β * normSq n w = -(β * normSq n w) + β * normSq n w := by
      rw [← h2]
    rw [OrdCommRing.neg_add_cancel] at h3
    exact h3
  have hβ0 : β = 0 := mul_eq_zero_of_pos_left hnorm_pos hβnorm
  refine ⟨hβ0, ?_, ?_⟩
  · intro i; rw [hre i, hβ0, zero_mul, sub_eq_add_neg, neg_zero, add_zero]
  · intro i; rw [him i, hβ0, zero_mul, OrdCommRing.zero_add]

/-- **MAIN THEOREM 1 (Universal Disproof of Conjecture 28 for EVERY $m \ge 1$, hence EVERY $m \ge 4$)**:
    For every integer $m \ge 1$, every linearly ordered commutative ring $K$, every root $r_* \in K$
    of $x^4 - 2x^3 - 6x^2 + 12x - 4 = 0$ with $r_* \ge 5/2$, and every complex eigenvalue
    $\lambda = \alpha + i\beta \in K[i]$ of $A_{\tilde{\sigma}^{(8)}_m}$ (with nonzero eigenvector
    $(u, w) \in K^{8m} \times K^{8m}$):
    $$\beta = 0 \qquad \text{and} \qquad -r_* < \alpha < r_*.$$
    Hence $\rho(A_{\tilde{\sigma}^{(8)}_m}) < r_*$ for every $m \ge 4$, refuting Conjecture 28
    at every single integer $m \ge 4$. -/
theorem disproof_conjecture_28_all_m (m : Nat) (hm : 1 ≤ m) {r : K}
    (hroot : fPoly r = 0) (hr : ofInt K 5 ≤ ofInt K 2 * r)
    {α β : K} {u w : Fin (8 * m) → K}
    (hne : (∃ i, u i ≠ 0) ∨ (∃ i, w i ≠ 0))
    (hre : ∀ i, matVec (8 * m) (twistedMat m hm) u i = α * u i - β * w i)
    (him : ∀ i, matVec (8 * m) (twistedMat m hm) w i = β * u i + α * w i) :
    β = 0 ∧ -r < α ∧ α < r := by
  have ⟨hβ0, hu_eig, hw_eig⟩ :=
    symm_complex_eigenvalue_is_real (twistedMat_symm m hm) hne hre him
  refine ⟨hβ0, ?_⟩
  have hbound_vec : ∀ v : Fin (8 * m) → K, (∃ i, v i ≠ 0) →
      (∀ i, matVec (8 * m) (twistedMat m hm) v i = α * v i) → -r < α ∧ α < r := by
    intro v hv heig
    have hq : quadForm (8 * m) (twistedMat m hm) v = α * normSq (8 * m) v := by
      unfold quadForm normSq
      rw [← finSum_mul_left]
      apply finSum_congr; intro i
      rw [heig i, ← OrdCommRing.mul_assoc, OrdCommRing.mul_comm (v i), OrdCommRing.mul_assoc]
    have ⟨hlo, hhi⟩ := twisted_period8_quadForm_bounds m hm hroot hr v hv
    rw [hq] at hlo hhi
    have hn_pos := normSq_pos_of_ne_zero hv
    rw [← neg_mul] at hlo
    exact ⟨lt_of_mul_lt_mul_right hlo hn_pos, lt_of_mul_lt_mul_right hhi hn_pos⟩
  cases hne with
  | inl hu => exact hbound_vec u hu hu_eig
  | inr hw => exact hbound_vec w hw hw_eig

/-! ## Section 7: Concrete $m = 4$ ($n = 32$) Pure-Integer Cholesky Certificate ($\rho < 279/100 < r_*$) -/

/-- Sparse columns of the $32 \times 32$ rounded Cholesky factor `C_int` (scale `4000`, at most 5 nonzeros per column). -/
def c32Cols : List (List (Nat × Int)) := [
  [(0, 6677), (1, -2396), (2, -2396), (30, 2396), (31, 2396)],
  [(1, 6232), (2, -3489), (3, -2568), (30, 922), (31, -1646)],
  [(2, 5163), (3, -4834), (4, 3099), (30, 1735)],
  [(3, 3823), (4, -267), (5, -4185), (30, 2813), (31, -1105)],
  [(4, 5908), (5, -2897), (6, 2708), (30, -783), (31, -50)],
  [(5, 4321), (6, -1887), (7, 3703), (30, 2199), (31, -1104)],
  [(6, 5803), (7, -1553), (8, -2757), (30, 1081), (31, -336)],
  [(7, 5334), (8, -3802), (9, 3000), (30, -1212), (31, 669)],
  [(8, 4745), (9, -968), (10, -3372), (30, -344), (31, 341)],
  [(9, 5886), (10, -3273), (11, -2718), (30, 561), (31, -285)],
  [(10, 4743), (11, -5250), (12, 3374), (30, 143), (31, 46)],
  [(11, 3103), (12, 551), (13, -5157), (30, 734), (31, -172)],
  [(12, 5735), (13, -2294), (14, 2790), (30, -155), (31, -10)],
  [(13, 3566), (14, -2692), (15, 4486), (30, 962), (31, -256)],
  [(14, 5436), (15, -722), (16, -2943), (30, 556), (31, -121)],
  [(15, 4892), (16, -3705), (17, 3271), (30, -800), (31, 216)],
  [(16, 4710), (17, -824), (18, -3397), (30, -282), (31, 95)],
  [(17, 5762), (18, -3263), (19, -2777), (30, 414), (31, -109)],
  [(18, 4732), (19, -5296), (20, 3381), (30, 83), (31, -8)],
  [(19, 2969), (20, 642), (21, -5388), (30, 535), (31, -116)],
  [(20, 5721), (21, -2192), (22, 2797), (30, -109), (31, 17)],
  [(21, 3277), (22, -3012), (23, 4883), (30, 806), (31, -179)],
  [(22, 5261), (23, -246), (24, -3041), (30, 520), (31, -112)],
  [(23, 4547), (24, -3683), (25, 3519), (30, -838), (31, 186)],
  [(24, 4665), (25, -652), (26, -3430), (30, -323), (31, 74)],
  [(25, 5636), (26, -3235), (27, -2839), (30, 486), (31, -107)],
  [(26, 4727), (27, -5327), (28, 3385), (30, 98), (31, -20)],
  [(27, 2852), (28, 712), (29, -5609), (30, 667), (31, -144)],
  [(28, 5711), (29, -2102), (30, 2660), (31, 30)],
  [(29, 2948), (30, -2261), (31, 5174)],
  [(30, 960), (31, -401)],
  [(31, 2384)]
]

def colLookup : List (Nat × Int) → Nat → Int
  | [], _ => 0
  | (idx, w) :: rest, i => if idx = i then w else colLookup rest i

def c32GramList : List (List (Nat × Int)) → Fin 32 → Fin 32 → Int
  | [], _, _ => 0
  | col :: rest, i, j => colLookup col i.val * colLookup col j.val + c32GramList rest i j

def c32Gram (i j : Fin 32) : Int := c32GramList c32Cols i j

def R32 (i j : Fin 32) : Int :=
  (if i = j then 44640000 else 0) - 16000000 * twistedMat 4 (by decide) i j - c32Gram i j

def intAbs (x : Int) : Int := if 0 ≤ x then x else -x

def intFinSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => intFinSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSum_int_eq_intFinSum (n : Nat) (f : Fin n → Int) :
    finSum n f = intFinSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, intFinSum]
    rw [ih]

theorem R32_symm : ∀ (i j : Fin 32), R32 i j = R32 j i := by
  decide

theorem R32_strict_diag_dom_fast : ∀ (i : Fin 32),
    (0 : Int) < R32 i i - intFinSum 32 (fun j => if i = j then 0 else intAbs (R32 i j)) := by
  intro ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7
  | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23
  | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 =>
    decide +revert
  | _ + 32 => omega

theorem R32_strict_diag_dom : ∀ (i : Fin 32),
    (0 : Int) < R32 i i - finSum 32 (fun j => if i = j then 0 else intAbs (R32 i j)) := by
  intro i
  rw [finSum_int_eq_intFinSum]
  exact R32_strict_diag_dom_fast i

/-- Any Gram matrix `c32GramList cols` is positive semidefinite over any `OrdCommRing K`. -/
theorem c32GramList_nonneg (cols : List (List (Nat × Int))) (v : Fin 32 → K) :
    (0 : K) ≤ quadForm 32 (c32GramList cols) v := by
  induction cols with
  | nil =>
    unfold quadForm matVec c32GramList
    have h0 : ∀ i : Fin 32, v i * finSum 32 (fun j => ofInt K 0 * v j) = 0 := by
      intro i
      have hi : finSum 32 (fun j => ofInt K 0 * v j) = 0 := by
        conv => rhs; rw [← finSum_zero 32]
        apply finSum_congr; intro j; rw [ofInt_zero, zero_mul]
      rw [hi, mul_zero]
    rw [finSum_congr h0, finSum_zero]
    exact OrdCommRing.le_refl 0
  | cons col rest ih =>
    have hsplit : quadForm 32 (c32GramList (col :: rest)) v =
        (finSum 32 (fun i => ofInt K (colLookup col i.val) * v i) *
         finSum 32 (fun j => ofInt K (colLookup col j.val) * v j)) +
        quadForm 32 (c32GramList rest) v := by
      unfold quadForm matVec
      have hrow : ∀ i : Fin 32,
          v i * finSum 32 (fun j => ofInt K (c32GramList (col :: rest) i j) * v j) =
          (ofInt K (colLookup col i.val) * v i) * finSum 32 (fun j => ofInt K (colLookup col j.val) * v j) +
          v i * finSum 32 (fun j => ofInt K (c32GramList rest i j) * v j) := by
        intro i
        have hpt : ∀ j : Fin 32,
            ofInt K (c32GramList (col :: rest) i j) * v j =
            ofInt K (colLookup col i.val) * (ofInt K (colLookup col j.val) * v j) +
            ofInt K (c32GramList rest i j) * v j := by
          intro j
          change ofInt K (colLookup col i.val * colLookup col j.val + c32GramList rest i j) * v j = _
          rw [ofInt_add, ofInt_mul, right_distrib, OrdCommRing.mul_assoc]
        rw [finSum_congr hpt, finSum_add, OrdCommRing.left_distrib, finSum_mul_left]
        congr 1
        rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm (v i)]
      rw [finSum_congr hrow, finSum_add, finSum_mul_right]
    rw [hsplit]
    exact add_nonneg (sq_nonneg _) ih

/-- General lemma: any symmetric integer matrix `R` that is strictly diagonally dominant
    is strictly positive definite over any `OrdCommRing K`. -/
theorem strict_diag_dom_quadForm_pos {n : Nat} {R : Fin n → Fin n → Int}
    (hsymm : ∀ i j, R i j = R j i)
    (hdom : ∀ i, (0 : Int) < R i i - finSum n (fun j => if i = j then 0 else intAbs (R i j)))
    (v : Fin n → K) (hv : ∃ i, v i ≠ 0) :
    (0 : K) < quadForm n R v := by
  -- Use the exact identity:
  -- 2 * quadForm n R v = ∑_i (2 * margin_i) * v_i^2 + ∑_i ∑_{j ≠ i} |R_ij| * (v_i + sgn(R_ij) * v_j)^2 > 0!
  let sgn : Int → Int := fun x => if 0 ≤ x then 1 else -1
  have habs_nonneg : ∀ x : Int, (0 : Int) ≤ intAbs x := by
    intro x; unfold intAbs; split <;> omega
  have habs_sgn : ∀ x : Int, intAbs x * sgn x = x := by
    intro x; unfold intAbs; dsimp only [sgn]; split <;> omega
  have hsgn_sq : ∀ x : Int, sgn x * sgn x = 1 := by
    intro x; dsimp only [sgn]; split <;> decide
  let margin : Fin n → Int := fun i => R i i - finSum n (fun j => if i = j then 0 else intAbs (R i j))
  have hident : ofInt K 2 * quadForm n R v =
      finSum n (fun i => ofInt K (2 * margin i) * (v i * v i)) +
      finSum n (fun i => finSum n (fun j =>
        if i = j then 0
        else ofInt K (intAbs (R i j)) *
          ((v i + ofInt K (sgn (R i j)) * v j) * (v i + ofInt K (sgn (R i j)) * v j)))) := by
    -- Expand each square `(v_i + s * v_j)^2 = v_i^2 + v_j^2 + 2*s*v_i*v_j`
    have hsq : ∀ i j : Fin n,
        (if i = j then (0 : K)
         else ofInt K (intAbs (R i j)) *
           ((v i + ofInt K (sgn (R i j)) * v j) * (v i + ofInt K (sgn (R i j)) * v j))) =
        (if i = j then 0 else ofInt K (intAbs (R i j)) * (v i * v i)) +
        (if i = j then 0 else ofInt K (intAbs (R i j)) * (v j * v j)) +
        (if i = j then 0 else ofInt K (2 * R i j) * (v i * v j)) := by
      intro i j
      by_cases hij : i = j
      · simp only [hij, ite_true, add_zero]
      · simp only [hij, ite_false]
        let s := ofInt K (sgn (R i j))
        have hs2 : s * s = 1 := by dsimp only [s]; rw [← ofInt_mul, hsgn_sq, ofInt_one]
        have hexp : (v i + s * v j) * (v i + s * v j) =
            v i * v i + v j * v j + ofInt K 2 * s * (v i * v j) := by
          rw [OrdCommRing.left_distrib, right_distrib, right_distrib]
          have hcross : v i * (s * v j) + s * v j * v i = ofInt K 2 * s * (v i * v j) := by
            have h1 : v i * (s * v j) = s * (v i * v j) := by
              rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm (v i), OrdCommRing.mul_assoc]
            have h2 : s * v j * v i = s * (v i * v j) := by
              rw [OrdCommRing.mul_assoc, OrdCommRing.mul_comm (v j)]
            rw [h1, h2]
            have h1s : s * (v i * v j) = ofInt K 1 * (s * (v i * v j)) := by
              rw [ofInt_one, OrdCommRing.one_mul]
            conv => lhs; lhs; rw [h1s]
            conv => lhs; rhs; rw [h1s]
            rw [← right_distrib, ← ofInt_add, OrdCommRing.mul_assoc]; rfl
          have hsv2 : s * v j * (s * v j) = v j * v j := by
            calc s * v j * (s * v j)
                = s * (v j * (s * v j)) := OrdCommRing.mul_assoc _ _ _
              _ = s * ((s * v j) * v j) := by rw [OrdCommRing.mul_comm (v j)]
              _ = s * (s * (v j * v j)) := by rw [OrdCommRing.mul_assoc]
              _ = (s * s) * (v j * v j) := (OrdCommRing.mul_assoc _ _ _).symm
              _ = v j * v j := by rw [hs2, OrdCommRing.one_mul]
          rw [hsv2]
          calc v i * v i + s * v j * v i + (v i * (s * v j) + v j * v j)
              = v i * v i + (s * v j * v i + (v i * (s * v j) + v j * v j)) := OrdCommRing.add_assoc _ _ _
            _ = v i * v i + ((v i * (s * v j) + s * v j * v i) + v j * v j) := by
                congr 1; rw [← OrdCommRing.add_assoc, OrdCommRing.add_comm (s * v j * v i)]
            _ = v i * v i + (v j * v j + (v i * (s * v j) + s * v j * v i)) := by
                congr 1; rw [OrdCommRing.add_comm _ (v j * v j)]
            _ = v i * v i + v j * v j + ofInt K 2 * s * (v i * v j) := by
                rw [hcross, ← OrdCommRing.add_assoc]
        rw [hexp, OrdCommRing.left_distrib, OrdCommRing.left_distrib]
        congr 1
        dsimp only [s]
        calc ofInt K (intAbs (R i j)) * (ofInt K 2 * ofInt K (sgn (R i j)) * (v i * v j))
            = (ofInt K (intAbs (R i j)) * (ofInt K 2 * ofInt K (sgn (R i j)))) * (v i * v j) :=
              (OrdCommRing.mul_assoc _ _ _).symm
          _ = (ofInt K 2 * (ofInt K (intAbs (R i j)) * ofInt K (sgn (R i j)))) * (v i * v j) := by
              congr 1
              rw [← OrdCommRing.mul_assoc, OrdCommRing.mul_comm (ofInt K (intAbs (R i j))) (ofInt K 2),
                  OrdCommRing.mul_assoc]
          _ = ofInt K (2 * R i j) * (v i * v j) := by
              rw [← ofInt_mul, habs_sgn, ← ofInt_mul]
    have hsum_sq : finSum n (fun i => finSum n (fun j =>
          if i = j then 0
          else ofInt K (intAbs (R i j)) *
            ((v i + ofInt K (sgn (R i j)) * v j) * (v i + ofInt K (sgn (R i j)) * v j)))) =
        finSum n (fun i => finSum n (fun j => if i = j then 0 else ofInt K (intAbs (R i j)) * (v i * v i))) +
        finSum n (fun i => finSum n (fun j => if i = j then 0 else ofInt K (intAbs (R i j)) * (v j * v j))) +
        finSum n (fun i => finSum n (fun j => if i = j then 0 else ofInt K (2 * R i j) * (v i * v j))) := by
      have hi : ∀ i,
          finSum n (fun j => if i = j then 0
            else ofInt K (intAbs (R i j)) *
              ((v i + ofInt K (sgn (R i j)) * v j) * (v i + ofInt K (sgn (R i j)) * v j))) =
          finSum n (fun j => if i = j then 0 else ofInt K (intAbs (R i j)) * (v i * v i)) +
          finSum n (fun j => if i = j then 0 else ofInt K (intAbs (R i j)) * (v j * v j)) +
          finSum n (fun j => if i = j then 0 else ofInt K (2 * R i j) * (v i * v j)) := by
        intro i; rw [finSum_congr (hsq i), finSum_add, finSum_add]
      rw [finSum_congr hi, finSum_add, finSum_add]
    rw [hsum_sq]
    -- By symmetry of R, the two |R_ij| sums are equal!
    have hsym_abs :
        finSum n (fun i => finSum n (fun j => if i = j then 0 else ofInt K (intAbs (R i j)) * (v j * v j))) =
        finSum n (fun i => finSum n (fun j => if i = j then 0 else ofInt K (intAbs (R i j)) * (v i * v i))) := by
      rw [finSum_comm]
      apply finSum_congr; intro i
      apply finSum_congr; intro j
      by_cases hij : j = i
      · subst hij; simp
      · have hji : i ≠ j := fun h => hij h.symm
        simp only [hij, hji, ite_false, hsymm j i]
    rw [hsym_abs]
    -- Combine `margin` sum with `2 * |R_ij|` sum to get `∑_i 2 * R_ii * v_i^2`!
    have hdiag_comb :
        finSum n (fun i => ofInt K (2 * margin i) * (v i * v i)) +
        (finSum n (fun i => finSum n (fun j => if i = j then 0 else ofInt K (intAbs (R i j)) * (v i * v i))) +
         finSum n (fun i => finSum n (fun j => if i = j then 0 else ofInt K (intAbs (R i j)) * (v i * v i)))) =
        finSum n (fun i => ofInt K (2 * R i i) * (v i * v i)) := by
      rw [← finSum_add, ← finSum_add]
      apply finSum_congr; intro i
      have hfactor : finSum n (fun j => if i = j then (0 : K) else ofInt K (intAbs (R i j)) * (v i * v i)) =
          ofInt K (finSum n (fun j => if i = j then 0 else intAbs (R i j))) * (v i * v i) := by
        rw [← finSum_ofInt, ← finSum_mul_right]
        apply finSum_congr; intro j
        by_cases hij : i = j
        · simp [hij, ofInt_zero, zero_mul]
        · simp [hij]
      rw [hfactor, ← right_distrib, ← right_distrib, ← ofInt_add, ← ofInt_add]
      congr 2; dsimp only [margin]; omega
    rw [← OrdCommRing.add_assoc, hdiag_comb, ← finSum_add]
    -- Now `∑_i (2*R_ii*v_i^2 + ∑_{j≠i} 2*R_ij*v_i*v_j) = 2 * quadForm n R v`!
    unfold quadForm matVec
    rw [← finSum_mul_left]
    apply finSum_congr; intro i
    rw [← finSum_mul_left, ← finSum_mul_left]
    -- Split `j = i` out of `finSum n (fun j => 2 * R i j * (v i * v j))`
    have hsplit_i :
        finSum n (fun j => ofInt K 2 * (v i * (ofInt K (R i j) * v j))) =
        ofInt K (2 * R i i) * (v i * v i) +
        finSum n (fun j => if i = j then 0 else ofInt K (2 * R i j) * (v i * v j)) := by
      have hsingle : ofInt K (2 * R i i) * (v i * v i) =
          finSum n (fun j => if i = j then ofInt K (2 * R i j) * (v i * v j) else 0) := by
        rw [finSum_single i]
        · simp only [ite_true]
        · intro j hne; simp only [hne.symm, ite_false]
      rw [hsingle, ← finSum_add]
      apply finSum_congr; intro j
      by_cases hij : i = j
      · subst hij; simp only [ite_true, add_zero, ofInt_mul]
        rw [OrdCommRing.mul_assoc (ofInt K 2), ← OrdCommRing.mul_assoc (v i),
            OrdCommRing.mul_comm (v i), OrdCommRing.mul_assoc, ← OrdCommRing.mul_assoc]
      · simp only [hij, ite_false, OrdCommRing.zero_add, ofInt_mul]
        rw [OrdCommRing.mul_assoc (ofInt K 2), ← OrdCommRing.mul_assoc (v i),
            OrdCommRing.mul_comm (v i), OrdCommRing.mul_assoc, ← OrdCommRing.mul_assoc]
    exact hsplit_i
  -- Now both terms of `2 * quadForm n R v` are ≥ 0, and the first is strictly > 0 since v ≠ 0!
  have h1_pos : (0 : K) < finSum n (fun i => ofInt K (2 * margin i) * (v i * v i)) := by
    obtain ⟨i0, hi0⟩ := hv
    apply finSum_pos_of_nonneg_of_exists_pos
    · intro i
      exact mul_nonneg (ofInt_nonneg (by have := hdom i; dsimp only [margin]; omega)) (sq_nonneg _)
    · exact ⟨i0, OrdCommRing.mul_pos (ofInt_pos (by have := hdom i0; dsimp only [margin]; omega))
        (sq_pos_of_ne_zero hi0)⟩
  have h2_nonneg : (0 : K) ≤ finSum n (fun i => finSum n (fun j =>
      if i = j then 0
      else ofInt K (intAbs (R i j)) *
        ((v i + ofInt K (sgn (R i j)) * v j) * (v i + ofInt K (sgn (R i j)) * v j)))) := by
    apply finSum_nonneg; intro i
    apply finSum_nonneg; intro j
    by_cases hij : i = j
    · simp only [hij, ite_true]; exact OrdCommRing.le_refl 0
    · simp only [hij, ite_false]
      exact mul_nonneg (ofInt_nonneg (habs_nonneg _)) (sq_nonneg _)
  have h2pos := add_pos_of_pos_of_nonneg h1_pos h2_nonneg
  rw [← hident, ← mul_zero (ofInt K 2)] at h2pos
  exact lt_of_mul_lt_mul_left h2pos (ofInt_pos (by decide))

/-- Concrete $n = 32$ ($m = 4$) pure-integer separation:
    `-279 * ||v||^2 < 100 * (v^T A_32 v) < 279 * ||v||^2` for all nonzero `v ∈ K^{32}`. -/
theorem twisted_n32_rational_quadForm_bounds (v : Fin 32 → K) (hv : ∃ i, v i ≠ 0) :
    -(ofInt K 279 * normSq 32 v) < ofInt K 100 * quadForm 32 (twistedMat 4 (by decide)) v ∧
    ofInt K 100 * quadForm 32 (twistedMat 4 (by decide)) v < ofInt K 279 * normSq 32 v := by
  have hupper : ∀ u : Fin 32 → K, (∃ i, u i ≠ 0) →
      ofInt K 100 * quadForm 32 (twistedMat 4 (by decide)) u < ofInt K 279 * normSq 32 u := by
    intro u hu
    -- 160000 * (279 * ||u||^2 - 100 * u^T A u) = quadForm 32 c32Gram u + quadForm 32 R32 u > 0
    have hdecomp : ofInt K 160000 * (ofInt K 279 * normSq 32 u - ofInt K 100 * quadForm 32 (twistedMat 4 (by decide)) u) =
        quadForm 32 c32Gram u + quadForm 32 R32 u := by
      unfold quadForm matVec normSq
      rw [mul_sub, ← OrdCommRing.mul_assoc, ← ofInt_mul, ← OrdCommRing.mul_assoc, ← ofInt_mul]
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_sub, ← finSum_add]
      apply finSum_congr; intro i
      have hdiag : ofInt K (160000 * 279) * (u i * u i) =
          u i * finSum 32 (fun j => ofInt K (if i = j then 44640000 else 0) * u j) := by
        rw [finSum_single i]
        · simp only [ite_true, ← OrdCommRing.mul_assoc, OrdCommRing.mul_comm (u i)]; rfl
        · intro j hne; simp only [hne.symm, ite_false, ofInt_zero, zero_mul]
      rw [hdiag, ← OrdCommRing.mul_assoc, OrdCommRing.mul_comm (ofInt K (160000 * 100)) (u i),
          OrdCommRing.mul_assoc (u i)]
      conv => lhs; rhs; rhs; rw [← finSum_mul_left]
      rw [← mul_sub, ← OrdCommRing.left_distrib]
      congr 1
      rw [← finSum_sub, ← finSum_add]
      apply finSum_congr; intro j
      rw [← OrdCommRing.mul_assoc, ← ofInt_mul, ← sub_mul, ← right_distrib, ← ofInt_sub, ← ofInt_add]
      congr 2; unfold R32; omega
    have hpos : (0 : K) < ofInt K 160000 * (ofInt K 279 * normSq 32 u - ofInt K 100 * quadForm 32 (twistedMat 4 (by decide)) u) := by
      rw [hdecomp]
      exact add_pos_of_nonneg_of_pos (c32GramList_nonneg c32Cols u)
        (strict_diag_dom_quadForm_pos R32_symm R32_strict_diag_dom u hu)
    rw [← mul_zero (ofInt K 160000)] at hpos
    exact lt_of_sub_pos (lt_of_mul_lt_mul_left hpos (ofInt_pos (by decide)))
  refine ⟨?_, hupper v hv⟩
  -- Lower bound by anti-symmetry `applyPhi 4 _ v`!
  have hphi_ne : ∃ i, applyPhi 4 (by decide) v i ≠ 0 := by
    obtain ⟨j, hj⟩ := hv
    let i : Fin 32 := ⟨(j.val + 28) % 32, Nat.mod_lt _ (by decide)⟩
    refine ⟨i, ?_⟩
    unfold applyPhi
    have hidx : (i.val + 4) % 32 = j.val := by
      dsimp only [i]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : j.val + 28 + 4 = j.val + 32 := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have hvj : v ⟨(i.val + 4) % 32, Nat.mod_lt _ (by decide)⟩ = v j := by
      congr 1; exact Fin.ext hidx
    rw [hvj]
    intro h0
    have hsq : ofInt K (phiSign 32 i.val) * (ofInt K (phiSign 32 i.val) * v j) = 0 := by
      rw [h0, mul_zero]
    rw [← OrdCommRing.mul_assoc, ← ofInt_mul, phiSign_sq, ofInt_one, OrdCommRing.one_mul] at hsq
    exact hj hsq
  have hup := hupper (applyPhi 4 (by decide) v) hphi_ne
  rw [applyPhi_quad_form 4 (by decide) v, applyPhi_normSq 4 (by decide) v, mul_neg] at hup
  have hneg := neg_lt_neg hup
  rw [neg_neg] at hneg
  exact hneg

/-- **MAIN THEOREM 2 (Concrete $m = 4$, $n = 32$ Rational Separation Certificate)**:
    For every complex eigenvalue $\lambda = \alpha + i\beta$ of $A_{\tilde{\sigma}^{(8)}_4}$ on $C_{32}(1,2)$,
    $\beta = 0$ and $|\alpha| < \frac{279}{100}$ (stated without division as `-279 < 100 * α < 279`),
    while $\frac{279}{100} < r_*$ (stated as `279 < 100 * r_*`) for any root $r_* \ge 5/2$ of
    $x^4 - 2x^3 - 6x^2 + 12x - 4 = 0$. -/
theorem disproof_n32_rational {r : K}
    (hroot : fPoly r = 0) (hr : ofInt K 5 ≤ ofInt K 2 * r)
    {α β : K} {u w : Fin 32 → K}
    (hne : (∃ i, u i ≠ 0) ∨ (∃ i, w i ≠ 0))
    (hre : ∀ i, matVec 32 (twistedMat 4 (by decide)) u i = α * u i - β * w i)
    (him : ∀ i, matVec 32 (twistedMat 4 (by decide)) w i = β * u i + α * w i) :
    β = 0 ∧ -(ofInt K 279) < ofInt K 100 * α ∧ ofInt K 100 * α < ofInt K 279 ∧
    ofInt K 279 < ofInt K 100 * r := by
  have ⟨hβ0, hu_eig, hw_eig⟩ :=
    symm_complex_eigenvalue_is_real (twistedMat_symm 4 (by decide)) hne hre him
  have hsep := fPoly_root_gt_279_100 hroot hr
  have hbound_vec : ∀ v : Fin 32 → K, (∃ i, v i ≠ 0) →
      (∀ i, matVec 32 (twistedMat 4 (by decide)) v i = α * v i) →
      -(ofInt K 279) < ofInt K 100 * α ∧ ofInt K 100 * α < ofInt K 279 := by
    intro v hv heig
    have hq : quadForm 32 (twistedMat 4 (by decide)) v = α * normSq 32 v := by
      unfold quadForm normSq
      rw [← finSum_mul_left]
      apply finSum_congr; intro i
      rw [heig i, ← OrdCommRing.mul_assoc, OrdCommRing.mul_comm (v i), OrdCommRing.mul_assoc]
    have ⟨hlo, hhi⟩ := twisted_n32_rational_quadForm_bounds v hv
    rw [hq, ← OrdCommRing.mul_assoc] at hlo hhi
    rw [← neg_mul] at hlo
    have hn_pos := normSq_pos_of_ne_zero hv
    exact ⟨lt_of_mul_lt_mul_right hlo hn_pos, lt_of_mul_lt_mul_right hhi hn_pos⟩
  cases hne with
  | inl hu =>
    have ⟨h1, h2⟩ := hbound_vec u hu hu_eig
    exact ⟨hβ0, h1, h2, hsep⟩
  | inr hw =>
    have ⟨h1, h2⟩ := hbound_vec w hw hw_eig
    exact ⟨hβ0, h1, h2, hsep⟩

end OrdCommRingLemmas

/-! ## Section 8: Axiom Audit -/

#print axioms circAdj_irrefl
#print axioms circAdj_symm
#print axioms circNbr_distinct
#print axioms circAdj_iff_nbr
#print axioms twistedMat_symm
#print axioms twistedMat_valid_signing
#print axioms fPoly_strictMono
#print axioms fPoly_root_unique
#print axioms fPoly_root_bracket
#print axioms disproof_conjecture_28_all_m
#print axioms disproof_n32_rational

end SignedCirculantDisproof
