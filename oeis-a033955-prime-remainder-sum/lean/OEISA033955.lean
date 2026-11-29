/-
  Formal Proof of OEIS A033955 Conjecture (Alonso del Arte, Jul 27, 2026)
  ========================================================================

  OEIS A033955:
    a(n) = ∑_{k=1}^{n-1} (p_n mod p_k),
  where p_1 = 2, p_2 = 3, p_3 = 5, p_4 = 7, p_5 = 11, p_6 = 13, ... are the primes.

  Conjecture (Alonso del Arte, Jul 27, 2026):
    For all n > 6, a(n) > p_n.
  Corollary:
    n = 6 (with a(6) = 13 = p_6) is the unique index n ≥ 1 with a(n) = p_n.

  Proof Architecture (100% standalone pure Lean 4, zero Mathlib, zero sorry,
  zero native_decide, zero Real/log/exp; standard axioms only):
    1. Exact primality predicate `IsPrime` and verified decision procedure `isPrimeBool`.
    2. Constructive canonical 1-indexed prime sequence `nthPrime` (via Euclid's theorem
       and accessibility recursion), OEIS sequence `a`, and equivalence
       `a n = remSum (nthPrime n)`.
    3. Small primes p ∈ [17, 56] verified directly by kernel reduction (`decide`), and
       every integer N ∈ [57, 6401] covered by a 14-interval exponential 4-prime witness
       ladder (only 56 explicit primes certified by `decide`).
    4. Large odd primes p = 2m + 1 ≥ 6401 (m ≥ 3200):
       - Every prime q ∈ (m, 2m] satisfies q < p < 2q and is odd, so p mod q = p - q
         are distinct positive even integers; if there are r such primes,
         remSum(p) ≥ 2 + 4 + ... + 2r = r * (r + 1).
       - Erdős's 1932 elementary analysis of C(2m, m) in pure `Nat`:
           4^m ≤ (2m + 1) * C(2m, m),
           Θ(n) ≤ 4^(n - 1),
           v_p(C(2m, m)) via Legendre's formula (vanishing on (2m/3, m]),
         yielding 4^(m - ⌊2m/3⌋) ≤ (2m + 1) * (2m)^(⌊√(2m)⌋ + r) for all m ≥ 5.
       - Pure `Nat` induction showing (s + 1)^(24s + 12) < 4^(s^2) for all s ≥ 80,
         forcing r > s = ⌊√(2m)⌋ for all m ≥ 3200, hence
         remSum(p) ≥ r * (r + 1) ≥ (s + 1) * (s + 2) > 2m + 1 = p.
-/

namespace OEISA033955

/-! ## Section 1: List Sum, Product, Sorting, and Basic Helpers -/

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

theorem listSum_append (l1 l2 : List Nat) :
    listSum (l1 ++ l2) = listSum l1 + listSum l2 := by
  induction l1 with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]

theorem listProd_append (l1 l2 : List Nat) :
    listProd (l1 ++ l2) = listProd l1 * listProd l2 := by
  induction l1 with
  | nil => simp [listProd]
  | cons x xs ih => simp [listProd, ih, Nat.mul_assoc]

theorem listSum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    listSum (l.map f) ≤ listSum (l.map g) := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.map_cons, listSum]
    have hx : f x ≤ g x := h x (List.mem_cons_self ..)
    have hxs : listSum (xs.map f) ≤ listSum (xs.map g) :=
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem listProd_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    listProd (l.map f) ≤ listProd (l.map g) := by
  induction l with
  | nil => simp [listProd]
  | cons x xs ih =>
    simp only [List.map_cons, listProd]
    exact Nat.mul_le_mul (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem listProd_map_const {α : Type} (l : List α) (c : Nat) :
    listProd (l.map (fun _ => c)) = c ^ l.length := by
  induction l with
  | nil => simp [listProd]
  | cons x xs ih =>
    simp [listProd, ih, Nat.pow_succ, Nat.mul_comm]

theorem listSum_map_const_le {α : Type} (l : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ l, f x ≤ c) :
    listSum (l.map f) ≤ l.length * c := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.map_cons, listSum, List.length_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (xs.length * c) c]
    exact Nat.add_le_add hx hxs

theorem listSum_filter_le (l : List Nat) (P : Nat → Bool) (f : Nat → Nat) :
    listSum ((l.filter P).map f) ≤ listSum (l.map f) := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    cases hP : P x
    · simp [hP, listSum]; omega
    · simp [hP, listSum]; omega

theorem listProd_filter_split (l : List Nat) (P : Nat → Bool) (f : Nat → Nat) :
    listProd (l.map f) =
      listProd ((l.filter P).map f) * listProd ((l.filter (fun x => !(P x))).map f) := by
  induction l with
  | nil => simp [listProd]
  | cons x xs ih =>
    cases hP : P x
    · simp [hP, listProd]
      rw [ih, ← Nat.mul_assoc, Nat.mul_comm (f x) (listProd _), Nat.mul_assoc]
    · simp [hP, listProd]
      rw [ih, Nat.mul_assoc]

theorem listProd_pos (l : List Nat) (h : ∀ x ∈ l, 1 ≤ x) : 1 ≤ listProd l := by
  induction l with
  | nil => simp [listProd]
  | cons x xs ih =>
    simp only [listProd]
    exact Nat.mul_pos (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem listProd_filter_le (l : List Nat) (P : Nat → Bool) (f : Nat → Nat)
    (hpos : ∀ x ∈ l, 1 ≤ f x) :
    listProd ((l.filter P).map f) ≤ listProd (l.map f) := by
  rw [listProd_filter_split l P f]
  have h1 : 1 ≤ listProd ((l.filter (fun x => !(P x))).map f) := by
    apply listProd_pos
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact hpos x (List.mem_filter.mp hx).1
  calc listProd ((l.filter P).map f)
      = listProd ((l.filter P).map f) * 1 := (Nat.mul_one _).symm
    _ ≤ listProd ((l.filter P).map f) * listProd ((l.filter (fun x => !(P x))).map f) :=
        Nat.mul_le_mul_left _ h1

theorem listProd_eq_one {α : Type} (l : List α) (f : α → Nat)
    (h : ∀ x ∈ l, f x = 1) :
    listProd (l.map f) = 1 := by
  induction l with
  | nil => simp [listProd]
  | cons x xs ih =>
    simp [listProd, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

def StrictlyInc : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x < y) ∧ StrictlyInc xs

theorem strictlyInc_filter (l : List Nat) (P : Nat → Bool) (h : StrictlyInc l) :
    StrictlyInc (l.filter P) := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    rcases h with ⟨hhead, htail⟩
    cases hP : P x
    · simp [hP]
      exact ih htail
    · simp only [List.filter_cons, hP, ↓reduceIte, StrictlyInc]
      refine ⟨?_, ih htail⟩
      intro y hy
      exact hhead y (List.mem_filter.mp hy).1

theorem strictlyInc_append_singleton {l : List Nat} {x : Nat}
    (hl : StrictlyInc l) (hx : ∀ y ∈ l, y < x) :
    StrictlyInc (l ++ [x]) := by
  induction l with
  | nil => simp [StrictlyInc]
  | cons a as ih =>
    rcases hl with ⟨ha, has⟩
    simp only [List.cons_append, StrictlyInc]
    refine ⟨?_, ih has (fun y hy => hx y (List.mem_cons_of_mem a hy))⟩
    intro y hy
    rcases List.mem_append.mp hy with hy1 | hy2
    · exact ha y hy1
    · simp only [List.mem_singleton] at hy2
      subst hy2
      exact hx a (List.mem_cons_self ..)

theorem strictlyInc_range (n : Nat) : StrictlyInc (List.range n) := by
  induction n with
  | zero => simp [StrictlyInc]
  | succ k ih =>
    rw [List.range_succ]
    exact strictlyInc_append_singleton ih (fun y hy => List.mem_range.mp hy)

theorem strictlyInc_nodup {l : List Nat} (h : StrictlyInc l) : l.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases h with ⟨hhead, htail⟩
    rw [List.nodup_cons]
    refine ⟨?_, ih htail⟩
    intro hx
    have := hhead x hx
    omega

theorem strictlyInc_eq_of_mem_iff {l1 l2 : List Nat}
    (h1 : StrictlyInc l1) (h2 : StrictlyInc l2)
    (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b bs =>
      have := (hmem b).mpr (List.mem_cons_self ..)
      simp at this
  | cons a as ih =>
    cases l2 with
    | nil =>
      have := (hmem a).mp (List.mem_cons_self ..)
      simp at this
    | cons b bs =>
      rcases h1 with ⟨ha, has⟩
      rcases h2 with ⟨hb, hbs⟩
      have hab : a = b := by
        have ha2 : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self ..)
        have hb1 : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha2 with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp hb1 with rfl | hb_as
          · rfl
          · have := hb a ha_bs
            have := ha b hb_as
            omega
      subst hab
      congr 1
      apply ih has hbs
      intro x
      constructor
      · intro hx
        have hne : x ≠ a := by
          have := ha x hx
          omega
        have hx2 : x ∈ a :: bs := (hmem x).mp (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hx2 with rfl | h
        · exact False.elim (hne rfl)
        · exact h
      · intro hx
        have hne : x ≠ a := by
          have := hb x hx
          omega
        have hx1 : x ∈ a :: as := (hmem x).mpr (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hx1 with rfl | h
        · exact False.elim (hne rfl)
        · exact h

theorem listSum_sublist_le {l1 l2 : List Nat} (f : Nat → Nat)
    (h1 : StrictlyInc l1) (h2 : StrictlyInc l2)
    (hsub : ∀ x ∈ l1, x ∈ l2) :
    listSum (l1.map f) ≤ listSum (l2.map f) := by
  induction l1 generalizing l2 with
  | nil => simp [listSum]
  | cons a as ih =>
    rcases h1 with ⟨ha, has⟩
    induction l2 with
    | nil =>
      have := hsub a (List.mem_cons_self ..)
      simp at this
    | cons b bs ih2 =>
      rcases h2 with ⟨hb, hbs⟩
      have hab : b ≤ a := by
        rcases List.mem_cons.mp (hsub a (List.mem_cons_self ..)) with rfl | ha_bs
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (hb a ha_bs)
      by_cases heq : b = a
      · subst heq
        simp only [List.map_cons, listSum]
        have hsub' : ∀ x ∈ as, x ∈ bs := by
          intro x hx
          have hx_in := hsub x (List.mem_cons_of_mem b hx)
          rcases List.mem_cons.mp hx_in with rfl | h
          · have := ha x hx; omega
          · exact h
        have := ih has hbs hsub'
        omega
      · have hlt : b < a := by omega
        have hsub' : ∀ x ∈ a :: as, x ∈ bs := by
          intro x hx
          have hx_in := hsub x hx
          rcases List.mem_cons.mp hx_in with hxb | h
          · rcases List.mem_cons.mp hx with hxa | hxa
            · omega
            · have := ha x hxa; omega
          · exact h
        have hrec := ih2 hbs hsub'
        simp only [List.map_cons, listSum] at hrec ⊢
        omega

theorem listProd_mul_at {l : List Nat} {q : Nat} (f g : Nat → Nat)
    (hnodup : l.Nodup) (hq : q ∈ l)
    (heq_q : f q = q * g q)
    (heq_ne : ∀ p ∈ l, p ≠ q → f p = g p) :
    listProd (l.map f) = q * listProd (l.map g) := by
  induction l with
  | nil => simp at hq
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hx_not_in, hxs_nodup⟩
    rcases List.mem_cons.mp hq with hqx | hq_xs
    · subst hqx
      simp only [List.map_cons, listProd, heq_q]
      have hmap : xs.map f = xs.map g := by
        apply List.map_congr_left
        intro p hp
        apply heq_ne p (List.mem_cons_of_mem q hp)
        intro hpq
        subst hpq
        exact hx_not_in hp
      rw [hmap, Nat.mul_assoc]
    · have hxq : x ≠ q := by
        intro h; subst h; exact hx_not_in hq_xs
      simp only [List.map_cons, listProd]
      rw [heq_ne x (List.mem_cons_self ..) hxq]
      rw [ih hxs_nodup hq_xs (fun p hp hpq => heq_ne p (List.mem_cons_of_mem x hp) hpq)]
      rw [← Nat.mul_assoc, Nat.mul_comm (g x) q, Nat.mul_assoc]


/-! ## Section 2: Primality (`IsPrime`) and Verified Decider (`isPrimeBool`) -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def hasDivFrom (n d : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if n < d * d then false
    else if n % d == 0 then true
    else hasDivFrom n (d + 1) fuel

def isPrimeBool (n : Nat) : Bool :=
  decide (2 ≤ n) && !(hasDivFrom n 2 n)

theorem hasDivFrom_true {n d fuel : Nat} (hd : 2 ≤ d)
    (h : hasDivFrom n d fuel = true) :
    ∃ k, d ≤ k ∧ k * k ≤ n ∧ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [hasDivFrom] at h
  | succ f ih =>
    unfold hasDivFrom at h
    by_cases hlt : n < d * d
    · simp [hlt] at h
    · simp only [hlt, ↓reduceIte] at h
      by_cases hmod : n % d = 0
      · exact ⟨d, Nat.le_refl d, Nat.le_of_not_lt hlt, Nat.dvd_of_mod_eq_zero hmod⟩
      · have hbeq : (n % d == 0) = false := by
          cases hb : (n % d == 0)
          · rfl
          · exact False.elim (hmod (beq_iff_eq.mp hb))
        simp [hbeq] at h
        rcases ih (by omega) h with ⟨k, hk1, hk2, hk3⟩
        exact ⟨k, by omega, hk2, hk3⟩

theorem hasDivFrom_false {n d fuel : Nat}
    (hcov : n < (d + fuel) * (d + fuel))
    (h : hasDivFrom n d fuel = false) :
    ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    intro k hk1 hk2
    simp only [Nat.add_zero] at hcov
    have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
    omega
  | succ f ih =>
    unfold hasDivFrom at h
    by_cases hlt : n < d * d
    · intro k hk1 hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · simp only [hlt, ↓reduceIte] at h
      by_cases hmod : n % d = 0
      · have hbeq : (n % d == 0) = true := beq_iff_eq.mpr hmod
        simp [hbeq] at h
      · have hbeq : (n % d == 0) = false := by
          cases hb : (n % d == 0)
          · rfl
          · exact False.elim (hmod (beq_iff_eq.mp hb))
        simp [hbeq] at h
        intro k hk1 hk2 hdvd
        by_cases hkd : k = d
        · subst hkd
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · have hcov' : n < (d + 1 + f) * (d + 1 + f) := by
            have : d + 1 + f = d + (f + 1) := by omega
            rw [this]; exact hcov
          exact ih hcov' h k (by omega) hk2 hdvd

theorem isPrimeBool_iff (n : Nat) : isPrimeBool n = true ↔ IsPrime n := by
  unfold isPrimeBool
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with ⟨h2, hdiv⟩
    refine ⟨h2, ?_⟩
    intro d hdvd
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdn : d = n
      · exact Or.inr hdn
      · exfalso
        rcases hdvd with ⟨q, hq⟩
        have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hq; omega
        have hd2 : 2 ≤ d := by omega
        have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hq; omega
        have hq1 : q ≠ 1 := by intro h1; subst h1; simp at hq; exact hdn hq.symm
        have hq2 : 2 ≤ q := by omega
        have hcov : n < (2 + n) * (2 + n) := by
          calc n < 2 + n := by omega
            _ = (2 + n) * 1 := (Nat.mul_one _).symm
            _ ≤ (2 + n) * (2 + n) := Nat.mul_le_mul_left _ (by omega)
        have hnodiv := hasDivFrom_false hcov hdiv
        by_cases hdq : d ≤ q
        · exact hnodiv d hd2 (hq ▸ Nat.mul_le_mul_left d hdq) ⟨q, hq⟩
        · have hqd : q ≤ d := by omega
          exact hnodiv q hq2 (hq ▸ Nat.mul_comm d q ▸ Nat.mul_le_mul_left q hqd)
            ⟨d, by rw [Nat.mul_comm]; exact hq⟩
  · intro ⟨h2, hdiv⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    refine ⟨h2, ?_⟩
    cases hb : hasDivFrom n 2 n
    · rfl
    · exfalso
      rcases hasDivFrom_true (Nat.le_refl 2) hb with ⟨k, hk2, hkk, hkdvd⟩
      rcases hdiv k hkdvd with hk1 | hkn
      · omega
      · subst hkn
        have : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
        omega

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  rcases hp.2 (p.gcd a) (Nat.gcd_dvd_left p a) with h1 | hp'
  · exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left h1 h)
  · exact Or.inl (hp' ▸ Nat.gcd_dvd_right p a)

theorem IsPrime.dvd_listProd {p : Nat} {l : List Nat} (hp : IsPrime p)
    (h : p ∣ listProd l) : ∃ x ∈ l, p ∣ x := by
  induction l with
  | nil =>
    simp [listProd] at h
    have h2 := hp.1
    omega
  | cons a as ih =>
    simp only [listProd] at h
    rcases hp.dvd_mul h with ha | has
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · rcases ih has with ⟨x, hx, hpx⟩
      exact ⟨x, List.mem_cons_of_mem a hx, hpx⟩

theorem IsPrime.odd_of_gt_two {p : Nat} (hp : IsPrime p) (hgt : 2 < p) : p % 2 = 1 := by
  by_cases hmod : p % 2 = 1
  · exact hmod
  · exfalso
    have heven : p % 2 = 0 := by omega
    have h2dvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero heven
    rcases hp.2 2 h2dvd with h1 | h2 <;> omega

theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases hb : isPrimeBool n
    · unfold isPrimeBool at hb
      have h2t : decide (2 ≤ n) = true := decide_eq_true hn
      simp only [h2t, Bool.true_and, Bool.not_eq_false'] at hb
      rcases hasDivFrom_true (Nat.le_refl 2) hb with ⟨k, hk2, hkk, hkdvd⟩
      have hkn : k < n := by
        have : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
        omega
      rcases ih k hkn hk2 with ⟨p, hpp, hpk⟩
      exact ⟨p, hpp, Nat.dvd_trans hpk hkdvd⟩
    · exact ⟨n, (isPrimeBool_iff n).mp hb, Nat.dvd_refl n⟩


/-! ## Section 3: Factorial, Euclid's Theorem, Canonical `nthPrime`, and OEIS A033955 -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 1 ≤ fact n := by
  induction n with
  | zero => simp [fact]
  | succ k ih =>
    simp only [fact]
    exact Nat.mul_pos (by omega) ih

theorem dvd_fact {d n : Nat} (hd1 : 1 ≤ d) (hdn : d ≤ n) : d ∣ fact n := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [fact]
    by_cases h : d = k + 1
    · rw [h]; exact Nat.dvd_mul_right (k + 1) (fact k)
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left (fact k) (k + 1))

theorem prime_dvd_fact_iff {p n : Nat} (hp : IsPrime p) : p ∣ fact n ↔ p ≤ n := by
  constructor
  · intro h
    induction n with
    | zero =>
      simp [fact] at h
      have h2 := hp.1
      omega
    | succ k ih =>
      simp only [fact] at h
      rcases hp.dvd_mul h with h1 | h2
      · exact Nat.le_of_dvd (by omega) h1
      · have := ih h2; omega
  · intro h
    exact dvd_fact (by have := hp.1; omega) h

theorem exists_prime_ge (k : Nat) : ∃ p, k ≤ p ∧ IsPrime p := by
  have hge2 : 2 ≤ fact k + 1 := by have := fact_pos k; omega
  rcases exists_prime_dvd hge2 with ⟨p, hp, hpdvd⟩
  refine ⟨p, ?_, hp⟩
  by_cases hkp : k ≤ p
  · exact hkp
  · exfalso
    have hpk : p ≤ k := by omega
    have hpf : p ∣ fact k := dvd_fact (by have := hp.1; omega) hpk
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hpf).mp hpdvd
    have hle := Nat.le_of_dvd (by omega) hp1
    have h2 := hp.1
    omega

-- Constructive least-witness search using `Acc` (zero Classical.choice!)
private def findRel (P : Nat → Bool) (y x : Nat) : Prop :=
  y = x + 1 ∧ P x = false

private theorem acc_findRel {P : Nat → Bool} {m n : Nat} (hnm : n ≤ m) (hm : P m = true) :
    Acc (findRel P) n := by
  have haux : ∀ d n, n + d = m → Acc (findRel P) n := by
    intro d
    induction d with
    | zero =>
      intro n hn
      have hne : n = m := by omega
      subst hne
      refine Acc.intro n ?_
      intro y ⟨_, hfalse⟩
      rw [hm] at hfalse
      contradiction
    | succ d ih =>
      intro n hn
      refine Acc.intro n ?_
      intro y ⟨hy, _⟩
      subst hy
      exact ih (n + 1) (by omega)
  exact haux (m - n) n (by omega)

private def findLeastAcc (P : Nat → Bool) (n : Nat) (hacc : Acc (findRel P) n) :
    { m : Nat // n ≤ m ∧ P m = true ∧ ∀ k, n ≤ k → k < m → P k = false } :=
  Acc.rec
    (motive := fun x _ =>
      { m : Nat // x ≤ m ∧ P m = true ∧ ∀ k, x ≤ k → k < m → P k = false })
    (fun x _ ih =>
      match hPx : P x with
      | true => ⟨x, Nat.le_refl x, hPx, fun _ h1 h2 => by omega⟩
      | false =>
        let r := ih (x + 1) ⟨rfl, hPx⟩
        ⟨r.val, by have := r.property.1; omega, r.property.2.1, fun k hk1 hk2 => by
          by_cases hkx : k = x
          · subst hkx; exact hPx
          · exact r.property.2.2 k (by omega) hk2⟩)
    hacc

def findLeastFrom (P : Nat → Bool) (n : Nat) (hex : ∃ m, n ≤ m ∧ P m = true) :
    { m : Nat // n ≤ m ∧ P m = true ∧ ∀ k, n ≤ k → k < m → P k = false } :=
  findLeastAcc P n (by
    rcases hex with ⟨m, hnm, hm⟩
    exact acc_findRel hnm hm)

def nextPrime (k : Nat) : Nat :=
  (findLeastFrom isPrimeBool (k + 1) (by
    rcases exists_prime_ge (k + 1) with ⟨p, hp1, hp2⟩
    exact ⟨p, hp1, (isPrimeBool_iff p).mpr hp2⟩)).val

theorem nextPrime_gt (k : Nat) : k < nextPrime k := by
  have h := (findLeastFrom isPrimeBool (k + 1) (by
    rcases exists_prime_ge (k + 1) with ⟨p, hp1, hp2⟩
    exact ⟨p, hp1, (isPrimeBool_iff p).mpr hp2⟩)).property.1
  unfold nextPrime
  omega

theorem nextPrime_prime (k : Nat) : IsPrime (nextPrime k) := by
  have h := (findLeastFrom isPrimeBool (k + 1) (by
    rcases exists_prime_ge (k + 1) with ⟨p, hp1, hp2⟩
    exact ⟨p, hp1, (isPrimeBool_iff p).mpr hp2⟩)).property.2.1
  exact (isPrimeBool_iff (nextPrime k)).mp h

theorem nextPrime_le_of_prime {k p : Nat} (hkp : k < p) (hp : IsPrime p) :
    nextPrime k ≤ p := by
  by_cases hle : nextPrime k ≤ p
  · exact hle
  · exfalso
    have hmin := (findLeastFrom isPrimeBool (k + 1) (by
      rcases exists_prime_ge (k + 1) with ⟨q, hq1, hq2⟩
      exact ⟨q, hq1, (isPrimeBool_iff q).mpr hq2⟩)).property.2.2
    have hfalse : isPrimeBool p = false := hmin p (by omega) (by unfold nextPrime at hle; omega)
    have htrue : isPrimeBool p = true := (isPrimeBool_iff p).mpr hp
    rw [htrue] at hfalse
    contradiction

theorem nextPrime_eq {k p : Nat} (hkp : k < p) (hp : IsPrime p)
    (hnone : ∀ q, k < q → q < p → ¬ IsPrime q) :
    nextPrime k = p := by
  have hle := nextPrime_le_of_prime hkp hp
  have hgt := nextPrime_gt k
  have hnp := nextPrime_prime k
  by_cases heq : nextPrime k = p
  · exact heq
  · exact False.elim (hnone (nextPrime k) hgt (by omega) hnp)

/-- Canonical 1-indexed n-th prime: `nthPrime 1 = 2`, `nthPrime 2 = 3`, ... -/
def nthPrime : Nat → Nat
  | 0 => 0
  | 1 => 2
  | n + 2 => nextPrime (nthPrime (n + 1))

theorem nthPrime_prime {n : Nat} (hn : 1 ≤ n) : IsPrime (nthPrime n) := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => exact (isPrimeBool_iff 2).mp (by decide)
    | succ m => exact nextPrime_prime (nthPrime (m + 1))

theorem nthPrime_lt_succ {n : Nat} (hn : 1 ≤ n) : nthPrime n < nthPrime (n + 1) := by
  cases n with
  | zero => omega
  | succ k => exact nextPrime_gt (nthPrime (k + 1))

theorem nthPrime_strictMono {i j : Nat} (hi : 1 ≤ i) (hij : i < j) :
    nthPrime i < nthPrime j := by
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases h : i = k
    · subst h; exact nthPrime_lt_succ hi
    · exact Nat.lt_trans (ih (by omega)) (nthPrime_lt_succ (by omega))

theorem nthPrime_mem_le {k p : Nat} (hk : 1 ≤ k) (hp : IsPrime p) (hle : p ≤ nthPrime k) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ nthPrime j = p := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [nthPrime] at hle
      have h2 := hp.1
      exact ⟨1, Nat.le_refl 1, Nat.le_refl 1, by simp [nthPrime]; omega⟩
    | succ r =>
      by_cases h : p ≤ nthPrime (r + 1)
      · rcases ih (by omega) h with ⟨j, hj1, hj2, hjeq⟩
        exact ⟨j, hj1, by omega, hjeq⟩
      · have hgt : nthPrime (r + 1) < p := by omega
        have hle' : nthPrime (r + 2) ≤ p := nextPrime_le_of_prime hgt hp
        have hle_eq : p ≤ nthPrime (r + 2) := hle
        exact ⟨r + 2, by omega, Nat.le_refl _, by omega⟩

/-- Exact OEIS A033955 definition: `a(n) = ∑_{k=1}^{n-1} (p_n mod p_k)`. -/
def a (n : Nat) : Nat :=
  listSum ((List.range (n - 1)).map (fun k => nthPrime n % nthPrime (k + 1)))

/-- Sum of remainders `N mod q` over all primes `q < N`. -/
def remSum (N : Nat) : Nat :=
  listSum (((List.range N).filter isPrimeBool).map (fun q => N % q))

theorem primes_lt_nthPrime_eq (n : Nat) (hn : 1 ≤ n) :
    (List.range (n - 1)).map (fun k => nthPrime (k + 1)) =
      (List.range (nthPrime n)).filter isPrimeBool := by
  apply strictlyInc_eq_of_mem_iff
  · have haux : ∀ m, StrictlyInc ((List.range m).map (fun k => nthPrime (k + 1))) := by
      intro m
      induction m with
      | zero => simp [StrictlyInc]
      | succ t ih =>
        rw [List.range_succ, List.map_append, List.map_singleton]
        apply strictlyInc_append_singleton ih
        intro y hy
        rcases List.mem_map.mp hy with ⟨k, hk, rfl⟩
        exact nthPrime_strictMono (by omega) (by have := List.mem_range.mp hk; omega)
    exact haux (n - 1)
  · exact strictlyInc_filter _ _ (strictlyInc_range _)
  · intro x
    constructor
    · intro hx
      rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
      have hkr := List.mem_range.mp hk
      rw [List.mem_filter, List.mem_range]
      exact ⟨nthPrime_strictMono (by omega) (by omega),
             (isPrimeBool_iff _).mpr (nthPrime_prime (by omega))⟩
    · intro hx
      rw [List.mem_filter, List.mem_range] at hx
      rcases hx with ⟨hlt, hpb⟩
      have hp : IsPrime x := (isPrimeBool_iff x).mp hpb
      rcases nthPrime_mem_le hn hp (Nat.le_of_lt hlt) with ⟨j, hj1, hj2, rfl⟩
      have hjlt : j < n := by
        by_cases hjn : j = n
        · subst hjn; omega
        · omega
      exact List.mem_map.mpr ⟨j - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩

theorem a_eq_remSum {n : Nat} (hn : 1 ≤ n) : a n = remSum (nthPrime n) := by
  unfold a remSum
  have h := primes_lt_nthPrime_eq n hn
  rw [← h, List.map_map]
  rfl

-- Exact initial values of `nthPrime` for n = 1..7
theorem nthPrime_1 : nthPrime 1 = 2 := rfl

theorem nthPrime_2 : nthPrime 2 = 3 := by
  change nextPrime 2 = 3
  apply nextPrime_eq (by decide) ((isPrimeBool_iff 3).mp (by decide))
  intro q h1 h2; omega

theorem nthPrime_3 : nthPrime 3 = 5 := by
  change nextPrime (nthPrime 2) = 5
  rw [nthPrime_2]
  apply nextPrime_eq (by decide) ((isPrimeBool_iff 5).mp (by decide))
  intro q h1 h2 hp
  have hq4 : q = 4 := by omega
  subst hq4
  have := (isPrimeBool_iff 4).mpr hp
  contradiction

theorem nthPrime_4 : nthPrime 4 = 7 := by
  change nextPrime (nthPrime 3) = 7
  rw [nthPrime_3]
  apply nextPrime_eq (by decide) ((isPrimeBool_iff 7).mp (by decide))
  intro q h1 h2 hp
  have hq6 : q = 6 := by omega
  subst hq6
  have := (isPrimeBool_iff 6).mpr hp
  contradiction

theorem nthPrime_5 : nthPrime 5 = 11 := by
  change nextPrime (nthPrime 4) = 11
  rw [nthPrime_4]
  apply nextPrime_eq (by decide) ((isPrimeBool_iff 11).mp (by decide))
  intro q h1 h2 hp
  have hb := (isPrimeBool_iff q).mpr hp
  have : q = 8 ∨ q = 9 ∨ q = 10 := by omega
  rcases this with rfl | rfl | rfl <;> contradiction

theorem nthPrime_6 : nthPrime 6 = 13 := by
  change nextPrime (nthPrime 5) = 13
  rw [nthPrime_5]
  apply nextPrime_eq (by decide) ((isPrimeBool_iff 13).mp (by decide))
  intro q h1 h2 hp
  have hq12 : q = 12 := by omega
  subst hq12
  have := (isPrimeBool_iff 12).mpr hp
  contradiction

theorem nthPrime_7 : nthPrime 7 = 17 := by
  change nextPrime (nthPrime 6) = 17
  rw [nthPrime_6]
  apply nextPrime_eq (by decide) ((isPrimeBool_iff 17).mp (by decide))
  intro q h1 h2 hp
  have hb := (isPrimeBool_iff q).mpr hp
  have : q = 14 ∨ q = 15 ∨ q = 16 := by omega
  rcases this with rfl | rfl | rfl <;> contradiction

theorem a_1 : a 1 = 0 := by rw [a_eq_remSum (by omega), nthPrime_1]; decide
theorem a_2 : a 2 = 1 := by rw [a_eq_remSum (by omega), nthPrime_2]; decide
theorem a_3 : a 3 = 3 := by rw [a_eq_remSum (by omega), nthPrime_3]; decide
theorem a_4 : a 4 = 4 := by rw [a_eq_remSum (by omega), nthPrime_4]; decide
theorem a_5 : a 5 = 8 := by rw [a_eq_remSum (by omega), nthPrime_5]; decide
theorem a_6 : a 6 = 13 := by rw [a_eq_remSum (by omega), nthPrime_6]; decide


/-! ## Section 4: Small Primes [17, 56] and 14-Interval 4-Prime Ladder [57, 6401] -/

theorem mod_eq_sub_of_lt_two_mul {N q : Nat} (hqN : q < N) (hN2q : N < 2 * q) :
    N % q = N - q := by
  have hq0 : 0 < q := by omega
  have hdm := Nat.div_add_mod N q
  have hmlt := Nat.mod_lt N hq0
  have hdiv : N / q = 1 := by
    match hd : N / q with
    | 0 => rw [hd, Nat.mul_zero] at hdm; omega
    | 1 => rfl
    | k + 2 =>
      rw [hd] at hdm
      change q * (k + 2) + N % q = N at hdm
      have hge : 2 * q ≤ q * (k + 2) := by
        rw [Nat.mul_comm 2 q]; exact Nat.mul_le_mul_left q (by omega)
      omega
  rw [hdiv, Nat.mul_one] at hdm
  omega

theorem remSum_gt_of_four_primes (N q1 q2 q3 q4 : Nat)
    (hp1 : isPrimeBool q1 = true) (hp2 : isPrimeBool q2 = true)
    (hp3 : isPrimeBool q3 = true) (hp4 : isPrimeBool q4 = true)
    (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4) (h4N : q4 < N)
    (h2q1 : N < 2 * q1) (hsum : q1 + q2 + q3 + q4 < 3 * N) :
    N < remSum N := by
  have hsub : listSum ([q1, q2, q3, q4].map (fun q => N % q)) ≤ remSum N := by
    unfold remSum
    apply listSum_sublist_le
    · simp [StrictlyInc]; omega
    · exact strictlyInc_filter _ _ (strictlyInc_range _)
    · intro x hx
      rw [List.mem_filter, List.mem_range]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨by omega, hp1⟩
      · exact ⟨by omega, hp2⟩
      · exact ⟨by omega, hp3⟩
      · exact ⟨by omega, hp4⟩
  have hm1 : N % q1 = N - q1 := mod_eq_sub_of_lt_two_mul (by omega) (by omega)
  have hm2 : N % q2 = N - q2 := mod_eq_sub_of_lt_two_mul (by omega) (by omega)
  have hm3 : N % q3 = N - q3 := mod_eq_sub_of_lt_two_mul (by omega) (by omega)
  have hm4 : N % q4 = N - q4 := mod_eq_sub_of_lt_two_mul (by omega) (by omega)
  simp only [List.map_cons, List.map_nil, listSum, hm1, hm2, hm3, hm4] at hsub
  omega

def checkSmallRange : Bool :=
  (List.range 57).all (fun p =>
    if 17 ≤ p && isPrimeBool p then decide (p < remSum p) else true)

theorem checkSmallRange_true : checkSmallRange = true := by decide

theorem remSum_gt_small_primes {p : Nat} (hp : IsPrime p) (h17 : 17 ≤ p) (h56 : p ≤ 56) :
    p < remSum p := by
  have h := List.all_eq_true.mp checkSmallRange_true p (List.mem_range.mpr (by omega))
  have hpb : isPrimeBool p = true := (isPrimeBool_iff p).mpr hp
  simp only [h17, decide_true, hpb, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h
  exact h

theorem remSum_gt_ladder {N : Nat} (hlo : 57 ≤ N) (hhi : N ≤ 6401) : N < remSum N := by
  by_cases h1 : N ≤ 73
  · exact remSum_gt_of_four_primes N 37 41 43 47 (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h2 : N ≤ 86
  · exact remSum_gt_of_four_primes N 47 53 59 61 (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h3 : N ≤ 116
  · exact remSum_gt_of_four_primes N 59 61 67 71 (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h4 : N ≤ 152
  · exact remSum_gt_of_four_primes N 79 83 89 97 (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h5 : N ≤ 206
  · exact remSum_gt_of_four_primes N 107 109 113 127 (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h6 : N ≤ 296
  · exact remSum_gt_of_four_primes N 149 151 157 163 (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h7 : N ≤ 416
  · exact remSum_gt_of_four_primes N 211 223 227 229 (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h8 : N ≤ 610
  · exact remSum_gt_of_four_primes N 307 311 313 317 (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h9 : N ≤ 890
  · exact remSum_gt_of_four_primes N 449 457 461 463 (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h10 : N ≤ 1307
  · exact remSum_gt_of_four_primes N 659 661 673 677 (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h11 : N ≤ 1936
  · exact remSum_gt_of_four_primes N 971 977 983 991 (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h12 : N ≤ 2878
  · exact remSum_gt_of_four_primes N 1447 1451 1453 1459 (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h13 : N ≤ 4283
  · exact remSum_gt_of_four_primes N 2143 2153 2161 2179 (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact remSum_gt_of_four_primes N 3203 3209 3217 3221 (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)


/-! ## Section 5: Binomial Coefficients and Primorial Bound Θ(n) ≤ 4^(n-1) -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [choose]
      rw [ih (k := k') (by omega), ih (k := k' + 1) (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose]
    rw [ih, choose_eq_zero_of_lt (n := n) (k := n + 1) (by omega)]

theorem choose_mul_fact {n k : Nat} (hk : k ≤ n) :
    choose n k * fact k * fact (n - k) = fact n := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    cases k with
    | zero => simp [choose, fact]
    | succ k' =>
      by_cases h : k' = n
      · subst h; simp [choose_self, fact]
      · have hkn : k' ≤ n := by omega
        have hkn1 : k' + 1 ≤ n := by omega
        have h1 := ih hkn
        have h2 := ih hkn1
        have hsub : n - k' = (n - (k' + 1)) + 1 := by omega
        have hsub2 : n + 1 - (k' + 1) = n - k' := by omega
        have hfact_sub : fact (n - k') = (n - k') * fact (n - (k' + 1)) := by
          conv => lhs; rw [hsub, fact, ← hsub]
        rw [hsub2, choose]
        calc (choose n k' + choose n (k' + 1)) * fact (k' + 1) * fact (n - k')
            = choose n k' * fact (k' + 1) * fact (n - k') +
              choose n (k' + 1) * fact (k' + 1) * fact (n - k') := by
              rw [Nat.add_mul, Nat.add_mul]
          _ = (k' + 1) * (choose n k' * fact k' * fact (n - k')) +
              (n - k') * (choose n (k' + 1) * fact (k' + 1) * fact (n - (k' + 1))) := by
              congr 1
              · rw [fact]; ac_rfl
              · rw [hfact_sub]; ac_rfl
          _ = (k' + 1) * fact n + (n - k') * fact n := by rw [h1, h2]
          _ = (k' + 1 + (n - k')) * fact n := (Nat.add_mul ..).symm
          _ = (n + 1) * fact n := by congr 1; omega
          _ = fact (n + 1) := rfl

theorem choose_symm {n k : Nat} (hk : k ≤ n) : choose n (n - k) = choose n k := by
  have h1 := choose_mul_fact hk
  have h2 := choose_mul_fact (n := n) (k := n - k) (by omega)
  have hsub : n - (n - k) = k := by omega
  rw [hsub] at h2
  have hpos : 0 < fact k * fact (n - k) := Nat.mul_pos (fact_pos k) (fact_pos (n - k))
  have heq : choose n (n - k) * (fact k * fact (n - k)) =
             choose n k * (fact k * fact (n - k)) := by
    calc choose n (n - k) * (fact k * fact (n - k))
        = choose n (n - k) * fact (n - k) * fact k := by ac_rfl
      _ = fact n := h2
      _ = choose n k * fact k * fact (n - k) := h1.symm
      _ = choose n k * (fact k * fact (n - k)) := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right hpos heq

theorem sum_choose_eq_pow (n : Nat) :
    listSum ((List.range (n + 1)).map (choose n)) = 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hsplit : ∀ m,
        listSum ((List.range (m + 1)).map (choose (n + 1))) =
          listSum ((List.range m).map (choose n)) +
          listSum ((List.range (m + 1)).map (choose n)) := by
      intro m
      induction m with
      | zero => simp [listSum, choose]
      | succ k ihk =>
        have hL : listSum ((List.range (k + 2)).map (choose (n + 1))) =
            listSum ((List.range (k + 1)).map (choose (n + 1))) + choose (n + 1) (k + 1) := by
          rw [List.range_succ, List.map_append, List.map_singleton, listSum_append]
          simp [listSum]
        have hR1 : listSum ((List.range (k + 1)).map (choose n)) =
            listSum ((List.range k).map (choose n)) + choose n k := by
          rw [List.range_succ, List.map_append, List.map_singleton, listSum_append]
          simp [listSum]
        have hR2 : listSum ((List.range (k + 2)).map (choose n)) =
            listSum ((List.range (k + 1)).map (choose n)) + choose n (k + 1) := by
          rw [List.range_succ, List.map_append, List.map_singleton, listSum_append]
          simp [listSum]
        rw [hL, ihk, hR2, hR1]
        simp only [choose]
        omega
    have h := hsplit (n + 1)
    have hlast : listSum ((List.range (n + 2)).map (choose n)) =
        listSum ((List.range (n + 1)).map (choose n)) := by
      rw [List.range_succ, List.map_append, List.map_singleton, listSum_append]
      simp [listSum, choose_eq_zero_of_lt (n := n) (k := n + 1) (by omega)]
    rw [h, hlast, ih, Nat.pow_succ]
    omega

theorem choose_succ_mul (n k : Nat) (hk : k < n) :
    choose n (k + 1) * (k + 1) = choose n k * (n - k) := by
  have h1 := choose_mul_fact (n := n) (k := k) (by omega)
  have h2 := choose_mul_fact (n := n) (k := k + 1) (by omega)
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have hfact_sub : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
    conv => lhs; rw [hsub, fact, ← hsub]
  have hpos : 0 < fact k * fact (n - (k + 1)) :=
    Nat.mul_pos (fact_pos k) (fact_pos (n - (k + 1)))
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc choose n (k + 1) * (k + 1) * (fact k * fact (n - (k + 1)))
      = choose n (k + 1) * ((k + 1) * fact k) * fact (n - (k + 1)) := by ac_rfl
    _ = choose n (k + 1) * fact (k + 1) * fact (n - (k + 1)) := rfl
    _ = fact n := h2
    _ = choose n k * fact k * fact (n - k) := h1.symm
    _ = choose n k * fact k * ((n - k) * fact (n - (k + 1))) := by rw [hfact_sub]
    _ = choose n k * (n - k) * (fact k * fact (n - (k + 1))) := by ac_rfl

private theorem choose_le_central_of_le (m : Nat) :
    ∀ d j, j + d = m → choose (2 * m) j ≤ choose (2 * m) m := by
  intro d
  induction d with
  | zero =>
    intro j hd
    have hjm : j = m := by omega
    rw [hjm]
    exact Nat.le_refl _
  | succ d ih =>
    intro j hd
    have hmul := choose_succ_mul (2 * m) j (by omega)
    have hcmp : j + 1 ≤ 2 * m - j := by omega
    have hstep : choose (2 * m) j ≤ choose (2 * m) (j + 1) := by
      have : choose (2 * m) j * (j + 1) ≤ choose (2 * m) (j + 1) * (j + 1) := by
        rw [hmul]; exact Nat.mul_le_mul_left _ hcmp
      exact Nat.le_of_mul_le_mul_right this (by omega)
    exact Nat.le_trans hstep (ih (j + 1) (by omega))

theorem choose_le_central (m k : Nat) : choose (2 * m) k ≤ choose (2 * m) m := by
  by_cases hgt : 2 * m < k
  · rw [choose_eq_zero_of_lt hgt]; exact Nat.zero_le _
  · by_cases hle : k ≤ m
    · exact choose_le_central_of_le m (m - k) k (by omega)
    · rw [← choose_symm (n := 2 * m) (k := k) (by omega)]
      exact choose_le_central_of_le m (m - (2 * m - k)) (2 * m - k) (by omega)

theorem four_pow_le_central (m : Nat) :
    4 ^ m ≤ (2 * m + 1) * choose (2 * m) m := by
  have hpow : 4 ^ m = 2 ^ (2 * m) := by
    rw [Nat.pow_mul]
  rw [hpow, ← sum_choose_eq_pow (2 * m)]
  have hle := listSum_map_const_le (List.range (2 * m + 1)) (choose (2 * m)) (choose (2 * m) m)
    (fun k _ => choose_le_central m k)
  simpa [List.length_range] using hle

theorem choose_odd_le_four_pow (k : Nat) : choose (2 * k + 1) k ≤ 4 ^ k := by
  have hsum := sum_choose_eq_pow (2 * k + 1)
  have htwo : choose (2 * k + 1) k + choose (2 * k + 1) (k + 1) ≤
      listSum ((List.range (2 * k + 2)).map (choose (2 * k + 1))) := by
    have hsub := listSum_sublist_le (l1 := [k, k + 1]) (l2 := List.range (2 * k + 2))
      (choose (2 * k + 1))
      (by simp [StrictlyInc])
      (strictlyInc_range _)
      (by
        intro x hx
        rw [List.mem_range]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> omega)
    simpa [listSum] using hsub
  have hsym : choose (2 * k + 1) (k + 1) = choose (2 * k + 1) k := by
    have := choose_symm (n := 2 * k + 1) (k := k) (by omega)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub] at this; exact this
  have hpow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [Nat.pow_succ, Nat.pow_mul, Nat.mul_comm]
  rw [hsym, hsum, hpow] at htwo
  omega

def primorial (n : Nat) : Nat :=
  listProd ((List.range (n + 1)).filter isPrimeBool)

theorem coprime_primes_dvd_of_all_dvd {l : List Nat} {M : Nat}
    (hnodup : l.Nodup)
    (hprime : ∀ p ∈ l, IsPrime p)
    (hdvd : ∀ p ∈ l, p ∣ M) :
    listProd l ∣ M := by
  induction l with
  | nil => simp [listProd]
  | cons p ps ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hp_not_in, hps_nodup⟩
    have hp : IsPrime p := hprime p (List.mem_cons_self ..)
    have hps_dvd : listProd ps ∣ M :=
      ih hps_nodup (fun q hq => hprime q (List.mem_cons_of_mem p hq))
        (fun q hq => hdvd q (List.mem_cons_of_mem p hq))
    have hp_dvd : p ∣ M := hdvd p (List.mem_cons_self ..)
    have hcop : Nat.Coprime p (listProd ps) := by
      rcases hp.2 (p.gcd (listProd ps)) (Nat.gcd_dvd_left p _) with h1 | hpeq
      · exact h1
      · exfalso
        have hpd : p ∣ listProd ps := hpeq ▸ Nat.gcd_dvd_right p _
        rcases hp.dvd_listProd hpd with ⟨q, hq_in, hpq⟩
        have hq : IsPrime q := hprime q (List.mem_cons_of_mem p hq_in)
        rcases hq.2 p hpq with hp1 | hpqeq
        · have := hp.1; omega
        · subst hpqeq; exact hp_not_in hq_in
    rcases hp_dvd with ⟨a, ha⟩
    have hps_dvd_a : listProd ps ∣ a := by
      have : listProd ps ∣ p * a := ha ▸ hps_dvd
      exact Nat.Coprime.dvd_of_dvd_mul_left hcop.symm this
    rcases hps_dvd_a with ⟨b, hb⟩
    exact ⟨b, by simp only [listProd]; rw [ha, hb]; ac_rfl⟩

theorem primorial_split {a b : Nat} (hab : a ≤ b) :
    primorial b = primorial a *
      listProd ((List.range (b + 1)).filter (fun q => decide (a < q) && isPrimeBool q)) := by
  unfold primorial
  have h1 := listProd_filter_split ((List.range (b + 1)).filter isPrimeBool)
    (fun q => decide (q ≤ a)) id
  simp only [List.map_id] at h1
  rw [h1]
  congr 1
  · congr 1
    apply strictlyInc_eq_of_mem_iff
    · exact strictlyInc_filter _ _ (strictlyInc_filter _ _ (strictlyInc_range _))
    · exact strictlyInc_filter _ _ (strictlyInc_range _)
    · intro x
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · intro ⟨⟨_, hpb⟩, hxa⟩; exact ⟨by omega, hpb⟩
      · intro ⟨hxa, hpb⟩; exact ⟨⟨by omega, hpb⟩, by omega⟩
  · congr 1
    apply strictlyInc_eq_of_mem_iff
    · exact strictlyInc_filter _ _ (strictlyInc_filter _ _ (strictlyInc_range _))
    · exact strictlyInc_filter _ _ (strictlyInc_range _)
    · intro x
      simp only [List.mem_filter, List.mem_range, Bool.not_eq_true',
        decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro ⟨⟨hx, hpb⟩, hgt⟩; exact ⟨hx, by omega, hpb⟩
      · intro ⟨hx, hgt, hpb⟩; exact ⟨⟨hx, hpb⟩, by omega⟩

theorem primorial_le_four_pow {n : Nat} (hn : 1 ≤ n) : primorial n ≤ 4 ^ (n - 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; decide
    by_cases h2 : n = 2
    · subst h2; decide
    by_cases heven : n % 2 = 0
    · have hnp : isPrimeBool n = false := by
        cases hb : isPrimeBool n
        · rfl
        · exfalso
          have hp := (isPrimeBool_iff n).mp hb
          have h2d : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
          rcases hp.2 2 h2d with h | h <;> omega
      have hpeq : primorial n = primorial (n - 1) := by
        unfold primorial
        have hns : n + 1 = (n - 1 + 1) + 1 := by omega
        rw [hns, List.range_succ, List.filter_append, List.filter_cons]
        have heq : n - 1 + 1 = n := by omega
        rw [heq, hnp]
        simp
      rw [hpeq]
      calc primorial (n - 1) ≤ 4 ^ (n - 1 - 1) := ih (n - 1) (by omega) (by omega)
        _ ≤ 4 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    · let k := n / 2
      have hnk : n = 2 * k + 1 := by omega
      have hk1 : 1 ≤ k := by omega
      have hsplit := primorial_split (a := k + 1) (b := 2 * k + 1) (by omega)
      rw [hnk, hsplit]
      have hprod_dvd : listProd ((List.range (2 * k + 2)).filter
          (fun q => decide (k + 1 < q) && isPrimeBool q)) ∣ choose (2 * k + 1) k := by
        apply coprime_primes_dvd_of_all_dvd
        · exact strictlyInc_nodup (strictlyInc_filter _ _ (strictlyInc_range _))
        · intro p hp
          simp only [List.mem_filter, Bool.and_eq_true] at hp
          exact (isPrimeBool_iff p).mp hp.2.2
        · intro p hp
          simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hp
          rcases hp with ⟨hple, hpgt, hpb⟩
          have hpp : IsPrime p := (isPrimeBool_iff p).mp hpb
          have hcf := choose_mul_fact (n := 2 * k + 1) (k := k) (by omega)
          have hsub : 2 * k + 1 - k = k + 1 := by omega
          rw [hsub] at hcf
          have hpdf : p ∣ fact (2 * k + 1) := (prime_dvd_fact_iff hpp).mpr (by omega)
          rw [← hcf] at hpdf
          have hnot1 : ¬ (p ∣ fact k) := by
            rw [prime_dvd_fact_iff hpp]; omega
          have hnot2 : ¬ (p ∣ fact (k + 1)) := by
            rw [prime_dvd_fact_iff hpp]; omega
          rcases hpp.dvd_mul hpdf with h1 | h2
          · rcases hpp.dvd_mul h1 with hc | hfk
            · exact hc
            · exact False.elim (hnot1 hfk)
          · exact False.elim (hnot2 h2)
      have hchoose_pos : 0 < choose (2 * k + 1) k := by
        have hcf := choose_mul_fact (n := 2 * k + 1) (k := k) (by omega)
        have hfp := fact_pos (2 * k + 1)
        by_cases hc0 : choose (2 * k + 1) k = 0
        · rw [hc0] at hcf; simp at hcf; omega
        · omega
      have hprod_le : listProd ((List.range (2 * k + 2)).filter
          (fun q => decide (k + 1 < q) && isPrimeBool q)) ≤ 4 ^ k :=
        Nat.le_trans (Nat.le_of_dvd hchoose_pos hprod_dvd) (choose_odd_le_four_pow k)
      have hih : primorial (k + 1) ≤ 4 ^ k := by
        have := ih (k + 1) (by omega) (by omega)
        simpa using this
      calc primorial (k + 1) *
            listProd ((List.range (2 * k + 1 + 1)).filter
              (fun q => decide (k + 1 < q) && isPrimeBool q))
          ≤ 4 ^ k * 4 ^ k := Nat.mul_le_mul hih hprod_le
        _ = 4 ^ (2 * k) := by rw [← Nat.pow_add]; congr 1; omega
        _ = 4 ^ (2 * k + 1 - 1) := by congr 1


/-! ## Section 6: p-adic Valuation, Legendre's Formula, and Prime Power Factorization -/

def padicValAux (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if p ≤ 1 ∨ n = 0 then 0
    else if n % p = 0 then 1 + padicValAux p fuel (n / p)
    else 0

def padicVal (p n : Nat) : Nat :=
  padicValAux p n n

theorem padicValAux_eq {p fuel1 fuel2 n : Nat} (hp : 2 ≤ p)
    (hf1 : n ≤ fuel1) (hf2 : n ≤ fuel2) :
    padicValAux p fuel1 n = padicValAux p fuel2 n := by
  induction n using Nat.strongRecOn generalizing fuel1 fuel2 with
  | ind n ih =>
    cases n with
    | zero =>
      cases fuel1 <;> cases fuel2 <;> simp [padicValAux]
    | succ m =>
      cases fuel1 with
      | zero => omega
      | succ f1 =>
        cases fuel2 with
        | zero => omega
        | succ f2 =>
          simp only [padicValAux]
          have hcond : ¬ (p ≤ 1 ∨ m + 1 = 0) := by omega
          simp only [hcond, ↓reduceIte]
          by_cases hmod : (m + 1) % p = 0
          · simp only [hmod, ↓reduceIte]
            have hlt : (m + 1) / p < m + 1 := Nat.div_lt_self (by omega) hp
            congr 1
            exact ih ((m + 1) / p) hlt (by omega) (by omega)
          · simp [hmod]

theorem padicVal_zero (p : Nat) : padicVal p 0 = 0 := rfl

theorem padicVal_eq_zero_of_not_dvd {p n : Nat} (hp : 2 ≤ p) (hnd : ¬ (p ∣ n)) :
    padicVal p n = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold padicVal padicValAux
    have hcond : ¬ (p ≤ 1 ∨ m + 1 = 0) := by omega
    have hmod : (m + 1) % p ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    simp only [hcond, ↓reduceIte, hmod]

theorem padicVal_mul_self {p q : Nat} (hp : 2 ≤ p) (hq : 1 ≤ q) :
    padicVal p (p * q) = 1 + padicVal p q := by
  have hpq : 1 ≤ p * q := Nat.mul_pos (by omega) hq
  have hqpq : q < p * q := by
    calc q = 1 * q := (Nat.one_mul q).symm
      _ < p * q := Nat.mul_lt_mul_of_pos_right (by omega) hq
  unfold padicVal
  cases h : p * q with
  | zero => omega
  | succ m =>
    simp only [padicValAux]
    have hcond : ¬ (p ≤ 1 ∨ m + 1 = 0) := by omega
    have hmod : (m + 1) % p = 0 := by rw [← h]; exact Nat.mul_mod_right p q
    have hdiv : (m + 1) / p = q := by rw [← h]; exact Nat.mul_div_right q (by omega)
    simp only [hcond, ↓reduceIte, hmod, hdiv]
    congr 1
    exact padicValAux_eq hp (by omega) (Nat.le_refl q)

theorem padicVal_one (p : Nat) : padicVal p 1 = 0 := by
  by_cases hp : 2 ≤ p
  · exact padicVal_eq_zero_of_not_dvd hp (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  · unfold padicVal padicValAux
    have hle : p ≤ 1 := by omega
    simp only [hle, true_or, ↓reduceIte]

theorem padicVal_mul {p a b : Nat} (hp : IsPrime p) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    padicVal p (a * b) = padicVal p a + padicVal p b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a iha =>
    by_cases hpa : p ∣ a
    · rcases hpa with ⟨a', rfl⟩
      have ha' : 1 ≤ a' := by
        cases a' with | zero => simp at ha | succ _ => omega
      have hlt : a' < p * a' := by
        calc a' = 1 * a' := (Nat.one_mul a').symm
          _ < p * a' := Nat.mul_lt_mul_of_pos_right (by have := hp.1; omega) ha'
      rw [Nat.mul_assoc, padicVal_mul_self hp.1 (Nat.mul_pos ha' hb),
          padicVal_mul_self hp.1 ha', iha a' hlt ha' hb, Nat.add_assoc]
    · induction b using Nat.strongRecOn with
      | ind b ihb =>
        by_cases hpb : p ∣ b
        · rcases hpb with ⟨b', rfl⟩
          have hb' : 1 ≤ b' := by
            cases b' with | zero => simp at hb | succ _ => omega
          have hlt : b' < p * b' := by
            calc b' = 1 * b' := (Nat.one_mul b').symm
              _ < p * b' := Nat.mul_lt_mul_of_pos_right (by have := hp.1; omega) hb'
          rw [← Nat.mul_assoc, Nat.mul_comm a p, Nat.mul_assoc,
              padicVal_mul_self hp.1 (Nat.mul_pos ha hb'),
              padicVal_mul_self hp.1 hb', ihb b' hlt hb']
          omega
        · have hpab : ¬ (p ∣ a * b) := fun h => by
            rcases hp.dvd_mul h with h1 | h2
            · exact hpa h1
            · exact hpb h2
          rw [padicVal_eq_zero_of_not_dvd hp.1 hpab,
              padicVal_eq_zero_of_not_dvd hp.1 hpa,
              padicVal_eq_zero_of_not_dvd hp.1 hpb]

theorem padicVal_prime_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    padicVal p q = 0 := by
  apply padicVal_eq_zero_of_not_dvd hp.1
  intro hd
  rcases hq.2 p hd with h1 | h2
  · have := hp.1; omega
  · exact hne h2

theorem nat_eq_prod_prime_pow (N B : Nat) (hN : 1 ≤ N)
    (hB : ∀ p, IsPrime p → p ∣ N → p ≤ B) :
    N = listProd (((List.range (B + 1)).filter isPrimeBool).map (fun p => p ^ padicVal p N)) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases h1 : N = 1
    · subst h1
      symm
      apply listProd_eq_one
      intro p _
      rw [padicVal_one, Nat.pow_zero]
    · have hN2 : 2 ≤ N := by omega
      rcases exists_prime_dvd hN2 with ⟨q, hq, hqdvd⟩
      rcases hqdvd with ⟨M, rfl⟩
      have hM : 1 ≤ M := by cases M with | zero => simp at hN | succ _ => omega
      have hMlt : M < q * M := by
        calc M = 1 * M := (Nat.one_mul M).symm
          _ < q * M := Nat.mul_lt_mul_of_pos_right (by have := hq.1; omega) hM
      have hBM : ∀ p, IsPrime p → p ∣ M → p ≤ B :=
        fun p hp hpm => hB p hp (Nat.dvd_trans hpm (Nat.dvd_mul_left M q))
      have hih := ih M hMlt hM hBM
      have hqB : q ≤ B := hB q hq (Nat.dvd_mul_right q M)
      have hqin : q ∈ (List.range (B + 1)).filter isPrimeBool := by
        rw [List.mem_filter, List.mem_range]
        exact ⟨by omega, (isPrimeBool_iff q).mpr hq⟩
      have hnodup : ((List.range (B + 1)).filter isPrimeBool).Nodup :=
        strictlyInc_nodup (strictlyInc_filter _ _ (strictlyInc_range _))
      have hprod := listProd_mul_at
        (l := (List.range (B + 1)).filter isPrimeBool) (q := q)
        (fun p => p ^ padicVal p (q * M))
        (fun p => p ^ padicVal p M)
        hnodup hqin
        (by
          rw [padicVal_mul_self hq.1 hM, Nat.add_comm, Nat.pow_succ, Nat.mul_comm])
        (fun p hp hpq => by
          rw [List.mem_filter] at hp
          have hpp : IsPrime p := (isPrimeBool_iff p).mp hp.2
          rw [padicVal_mul hpp (by have := hq.1; omega) hM,
              padicVal_prime_ne hpp hq hpq, Nat.zero_add])
      rw [hprod, ← hih]

-- Legendre's formula via finite power sum
def legendreSum (p n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => n / (p ^ (k + 1)) + legendreSum p n k

theorem legendreSum_succ_step (p n K : Nat) :
    legendreSum p n (K + 1) = n / p + legendreSum p (n / p) K := by
  induction K with
  | zero => simp [legendreSum]
  | succ k ih =>
    unfold legendreSum
    rw [ih]
    have hdiv : n / p ^ (k + 2) = (n / p) / p ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [hdiv]
    omega

theorem lt_pow_self {p n : Nat} (hp : 2 ≤ p) : n < p ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ p ^ k := Nat.pow_pos (by omega)
    have h2 : (k + 1) * 2 ≤ p ^ k * p := by
      calc (k + 1) * 2 ≤ p ^ k * 2 := Nat.mul_le_mul_right 2 ih
        _ ≤ p ^ k * p := Nat.mul_le_mul_left _ hp
    omega

theorem legendreSum_zero (p K : Nat) : legendreSum p 0 K = 0 := by
  induction K with
  | zero => rfl
  | succ k ih => simp [legendreSum, ih]

theorem legendreSum_step {p n K : Nat} (hp : 2 ≤ p) (hK : n + 1 < p ^ K) :
    legendreSum p (n + 1) K = padicVal p (n + 1) + legendreSum p n K := by
  induction K generalizing n with
  | zero => simp at hK
  | succ k ih =>
    rw [legendreSum_succ_step, legendreSum_succ_step]
    by_cases hmod : (n + 1) % p = 0
    · rcases Nat.dvd_of_mod_eq_zero hmod with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by cases q with | zero => simp at hq | succ _ => omega
      have hdiv1 : (n + 1) / p = q := by rw [hq]; exact Nat.mul_div_right q (by omega)
      have hdiv0 : n / p = q - 1 := by
        have h1 : n = p * (q - 1) + (p - 1) := by
          have : p * q = p * (q - 1) + p := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel hq1]
          omega
        have hdm := Nat.div_add_mod n p
        have hmlt := Nat.mod_lt n (by omega : 0 < p)
        by_cases hlt : n / p < q - 1
        · exfalso
          have : p * (n / p + 1) ≤ p * (q - 1) := Nat.mul_le_mul_left p (by omega)
          rw [Nat.mul_add, Nat.mul_one] at this; omega
        · by_cases hgt : q ≤ n / p
          · exfalso
            have : p * q ≤ p * (n / p) := Nat.mul_le_mul_left p hgt
            omega
          · omega
      have hqlt : q < p ^ k := by
        have : p * q < p * p ^ k := by
          rw [← hq, Nat.mul_comm, ← Nat.pow_succ]; exact hK
        exact Nat.lt_of_mul_lt_mul_left this
      have hrec := ih (n := q - 1) (by omega)
      have hqs : q - 1 + 1 = q := by omega
      rw [hqs] at hrec
      rw [hdiv1, hdiv0, hrec, hq, padicVal_mul_self hp hq1]
      omega
    · have hnd : ¬ (p ∣ n + 1) := fun h => hmod (Nat.mod_eq_zero_of_dvd h)
      have hdiv_eq : (n + 1) / p = n / p := by
        have hdm1 := Nat.div_add_mod (n + 1) p
        have hdm0 := Nat.div_add_mod n p
        have hmlt1 := Nat.mod_lt (n + 1) (by omega : 0 < p)
        have hmlt0 := Nat.mod_lt n (by omega : 0 < p)
        by_cases hlt : (n + 1) / p < n / p
        · exfalso
          have : p * ((n + 1) / p + 1) ≤ p * (n / p) := Nat.mul_le_mul_left p (by omega)
          rw [Nat.mul_add, Nat.mul_one] at this; omega
        · by_cases hgt : n / p < (n + 1) / p
          · exfalso
            have : p * (n / p + 1) ≤ p * ((n + 1) / p) := Nat.mul_le_mul_left p (by omega)
            rw [Nat.mul_add, Nat.mul_one] at this; omega
          · omega
      rw [hdiv_eq, padicVal_eq_zero_of_not_dvd hp hnd, Nat.zero_add]

theorem padicVal_fact {p n K : Nat} (hp : IsPrime p) (hK : n < p ^ K) :
    padicVal p (fact n) = legendreSum p n K := by
  induction n with
  | zero =>
    simp only [fact, padicVal_one, legendreSum_zero]
  | succ m ih =>
    simp only [fact]
    rw [padicVal_mul hp (by omega) (fact_pos m), ih (by omega),
        legendreSum_step hp.1 hK]

theorem legendreSum_central_bound_aux (p m K : Nat) :
    2 * legendreSum p m K ≤ legendreSum p (2 * m) K ∧
    legendreSum p (2 * m) K - 2 * legendreSum p m K ≤
      ((List.range K).filter (fun j => decide (p ^ (j + 1) ≤ 2 * m))).length := by
  induction K with
  | zero => simp [legendreSum]
  | succ k ih =>
    rcases ih with ⟨hle, hbd⟩
    unfold legendreSum
    rw [List.range_succ, List.filter_append, List.length_append]
    let d := p ^ (k + 1)
    have hterm : 2 * (m / d) ≤ (2 * m) / d ∧ (2 * m) / d ≤ 2 * (m / d) + 1 := by
      by_cases hd0 : d = 0
      · simp [hd0]
      · have hdm1 := Nat.div_add_mod m d
        have hdm2 := Nat.div_add_mod (2 * m) d
        have hmlt1 := Nat.mod_lt m (by omega : 0 < d)
        have hmlt2 := Nat.mod_lt (2 * m) (by omega : 0 < d)
        constructor
        · by_cases hlt : (2 * m) / d < 2 * (m / d)
          · exfalso
            have hle1 : d * ((2 * m) / d + 1) ≤ d * (2 * (m / d)) := Nat.mul_le_mul_left d (by omega)
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm d 2 (m / d)] at hle1
            omega
          · omega
        · by_cases hgt : 2 * (m / d) + 1 < (2 * m) / d
          · exfalso
            have hle1 : d * (2 * (m / d) + 2) ≤ d * ((2 * m) / d) := Nat.mul_le_mul_left d (by omega)
            rw [Nat.mul_add, Nat.mul_left_comm d 2 (m / d), Nat.mul_comm d 2] at hle1
            omega
          · omega
    by_cases hle_d : d ≤ 2 * m
    · have hfilt : ([k].filter (fun j => decide (p ^ (j + 1) ≤ 2 * m))).length = 1 := by
        simp [d, hle_d]
      rw [hfilt]
      change 2 * (m / d + legendreSum p m k) ≤ (2 * m) / d + legendreSum p (2 * m) k ∧
        ((2 * m) / d + legendreSum p (2 * m) k) - 2 * (m / d + legendreSum p m k) ≤
          ((List.range k).filter (fun j => decide (p ^ (j + 1) ≤ 2 * m))).length + 1
      omega
    · have hdiv2 : (2 * m) / d = 0 := Nat.div_eq_of_lt (by omega)
      have hdiv1 : m / d = 0 := Nat.div_eq_of_lt (by omega)
      have hfilt : ([k].filter (fun j => decide (p ^ (j + 1) ≤ 2 * m))).length = 0 := by
        simp [d, hle_d]
      rw [hfilt]
      change 2 * (m / d + legendreSum p m k) ≤ (2 * m) / d + legendreSum p (2 * m) k ∧
        ((2 * m) / d + legendreSum p (2 * m) k) - 2 * (m / d + legendreSum p m k) ≤
          ((List.range k).filter (fun j => decide (p ^ (j + 1) ≤ 2 * m))).length + 0
      rw [hdiv2, hdiv1]
      omega

theorem padicVal_central_eq {p m : Nat} (hp : IsPrime p) :
    padicVal p (choose (2 * m) m) =
      legendreSum p (2 * m) (2 * m + 1) - 2 * legendreSum p m (2 * m + 1) := by
  have hcf := choose_mul_fact (n := 2 * m) (k := m) (by omega)
  have hsub : 2 * m - m = m := by omega
  rw [hsub] at hcf
  have hcpos : 1 ≤ choose (2 * m) m := by
    by_cases hc0 : choose (2 * m) m = 0
    · rw [hc0] at hcf; simp at hcf
      have := fact_pos (2 * m); omega
    · omega
  have hval := congrArg (padicVal p) hcf
  rw [padicVal_mul hp (Nat.mul_pos hcpos (fact_pos m)) (fact_pos m),
      padicVal_mul hp hcpos (fact_pos m)] at hval
  have hlt2 : 2 * m < p ^ (2 * m + 1) :=
    Nat.lt_trans (by omega : 2 * m < 2 * m + 1) (lt_pow_self hp.1)
  have hlt1 : m < p ^ (2 * m + 1) := by omega
  rw [padicVal_fact hp hlt2, padicVal_fact hp hlt1] at hval
  omega

theorem length_sublist_le {l1 l2 : List Nat}
    (hs1 : StrictlyInc l1) (hs2 : StrictlyInc l2)
    (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  have h := listSum_sublist_le (fun _ => 1) hs1 hs2 hsub
  have hones : ∀ l : List Nat, listSum (l.map (fun _ => 1)) = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons _ xs ihx => simp [listSum, ihx]; omega
  rw [hones, hones] at h
  exact h

theorem pow_padicVal_central_le {p m : Nat} (hp : IsPrime p) (hm : 1 ≤ m) :
    p ^ padicVal p (choose (2 * m) m) ≤ 2 * m := by
  rw [padicVal_central_eq hp]
  let K := 2 * m + 1
  have hbd := (legendreSum_central_bound_aux p m K).2
  let F := (List.range K).filter (fun j => decide (p ^ (j + 1) ≤ 2 * m))
  let L := F.length
  have hL : p ^ L ≤ 2 * m := by
    by_cases hL0 : L = 0
    · rw [hL0, Nat.pow_zero]; omega
    · have hdown : ∀ j1 j2, j1 ≤ j2 → p ^ (j2 + 1) ≤ 2 * m → p ^ (j1 + 1) ≤ 2 * m :=
        fun j1 j2 h12 h2 =>
          Nat.le_trans (Nat.pow_le_pow_right (by have := hp.1; omega) (by omega)) h2
      have hmem : L - 1 ∈ F := by
        by_cases hm_in : L - 1 ∈ F
        · exact hm_in
        · exfalso
          have hsub : ∀ x ∈ F, x ∈ List.range (L - 1) := by
            intro x hx
            rw [List.mem_range]
            by_cases hlt : x < L - 1
            · exact hlt
            · exfalso
              have hx' := hx
              rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hx'
              apply hm_in
              rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
              exact ⟨by omega, hdown (L - 1) x (by omega) hx'.2⟩
          have hle' := length_sublist_le
            (strictlyInc_filter _ _ (strictlyInc_range _))
            (strictlyInc_range _) hsub
          rw [List.length_range] at hle'
          change L ≤ L - 1 at hle'
          omega
      rw [List.mem_filter, decide_eq_true_eq] at hmem
      have hsub1 : L - 1 + 1 = L := by omega
      rw [hsub1] at hmem
      exact hmem.2
  exact Nat.le_trans (Nat.pow_le_pow_right (by have := hp.1; omega) hbd) hL

theorem legendreSum_eq_div_of_sq_gt {p n K : Nat} (hK : 1 ≤ K) (hsq : n < p * p) :
    legendreSum p n K = n / p := by
  induction K with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [legendreSum]
    | succ r =>
      unfold legendreSum
      have hge : p * p ≤ p ^ (r + 2) := by
        have h2 : p * p = p ^ 2 := by simp [Nat.pow_succ]
        rw [h2]
        by_cases hp0 : p = 0
        · subst hp0; simp at hsq
        · exact Nat.pow_le_pow_right (by omega) (by omega)
      have hdiv0 : n / p ^ (r + 2) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv0, Nat.zero_add]
      exact ih (by omega)

theorem padicVal_central_le_one {p m : Nat} (hp : IsPrime p) (hsq : 2 * m < p * p) :
    padicVal p (choose (2 * m) m) ≤ 1 := by
  rw [padicVal_central_eq hp]
  rw [legendreSum_eq_div_of_sq_gt (by omega) hsq,
      legendreSum_eq_div_of_sq_gt (by omega) (by omega)]
  have hdm1 := Nat.div_add_mod m p
  have hdm2 := Nat.div_add_mod (2 * m) p
  have hp0 : 0 < p := by have := hp.1; omega
  have hmlt1 := Nat.mod_lt m hp0
  have hmlt2 := Nat.mod_lt (2 * m) hp0
  by_cases hle : (2 * m) / p ≤ 2 * (m / p) + 1
  · omega
  · exfalso
    have hle1 : p * (2 * (m / p) + 2) ≤ p * ((2 * m) / p) := Nat.mul_le_mul_left p (by omega)
    rw [Nat.mul_add, Nat.mul_left_comm p 2 (m / p), Nat.mul_comm p 2] at hle1
    omega

theorem padicVal_central_eq_zero_mid {p m : Nat} (hp : IsPrime p)
    (hm5 : 5 ≤ m) (hlo : 2 * m < 3 * p) (hhi : p ≤ m) :
    padicVal p (choose (2 * m) m) = 0 := by
  have hsq : 2 * m < p * p := by
    have h1 : (2 * m) * (2 * m) < (3 * p) * (3 * p) := Nat.mul_lt_mul_of_lt_of_lt hlo hlo
    have h2 : 18 * m < 4 * m * m := by
      have : 20 * m ≤ 4 * m * m := by
        calc 20 * m = 4 * 5 * m := by omega
          _ ≤ 4 * m * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 4 hm5)
      omega
    have h3 : (2 * m) * (2 * m) = 4 * m * m := by ac_rfl
    have h4 : (3 * p) * (3 * p) = 9 * (p * p) := by ac_rfl
    rw [h3, h4] at h1
    omega
  rw [padicVal_central_eq hp]
  rw [legendreSum_eq_div_of_sq_gt (by omega) hsq,
      legendreSum_eq_div_of_sq_gt (by omega) (by omega)]
  have hp0 : 0 < p := by have := hp.1; omega
  have hdiv1 : m / p = 1 := by
    have hdm := Nat.div_add_mod m p
    have hmlt := Nat.mod_lt m hp0
    match hd : m / p with
    | 0 => rw [hd, Nat.mul_zero] at hdm; omega
    | 1 => rfl
    | k + 2 =>
      rw [hd] at hdm
      change p * (k + 2) + m % p = m at hdm
      have hle1 : 2 * p ≤ p * (k + 2) := by
        rw [Nat.mul_comm 2 p]; exact Nat.mul_le_mul_left p (by omega)
      omega
  have hdiv2 : (2 * m) / p = 2 := by
    have hdm := Nat.div_add_mod (2 * m) p
    have hmlt := Nat.mod_lt (2 * m) hp0
    by_cases h1 : (2 * m) / p ≤ 1
    · have hle1 : p * ((2 * m) / p) ≤ p * 1 := Nat.mul_le_mul_left p h1
      omega
    · by_cases h3 : 3 ≤ (2 * m) / p
      · have hle1 : 3 * p ≤ p * ((2 * m) / p) := by
          rw [Nat.mul_comm 3 p]; exact Nat.mul_le_mul_left p h3
        omega
      · omega
  rw [hdiv1, hdiv2]


/-! ## Section 7: Erdős Prime Count Lower Bound & Pure-`Nat` Exponential Inequality -/

theorem erdos_prime_count_ineq {m : Nat} (hm5 : 5 ≤ m) :
    4 ^ (m - 2 * m / 3) ≤
      (2 * m + 1) * (2 * m) ^
        (Nat.sqrt (2 * m) +
          ((List.range (2 * m + 1)).filter (fun q => decide (m < q) && isPrimeBool q)).length) := by
  let s := Nat.sqrt (2 * m)
  let t := 2 * m / 3
  let P := (List.range (2 * m + 1)).filter isPrimeBool
  let f := fun p => p ^ padicVal p (choose (2 * m) m)
  have hcpos : 1 ≤ choose (2 * m) m := by
    have hcf := choose_mul_fact (n := 2 * m) (k := m) (by omega)
    by_cases hc0 : choose (2 * m) m = 0
    · rw [hc0] at hcf; simp at hcf
      have := fact_pos (2 * m); omega
    · omega
  have hfact_eq : choose (2 * m) m = listProd (P.map f) := by
    apply nat_eq_prod_prime_pow (choose (2 * m) m) (2 * m) hcpos
    intro p hp hpdvd
    have hcf := choose_mul_fact (n := 2 * m) (k := m) (by omega)
    have hpf : p ∣ fact (2 * m) := by
      rw [← hcf]
      exact Nat.dvd_trans (Nat.dvd_trans hpdvd (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_right _ _)
    exact (prime_dvd_fact_iff hp).mp hpf
  have hsp1 := listProd_filter_split P (fun p => decide (p ≤ s)) f
  have hsp2 := listProd_filter_split (P.filter (fun p => !(decide (p ≤ s))))
    (fun p => decide (p ≤ t)) f
  have hsp3 := listProd_filter_split
    ((P.filter (fun p => !(decide (p ≤ s)))).filter (fun p => !(decide (p ≤ t))))
    (fun p => decide (p ≤ m)) f
  -- Bucket 1: p ≤ s  =>  prod ≤ (2*m)^s
  have hb1 : listProd ((P.filter (fun p => decide (p ≤ s))).map f) ≤ (2 * m) ^ s := by
    have hle1 : listProd ((P.filter (fun p => decide (p ≤ s))).map f) ≤
        listProd ((P.filter (fun p => decide (p ≤ s))).map (fun _ => 2 * m)) := by
      apply listProd_map_le
      intro p hp
      rw [List.mem_filter, List.mem_filter] at hp
      exact pow_padicVal_central_le ((isPrimeBool_iff p).mp hp.1.2) (by omega)
    rw [listProd_map_const] at hle1
    have hlen : (P.filter (fun p => decide (p ≤ s))).length ≤ s := by
      have hsub : ∀ x ∈ P.filter (fun p => decide (p ≤ s)),
          x ∈ (List.range s).map (· + 1) := by
        intro x hx
        rw [List.mem_filter, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
        have hxp := (isPrimeBool_iff x).mp hx.1.2
        exact List.mem_map.mpr
          ⟨x - 1, List.mem_range.mpr (by have := hxp.1; omega), by have := hxp.1; omega⟩
      have hinc2 : StrictlyInc ((List.range s).map (· + 1)) := by
        have haux : ∀ k, StrictlyInc ((List.range k).map (· + 1)) := by
          intro k; induction k with
          | zero => simp [StrictlyInc]
          | succ r ihr =>
            rw [List.range_succ, List.map_append, List.map_singleton]
            apply strictlyInc_append_singleton ihr
            intro y hy
            rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
            have := List.mem_range.mp hz; omega
        exact haux s
      have hle := length_sublist_le
        (strictlyInc_filter _ _ (strictlyInc_filter _ _ (strictlyInc_range _)))
        hinc2 hsub
      rw [List.length_map, List.length_range] at hle
      exact hle
    exact Nat.le_trans hle1 (Nat.pow_le_pow_right (by omega) hlen)
  -- Bucket 2: s < p ≤ t  =>  prod ≤ primorial t ≤ 4 ^ t
  have hb2 : listProd (((P.filter (fun p => !(decide (p ≤ s)))).filter
      (fun p => decide (p ≤ t))).map f) ≤ 4 ^ t := by
    let L2 := (P.filter (fun p => !(decide (p ≤ s)))).filter (fun p => decide (p ≤ t))
    have hle_id : listProd (L2.map f) ≤ listProd (L2.map id) := by
      apply listProd_map_le
      intro p hp
      simp only [L2, P, List.mem_filter, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq] at hp
      have hpp : IsPrime p := (isPrimeBool_iff p).mp hp.1.1.2
      have hsq : 2 * m < p * p := by
        have hlt := Nat.lt_succ_sqrt (2 * m)
        have hsp : s + 1 ≤ p := by omega
        exact Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul hsp hsp)
      have hv := padicVal_central_le_one hpp hsq
      change p ^ padicVal p (choose (2 * m) m) ≤ p
      cases hve : padicVal p (choose (2 * m) m) with
      | zero => rw [Nat.pow_zero]; have := hpp.1; omega
      | succ e =>
        have he0 : e = 0 := by omega
        subst he0; simp
    have hle_prim : listProd (L2.map id) ≤ primorial t := by
      unfold primorial
      have hsub_eq : L2 = ((List.range (t + 1)).filter isPrimeBool).filter (fun p => !(decide (p ≤ s))) := by
        apply strictlyInc_eq_of_mem_iff
        · exact strictlyInc_filter _ _ (strictlyInc_filter _ _ (strictlyInc_filter _ _ (strictlyInc_range _)))
        · exact strictlyInc_filter _ _ (strictlyInc_filter _ _ (strictlyInc_range _))
        · intro x
          simp only [L2, P, List.mem_filter, List.mem_range, Bool.not_eq_true',
            decide_eq_false_iff_not, decide_eq_true_eq]
          constructor
          · intro ⟨⟨⟨_, hpb⟩, hgt⟩, hle⟩; exact ⟨⟨by omega, hpb⟩, hgt⟩
          · intro ⟨⟨hle, hpb⟩, hgt⟩; exact ⟨⟨⟨by omega, hpb⟩, hgt⟩, by omega⟩
      rw [hsub_eq]
      have := listProd_filter_le ((List.range (t + 1)).filter isPrimeBool)
        (fun p => !(decide (p ≤ s))) id (fun x hx => by
          rw [List.mem_filter] at hx
          have h2 := ((isPrimeBool_iff x).mp hx.2).1
          change 1 ≤ x
          omega)
      simpa [List.map_id] using this
    have ht1 : 1 ≤ t := by omega
    calc listProd (L2.map f) ≤ listProd (L2.map id) := hle_id
      _ ≤ primorial t := hle_prim
      _ ≤ 4 ^ (t - 1) := primorial_le_four_pow ht1
      _ ≤ 4 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
  -- Bucket 3: t < p ≤ m  =>  prod = 1
  have hb3 : listProd ((((P.filter (fun p => !(decide (p ≤ s)))).filter
      (fun p => !(decide (p ≤ t)))).filter (fun p => decide (p ≤ m))).map f) = 1 := by
    apply listProd_eq_one
    intro p hp
    simp only [P, List.mem_filter, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq] at hp
    have hpp : IsPrime p := (isPrimeBool_iff p).mp hp.1.1.1.2
    have hlo : 2 * m < 3 * p := by omega
    have hhi : p ≤ m := hp.2
    change p ^ padicVal p (choose (2 * m) m) = 1
    rw [padicVal_central_eq_zero_mid hpp hm5 hlo hhi, Nat.pow_zero]
  -- Bucket 4: m < p ≤ 2m  =>  prod ≤ (2*m)^r
  let Rlist := (List.range (2 * m + 1)).filter (fun q => decide (m < q) && isPrimeBool q)
  have hb4_eq : (((P.filter (fun p => !(decide (p ≤ s)))).filter
      (fun p => !(decide (p ≤ t)))).filter (fun p => !(decide (p ≤ m)))) = Rlist := by
    apply strictlyInc_eq_of_mem_iff
    · exact strictlyInc_filter _ _ (strictlyInc_filter _ _ (strictlyInc_filter _ _ (strictlyInc_filter _ _ (strictlyInc_range _))))
    · exact strictlyInc_filter _ _ (strictlyInc_range _)
    · intro x
      simp only [P, Rlist, List.mem_filter, List.mem_range, Bool.not_eq_true',
        decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro ⟨⟨⟨⟨hx, hpb⟩, _⟩, _⟩, hgt⟩; exact ⟨hx, by omega, hpb⟩
      · intro ⟨hx, hgt, hpb⟩
        have hs_le_m : s ≤ m := by
          have hs2 : s * s ≤ 2 * m := Nat.sqrt_le (2 * m)
          by_cases hsm : s ≤ m
          · exact hsm
          · exfalso
            have h1 : (m + 1) * (m + 1) ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
            have h2 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
            omega
        exact ⟨⟨⟨⟨hx, hpb⟩, by omega⟩, by omega⟩, by omega⟩
  have hb4 : listProd (Rlist.map f) ≤ (2 * m) ^ Rlist.length := by
    have hle : listProd (Rlist.map f) ≤ listProd (Rlist.map (fun _ => 2 * m)) := by
      apply listProd_map_le
      intro p hp
      simp only [Rlist, List.mem_filter, Bool.and_eq_true] at hp
      exact pow_padicVal_central_le ((isPrimeBool_iff p).mp hp.2.2) (by omega)
    rw [listProd_map_const] at hle
    exact hle
  -- Combine all 4 buckets
  have hchoose_le : choose (2 * m) m ≤ (2 * m) ^ s * 4 ^ t * (2 * m) ^ Rlist.length := by
    rw [hfact_eq, hsp1, hsp2, hsp3, hb3, hb4_eq, Nat.one_mul]
    calc listProd ((P.filter (fun p => decide (p ≤ s))).map f) *
          (listProd (((P.filter (fun p => !(decide (p ≤ s)))).filter (fun p => decide (p ≤ t))).map f) *
           listProd (Rlist.map f))
        ≤ (2 * m) ^ s * (4 ^ t * (2 * m) ^ Rlist.length) :=
          Nat.mul_le_mul hb1 (Nat.mul_le_mul hb2 hb4)
      _ = (2 * m) ^ s * 4 ^ t * (2 * m) ^ Rlist.length := by ac_rfl
  have hfour := four_pow_le_central m
  have hcomb : 4 ^ m ≤ (2 * m + 1) * ((2 * m) ^ s * 4 ^ t * (2 * m) ^ Rlist.length) :=
    Nat.le_trans hfour (Nat.mul_le_mul_left (2 * m + 1) hchoose_le)
  have hmt : t ≤ m := by omega
  have hpow_split : 4 ^ m = 4 ^ (m - t) * 4 ^ t := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hmt]
  have hrhs_rearr : (2 * m + 1) * ((2 * m) ^ s * 4 ^ t * (2 * m) ^ Rlist.length) =
      (2 * m + 1) * (2 * m) ^ (s + Rlist.length) * 4 ^ t := by
    rw [Nat.pow_add]; ac_rfl
  rw [hpow_split, hrhs_rearr] at hcomb
  exact Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos (by omega : 0 < 4))


-- Pure-Nat exponential inequality: ∀ s ≥ 80, (s + 1)^(24s + 12) < 4^(s^2)
private theorem c_81_10 : 81 ^ 10 < 2 ^ 64 := by decide
private theorem c_82_3 : 82 ^ 3 < 2 ^ 20 := by decide
private theorem c_82_12 : 82 ^ 12 < 2 * 81 ^ 12 := by decide
private theorem c_83_12 : 83 ^ 12 < 2 * 82 ^ 12 := by decide

private theorem mul_rearr_left (a b c : Nat) : (a * b) * c = b * (a * c) := by ac_rfl
private theorem mul_rearr_mid (a b c : Nat) : (a * b) * c = b * (a * c) := by ac_rfl

private theorem pow_24_le_two_pow {s : Nat} (hs : 80 ≤ s) :
    (s + 2) ^ 24 ≤ 2 ^ (2 * s + 1) := by
  have haux : ∀ d, (80 + d + 2) ^ 24 ≤ 2 ^ (2 * (80 + d) + 1) := by
    intro d
    induction d with
    | zero =>
      have hbase : 80 + 0 + 2 = 82 := rfl
      have h24 : 24 = 3 * 8 := rfl
      have h160 : 160 = 20 * 8 := rfl
      rw [hbase]
      calc 82 ^ 24 = (82 ^ 3) ^ 8 := by rw [h24, Nat.pow_mul]
        _ ≤ (2 ^ 20) ^ 8 := Nat.pow_le_pow_left (Nat.le_of_lt c_82_3) 8
        _ = 2 ^ 160 := by rw [h160, Nat.pow_mul]
        _ ≤ 2 ^ (2 * (80 + 0) + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    | succ k ih =>
      let u := 80 + k
      have hlin : 82 * (u + 3) ≤ 83 * (u + 2) := by omega
      have hpow24 : 82 ^ 24 * (u + 3) ^ 24 ≤ 83 ^ 24 * (u + 2) ^ 24 := by
        rw [← Nat.mul_pow, ← Nat.mul_pow]
        exact Nat.pow_le_pow_left hlin 24
      have h83 : 83 ^ 24 ≤ 4 * 82 ^ 24 := by
        have h24 : 24 = 12 * 2 := rfl
        have h4 : (2 : Nat) ^ 2 = 4 := rfl
        calc 83 ^ 24 = (83 ^ 12) ^ 2 := by rw [h24, Nat.pow_mul]
          _ ≤ (2 * 82 ^ 12) ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt c_83_12) 2
          _ = 4 * 82 ^ 24 := by rw [Nat.mul_pow, h4, ← Nat.pow_mul, ← h24]
      have hstep : (u + 3) ^ 24 ≤ 4 * (u + 2) ^ 24 := by
        apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0 < 82) (n := 24))
        calc 82 ^ 24 * (u + 3) ^ 24
            ≤ 83 ^ 24 * (u + 2) ^ 24 := hpow24
          _ ≤ (4 * 82 ^ 24) * (u + 2) ^ 24 := Nat.mul_le_mul_right _ h83
          _ = 82 ^ 24 * (4 * (u + 2) ^ 24) := mul_rearr_left 4 (82 ^ 24) ((u + 2) ^ 24)
      have hexp : 2 * (80 + (k + 1)) + 1 = (2 * u + 1) + 2 := by omega
      have hadd : 80 + (k + 1) + 2 = u + 3 := by omega
      have h4 : (2 : Nat) ^ 2 = 4 := rfl
      rw [hadd, hexp, Nat.pow_add, h4, Nat.mul_comm _ 4]
      exact Nat.le_trans hstep (Nat.mul_le_mul_left 4 ih)
  have h := haux (s - 80)
  have hsub : 80 + (s - 80) = s := by omega
  rw [hsub] at h
  exact h

private theorem pow_lt_pow_left_pos {a b k : Nat} (ha : 0 < a) (hab : a < b) (hk : 1 ≤ k) :
    a ^ k < b ^ k := by
  cases k with
  | zero => omega
  | succ r =>
    rw [Nat.pow_succ, Nat.pow_succ]
    have hle : a ^ r ≤ b ^ r := Nat.pow_le_pow_left (Nat.le_of_lt hab) r
    have hpos : 0 < a ^ r := Nat.pow_pos ha
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hab hpos)
      (Nat.mul_le_mul_right b hle)

private theorem pow_bridge {a e1 k r b c m e2 : Nat}
    (ha : 0 < a) (hb : 0 < b) (hr : 1 ≤ r) (hbc : b ^ 2 = c)
    (he1 : e1 ≤ k * r) (hcore : a ^ k < b ^ m) (he2 : m * r ≤ 2 * e2) :
    a ^ e1 < c ^ e2 := by
  have h1 : a ^ e1 ≤ a ^ (k * r) := Nat.pow_le_pow_right ha he1
  have h2 : a ^ (k * r) = (a ^ k) ^ r := Nat.pow_mul a k r
  have h3 : (a ^ k) ^ r < (b ^ m) ^ r := pow_lt_pow_left_pos (Nat.pow_pos ha) hcore hr
  have h4 : (b ^ m) ^ r = b ^ (m * r) := (Nat.pow_mul b m r).symm
  have h5 : b ^ (m * r) ≤ b ^ (2 * e2) := Nat.pow_le_pow_right hb he2
  have h6 : b ^ (2 * e2) = c ^ e2 := by rw [Nat.pow_mul, hbc]
  rw [h2] at h1
  rw [← h4, h6] at h5
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h1 h3) h5

private theorem exp_ineq_base (s : Nat) (hs : s = 80) :
    (s + 1) ^ (24 * s + 12) < 4 ^ (s * s) :=
  pow_bridge (a := s + 1) (e1 := 24 * s + 12) (k := 10) (r := 194)
    (b := 2) (c := 4) (m := 64) (e2 := s * s)
    (Nat.succ_pos s) (Nat.succ_pos 1) (Nat.succ_pos 193) rfl
    (by omega)
    (by rw [hs]; exact c_81_10)
    (by rw [hs]; decide)

private theorem exp_ineq_step_part1 (u : Nat) (hu : 80 ≤ u) :
    (u + 2) ^ (24 * u + 12) ≤ 2 ^ (2 * u + 1) * (u + 1) ^ (24 * u + 12) := by
  have hlin : 81 * (u + 2) ≤ 82 * (u + 1) := by omega
  have hpow1 : 81 ^ (24 * u + 12) * (u + 2) ^ (24 * u + 12) ≤
      82 ^ (24 * u + 12) * (u + 1) ^ (24 * u + 12) := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hlin (24 * u + 12)
  have h82 : 82 ^ (24 * u + 12) ≤ 2 ^ (2 * u + 1) * 81 ^ (24 * u + 12) := by
    have he : 24 * u + 12 = 12 * (2 * u + 1) := by omega
    rw [he, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (Nat.le_of_lt c_82_12) (2 * u + 1)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.succ_pos 80) (n := 24 * u + 12))
  have hmid := Nat.le_trans hpow1 (Nat.mul_le_mul_right ((u + 1) ^ (24 * u + 12)) h82)
  rw [mul_rearr_left (2 ^ (2 * u + 1)) (81 ^ (24 * u + 12)) ((u + 1) ^ (24 * u + 12))] at hmid
  exact hmid

private theorem arith_e2 (u : Nat) : 24 * (u + 1) + 12 = (24 * u + 12) + 24 := by omega

private theorem arith_e3 (u : Nat) : (u + 1) * (u + 1) = u * u + (2 * u + 1) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega

private theorem exp_ineq_step (u : Nat) (hu : 80 ≤ u)
    (ih : (u + 1) ^ (24 * u + 12) < 4 ^ (u * u)) :
    (u + 2) ^ (24 * (u + 1) + 12) < 4 ^ ((u + 1) * (u + 1)) := by
  have hpart1 := exp_ineq_step_part1 u hu
  have hpart2 : (u + 2) ^ 24 ≤ 2 ^ (2 * u + 1) := pow_24_le_two_pow hu
  rw [arith_e2 u, arith_e3 u, Nat.pow_add (u + 2) (24 * u + 12) 24, Nat.pow_add 4 (u * u) (2 * u + 1)]
  have h4split : 2 ^ (2 * u + 1) * 2 ^ (2 * u + 1) = 4 ^ (2 * u + 1) := by
    have h22 : 2 * 2 = 4 := rfl
    rw [← Nat.mul_pow, h22]
  have hcomb : (u + 2) ^ (24 * u + 12) * (u + 2) ^ 24 ≤
      (u + 1) ^ (24 * u + 12) * 4 ^ (2 * u + 1) := by
    have hm := Nat.mul_le_mul hpart1 hpart2
    rw [mul_rearr_mid (2 ^ (2 * u + 1)) ((u + 1) ^ (24 * u + 12)) (2 ^ (2 * u + 1)), h4split] at hm
    exact hm
  exact Nat.lt_of_le_of_lt hcomb (Nat.mul_lt_mul_of_pos_right ih (Nat.pow_pos (Nat.succ_pos 3)))

theorem exp_ineq_pure_nat {s : Nat} (hs : 80 ≤ s) :
    (s + 1) ^ (24 * s + 12) < 4 ^ (s * s) := by
  have haux : ∀ d t, t = 80 + d → (t + 1) ^ (24 * t + 12) < 4 ^ (t * t) := by
    intro d
    induction d with
    | zero =>
      intro t ht
      exact exp_ineq_base t (by omega)
    | succ k ih =>
      intro t ht
      have htu : t = (80 + k) + 1 := by omega
      rw [htu]
      exact exp_ineq_step (80 + k) (by omega) (ih (80 + k) rfl)
  exact haux (s - 80) s (by omega)

theorem prime_count_gt_sqrt {m : Nat} (hm : 3200 ≤ m) :
    Nat.sqrt (2 * m) <
      ((List.range (2 * m + 1)).filter (fun q => decide (m < q) && isPrimeBool q)).length := by
  let s := Nat.sqrt (2 * m)
  let r := ((List.range (2 * m + 1)).filter (fun q => decide (m < q) && isPrimeBool q)).length
  have hs2 : s * s ≤ 2 * m := Nat.sqrt_le (2 * m)
  have hlt2 : 2 * m < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (2 * m)
  have hs80 : 80 ≤ s := by
    by_cases h80 : 80 ≤ s
    · exact h80
    · exfalso
      have hs79 : s + 1 ≤ 80 := by omega
      have : (s + 1) * (s + 1) ≤ 80 * 80 := Nat.mul_le_mul hs79 hs79
      omega
  by_cases hsr : s < r
  · exact hsr
  · exfalso
    have hrs : r ≤ s := by omega
    have herd := erdos_prime_count_ineq (m := m) (by omega)
    have h1 : 4 ^ (m - 2 * m / 3) ≤ (2 * m + 1) * (2 * m) ^ (2 * s) :=
      Nat.le_trans herd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    have hpow6 : (4 ^ (m - 2 * m / 3)) ^ 6 ≤ ((2 * m + 1) * (2 * m) ^ (2 * s)) ^ 6 :=
      Nat.pow_le_pow_left h1 6
    have hlhs : 4 ^ (s * s) ≤ (4 ^ (m - 2 * m / 3)) ^ 6 := by
      rw [← Nat.pow_mul]
      apply Nat.pow_le_pow_right (by omega)
      omega
    have hrhs : ((2 * m + 1) * (2 * m) ^ (2 * s)) ^ 6 ≤ (s + 1) ^ (24 * s + 12) := by
      have h2m1 : 2 * m + 1 ≤ (s + 1) ^ 2 := by
        have : (s + 1) ^ 2 = (s + 1) * (s + 1) := by simp [Nat.pow_succ]
        rw [this]; omega
      have h2m0 : 2 * m ≤ (s + 1) ^ 2 := by omega
      have hinner : (2 * m + 1) * (2 * m) ^ (2 * s) ≤ (s + 1) ^ (4 * s + 2) := by
        calc (2 * m + 1) * (2 * m) ^ (2 * s)
            ≤ (s + 1) ^ 2 * ((s + 1) ^ 2) ^ (2 * s) :=
              Nat.mul_le_mul h2m1 (Nat.pow_le_pow_left h2m0 (2 * s))
          _ = (s + 1) ^ (2 + 2 * (2 * s)) := by rw [← Nat.pow_mul, ← Nat.pow_add]
          _ = (s + 1) ^ (4 * s + 2) := by congr 1; omega
      calc ((2 * m + 1) * (2 * m) ^ (2 * s)) ^ 6
          ≤ ((s + 1) ^ (4 * s + 2)) ^ 6 := Nat.pow_le_pow_left hinner 6
        _ = (s + 1) ^ (24 * s + 12) := by rw [← Nat.pow_mul]; congr 1; omega
    have hcontra : 4 ^ (s * s) ≤ (s + 1) ^ (24 * s + 12) :=
      Nat.le_trans hlhs (Nat.le_trans hpow6 hrhs)
    have hexp := exp_ineq_pure_nat hs80
    omega


/-! ## Section 8: Even-Difference Sum Lower Bound & Main Theorems -/

theorem listSum_even_strictlyInc {d : List Nat} {c : Nat}
    (hinc : StrictlyInc d)
    (heven : ∀ x ∈ d, x % 2 = 0)
    (hge : ∀ x ∈ d, 2 * c ≤ x) :
    d.length * (2 * c + d.length - 1) ≤ listSum d := by
  induction d generalizing c with
  | nil => simp [listSum]
  | cons x xs ih =>
    rcases hinc with ⟨hx_lt, hxs_inc⟩
    have hx_ev : x % 2 = 0 := heven x (List.mem_cons_self ..)
    have hx_ge : 2 * c ≤ x := hge x (List.mem_cons_self ..)
    have hxs_ge : ∀ y ∈ xs, 2 * (c + 1) ≤ y := by
      intro y hy
      have hy_ev := heven y (List.mem_cons_of_mem x hy)
      have hxy := hx_lt y hy
      omega
    have hih := ih hxs_inc (fun y hy => heven y (List.mem_cons_of_mem x hy)) hxs_ge
    simp only [List.length_cons, listSum]
    let k := xs.length
    have h1 : k * (2 * (c + 1) + k - 1) = k * (2 * c + k + 1) := by congr 1; omega
    rw [h1] at hih
    have halg : (k + 1) * (2 * c + (k + 1) - 1) = 2 * c + k * (2 * c + k + 1) := by
      have hsub : 2 * c + (k + 1) - 1 = 2 * c + k := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul, Nat.mul_add k (2 * c) k,
          Nat.mul_add k (2 * c + k) 1, Nat.mul_add k (2 * c) k, Nat.mul_one]
      omega
    rw [halg]
    exact Nat.add_le_add hx_ge hih

theorem strictlyInc_reverse_sub {l : List Nat} {p : Nat}
    (hinc : StrictlyInc l) (hlt : ∀ q ∈ l, q < p) :
    StrictlyInc (l.reverse.map (fun q => p - q)) := by
  induction l with
  | nil => simp [StrictlyInc]
  | cons a as ih =>
    rcases hinc with ⟨ha_lt, has_inc⟩
    rw [List.reverse_cons, List.map_append, List.map_singleton]
    apply strictlyInc_append_singleton
    · exact ih has_inc (fun q hq => hlt q (List.mem_cons_of_mem a hq))
    · intro y hy
      rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
      have hq_as : q ∈ as := List.mem_reverse.mp hq
      have h1 := ha_lt q hq_as
      have h2 := hlt q (List.mem_cons_of_mem a hq_as)
      omega

theorem listSum_reverse (l : List Nat) : listSum l.reverse = listSum l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, listSum_append, ih]
    simp [listSum]; omega

theorem remSum_gt_large_prime {p : Nat} (hp : IsPrime p) (hge : 6401 ≤ p) :
    p < remSum p := by
  have hodd : p % 2 = 1 := hp.odd_of_gt_two (by omega)
  let m := p / 2
  have hpm : p = 2 * m + 1 := by omega
  have hm3200 : 3200 ≤ m := by omega
  let Rlist := (List.range (2 * m + 1)).filter (fun q => decide (m < q) && isPrimeBool q)
  have hsub : listSum (Rlist.map (fun q => p % q)) ≤ remSum p := by
    unfold remSum
    apply listSum_sublist_le
    · exact strictlyInc_filter _ _ (strictlyInc_range _)
    · exact strictlyInc_filter _ _ (strictlyInc_range _)
    · intro q hq
      simp only [Rlist, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hq
      rw [List.mem_filter, List.mem_range]
      exact ⟨by omega, hq.2.2⟩
  have hmap_eq : Rlist.map (fun q => p % q) = Rlist.map (fun q => p - q) := by
    apply List.map_congr_left
    intro q hq
    simp only [Rlist, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact mod_eq_sub_of_lt_two_mul (by omega) (by omega)
  rw [hmap_eq] at hsub
  have hrev_sum : listSum (Rlist.map (fun q => p - q)) =
      listSum (Rlist.reverse.map (fun q => p - q)) := by
    rw [← listSum_reverse, List.map_reverse]
  rw [hrev_sum] at hsub
  have hinc_d : StrictlyInc (Rlist.reverse.map (fun q => p - q)) :=
    strictlyInc_reverse_sub
      (strictlyInc_filter _ _ (strictlyInc_range _))
      (fun q hq => by
        simp only [Rlist, List.mem_filter, List.mem_range] at hq; omega)
  have heven_d : ∀ x ∈ Rlist.reverse.map (fun q => p - q), x % 2 = 0 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
    have hqR := List.mem_reverse.mp hq
    simp only [Rlist, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hqR
    have hqp : IsPrime q := (isPrimeBool_iff q).mp hqR.2.2
    have hqodd : q % 2 = 1 := hqp.odd_of_gt_two (by omega)
    omega
  have hge2_d : ∀ x ∈ Rlist.reverse.map (fun q => p - q), 2 * 1 ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
    have hqR := List.mem_reverse.mp hq
    simp only [Rlist, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hqR
    have hqp : IsPrime q := (isPrimeBool_iff q).mp hqR.2.2
    have hqodd : q % 2 = 1 := hqp.odd_of_gt_two (by omega)
    omega
  have hsum_ge := listSum_even_strictlyInc hinc_d heven_d hge2_d
  rw [List.length_map, List.length_reverse] at hsum_ge
  let r := Rlist.length
  let s := Nat.sqrt (2 * m)
  have hr_gt_s : s < r := prime_count_gt_sqrt hm3200
  have hsr : s + 1 ≤ r := hr_gt_s
  have hlt2m : 2 * m < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (2 * m)
  have hmul_le : (s + 1) * (s + 2) ≤ r * (2 * 1 + r - 1) := by
    have hsimp : 2 * 1 + r - 1 = r + 1 := by omega
    rw [hsimp]
    exact Nat.mul_le_mul hsr (by omega)
  have hlt_final : p < (s + 1) * (s + 2) := by
    have h2 : s + 2 = (s + 1) + 1 := by omega
    have h1 : (s + 1) * (s + 2) = (s + 1) * (s + 1) + (s + 1) := by
      rw [h2, Nat.mul_add, Nat.mul_one]
    omega
  exact Nat.lt_of_lt_of_le hlt_final (Nat.le_trans hmul_le (Nat.le_trans hsum_ge hsub))

/-- Every prime `p ≥ 17` satisfies `∑_{q < p, q prime} (p mod q) > p`. -/
theorem remSum_gt_of_prime_ge_17 {p : Nat} (hp : IsPrime p) (h17 : 17 ≤ p) :
    p < remSum p := by
  by_cases h56 : p ≤ 56
  · exact remSum_gt_small_primes hp h17 h56
  · by_cases h6401 : p ≤ 6401
    · exact remSum_gt_ladder (by omega) h6401
    · exact remSum_gt_large_prime hp (by omega)

/-- **Main Theorem (Alonso del Arte's Conjecture, OEIS A033955, Jul 27, 2026):**
    For every `n > 6`, `a(n) > p_n`. -/
theorem oeis_a033955_conjecture (n : Nat) (hn : 6 < n) : nthPrime n < a n := by
  rw [a_eq_remSum (by omega)]
  have hp : IsPrime (nthPrime n) := nthPrime_prime (by omega)
  have h17 : 17 ≤ nthPrime n := by
    by_cases h7 : n = 7
    · subst h7; rw [nthPrime_7]; exact Nat.le_refl 17
    · have hlt := nthPrime_strictMono (i := 7) (j := n) (by omega) (by omega)
      rw [nthPrime_7] at hlt; omega
  exact remSum_gt_of_prime_ge_17 hp h17

/-- **Corollary (Unique Fixed Point of OEIS A033955):**
    For all `n ≥ 1`, `a(n) = p_n` if and only if `n = 6` (where `a(6) = p_6 = 13`). -/
theorem oeis_a033955_unique_fixed_point (n : Nat) (hn : 1 ≤ n) :
    a n = nthPrime n ↔ n = 6 := by
  constructor
  · intro heq
    by_cases hgt : 6 < n
    · have := oeis_a033955_conjecture n hgt
      omega
    · have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [a_1, nthPrime_1] at heq; omega
      · rw [a_2, nthPrime_2] at heq; omega
      · rw [a_3, nthPrime_3] at heq; omega
      · rw [a_4, nthPrime_4] at heq; omega
      · rw [a_5, nthPrime_5] at heq; omega
      · rfl
  · intro hn6
    subst hn6
    rw [a_6, nthPrime_6]

end OEISA033955

#print axioms OEISA033955.oeis_a033955_conjecture
#print axioms OEISA033955.oeis_a033955_unique_fixed_point
