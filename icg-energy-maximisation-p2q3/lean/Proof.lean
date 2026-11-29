/-
  Complete Formal Proof of Roldán's Conjecture 1.3 (arXiv:2604.09491)
  "Graph Energy Maximisation for Integral Circulant Graphs of Order n = p^2 q^3"

  Zero external dependencies (pure Lean 4 core), zero `sorry`, zero `native_decide`.
-/

namespace ICG_P2Q3

/-! ## Section 1: Elementary Number Theory (Primes, Coprimality, Divisors) -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have := hp.1; omega

theorem IsPrime.ne_one {p : Nat} (hp : IsPrime p) : p ≠ 1 := by
  have := hp.1; omega

theorem IsPrime.coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    p.Coprime a := by
  unfold Nat.Coprime
  have hdiv : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hdiv with h1 | hp'
  · exact h1
  · exfalso
    apply hnd
    rw [← hp']
    exact Nat.gcd_dvd_right p a

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((hp.coprime_of_not_dvd ha).dvd_of_dvd_mul_left h)

theorem IsPrime.dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp at h
    exact absurd h hp.ne_one
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with h1 | h2
    · exact ih h1
    · exact h2

theorem IsPrime.coprime_of_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    p.Coprime q := by
  apply hp.coprime_of_not_dvd
  intro h
  rcases hq.2 p h with h1 | h2
  · exact hp.ne_one h1
  · exact hne h2

theorem IsPrime.dvd_prime_pow_iff {p k d : Nat} (hp : IsPrime p) :
    d ∣ p ^ k ↔ ∃ i, i ≤ k ∧ d = p ^ i := by
  constructor
  · intro hd
    induction k generalizing d with
    | zero =>
      simp at hd
      exact ⟨0, Nat.le_refl 0, hd⟩
    | succ k ih =>
      by_cases hpd : p ∣ d
      · rcases hpd with ⟨d', rfl⟩
        rw [Nat.pow_succ, Nat.mul_comm (p ^ k) p] at hd
        have hd' : d' ∣ p ^ k := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
        rcases ih hd' with ⟨i, hik, rfl⟩
        exact ⟨i + 1, Nat.succ_le_succ hik, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      · have hcop : p.Coprime d := hp.coprime_of_not_dvd hpd
        have hcop_pow : (p ^ (k + 1)).Coprime d := hcop.pow_left (k + 1)
        have h1 : d ∣ 1 := by
          have : Nat.gcd (p ^ (k + 1)) d = d := Nat.gcd_eq_right hd
          rw [hcop_pow] at this
          exact this ▸ Nat.dvd_refl 1
        exact ⟨0, Nat.zero_le _, Nat.dvd_one.mp h1⟩
  · rintro ⟨i, hik, rfl⟩
    exact Nat.pow_dvd_pow p hik

theorem IsPrime.pow_inj {p a b : Nat} (hp : IsPrime p) (h : p ^ a = p ^ b) : a = b := by
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · have hlt' : p ^ a < p ^ b := Nat.pow_lt_pow_right hp.1 hlt
    omega
  · exact heq
  · have hgt' : p ^ b < p ^ a := Nat.pow_lt_pow_right hp.1 hgt
    omega

theorem gcd_mul_gcd_of_dvd_mul {d m n : Nat} (hcop : m.Coprime n) (hd : d ∣ m * n) :
    Nat.gcd d m * Nat.gcd d n = d := by
  have h1 : Nat.gcd d m ∣ d := Nat.gcd_dvd_left d m
  have h2 : Nat.gcd d n ∣ d := Nat.gcd_dvd_left d n
  have hcop_g : (Nat.gcd d m).Coprime (Nat.gcd d n) :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_right d m)).coprime_dvd_right (Nat.gcd_dvd_right d n)
  have hmul_dvd : Nat.gcd d m * Nat.gcd d n ∣ d := hcop_g.mul_dvd_of_dvd_of_dvd h1 h2
  have hd_dvd : d ∣ Nat.gcd d m * Nat.gcd d n := by
    have h4 : d ∣ Nat.gcd (Nat.gcd (d * d) (d * n)) (Nat.gcd (m * d) (m * n)) := by
      refine Nat.dvd_gcd ?_ ?_
      · exact Nat.dvd_gcd (Nat.dvd_mul_right d d) (Nat.dvd_mul_right d n)
      · exact Nat.dvd_gcd (Nat.dvd_mul_left d m) hd
    have heq : Nat.gcd (Nat.gcd (d * d) (d * n)) (Nat.gcd (m * d) (m * n)) =
               Nat.gcd d m * Nat.gcd d n := by
      rw [Nat.gcd_mul_left d d n, Nat.gcd_mul_left m d n, Nat.gcd_mul_right d (Nat.gcd d n) m]
    rw [heq] at h4
    exact h4
  exact Nat.dvd_antisymm hmul_dvd hd_dvd

theorem dvd_mul_coprime_iff {d m n : Nat} (hcop : m.Coprime n) :
    d ∣ m * n ↔ ∃ a b, a ∣ m ∧ b ∣ n ∧ d = a * b := by
  constructor
  · intro hd
    exact ⟨Nat.gcd d m, Nat.gcd d n, Nat.gcd_dvd_right d m, Nat.gcd_dvd_right d n,
      (gcd_mul_gcd_of_dvd_mul hcop hd).symm⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact Nat.mul_dvd_mul ha hb

theorem coprime_mul_eq_unique {a1 b1 a2 b2 m n : Nat} (hcop : m.Coprime n)
    (ha1 : a1 ∣ m) (hb1 : b1 ∣ n) (ha2 : a2 ∣ m) (hb2 : b2 ∣ n)
    (heq : a1 * b1 = a2 * b2) : a1 = a2 ∧ b1 = b2 := by
  have hc1 : a1.Coprime b2 :=
    (hcop.coprime_dvd_left ha1).coprime_dvd_right hb2
  have hc2 : a2.Coprime b1 :=
    (hcop.coprime_dvd_left ha2).coprime_dvd_right hb1
  have ha12 : a1 ∣ a2 := hc1.dvd_of_dvd_mul_right ⟨b1, heq.symm⟩
  have ha21 : a2 ∣ a1 := hc2.dvd_of_dvd_mul_right ⟨b2, heq⟩
  have ha : a1 = a2 := Nat.dvd_antisymm ha12 ha21
  have hb12 : b1 ∣ b2 := hc2.symm.dvd_of_dvd_mul_left ⟨a1, by rw [← heq, Nat.mul_comm]⟩
  have hb21 : b2 ∣ b1 := hc1.symm.dvd_of_dvd_mul_left ⟨a2, by rw [heq, Nat.mul_comm]⟩
  exact ⟨ha, Nat.dvd_antisymm hb12 hb21⟩

theorem dvd_p2q3_iff {p q d : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    d ∣ p ^ 2 * q ^ 3 ↔ ∃ a b, a ≤ 2 ∧ b ≤ 3 ∧ d = p ^ a * q ^ b := by
  have hcop : (p ^ 2).Coprime (q ^ 3) := (hp.coprime_of_ne hq hne).pow 2 3
  rw [dvd_mul_coprime_iff hcop]
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    rcases hp.dvd_prime_pow_iff.mp hx with ⟨a, ha, rfl⟩
    rcases hq.dvd_prime_pow_iff.mp hy with ⟨b, hb, rfl⟩
    exact ⟨a, b, ha, hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨p ^ a, q ^ b, Nat.pow_dvd_pow p ha, Nat.pow_dvd_pow q hb, rfl⟩

theorem p2q3_exp_unique {p q a1 b1 a2 b2 : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q)
    (heq : p ^ a1 * q ^ b1 = p ^ a2 * q ^ b2) : a1 = a2 ∧ b1 = b2 := by
  have hcop : (p ^ max a1 a2).Coprime (q ^ max b1 b2) :=
    (hp.coprime_of_ne hq hne).pow _ _
  have ⟨h1, h2⟩ := coprime_mul_eq_unique hcop
    (Nat.pow_dvd_pow p (Nat.le_max_left a1 a2))
    (Nat.pow_dvd_pow q (Nat.le_max_left b1 b2))
    (Nat.pow_dvd_pow p (Nat.le_max_right a1 a2))
    (Nat.pow_dvd_pow q (Nat.le_max_right b1 b2))
    heq
  exact ⟨hp.pow_inj h1, hq.pow_inj h2⟩

/-! ## Section 2: List Counting & Bijection Helpers -/

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    {l1 l2 : List α} (hnd1 : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a t ih =>
    have ⟨hna, hndt⟩ := List.nodup_cons.mp hnd1
    have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsubt : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hna (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hrec := ih hndt hsubt
    rw [List.length_erase_of_mem ha] at hrec
    have hpos := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem nodup_length_eq_of_same_mem {α : Type} [DecidableEq α]
    {l1 l2 : List α} (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1.length = l2.length :=
  Nat.le_antisymm
    (nodup_length_le_of_subset hnd1 (fun x hx => (hmem x).mp hx))
    (nodup_length_le_of_subset hnd2 (fun x hx => (hmem x).mpr hx))

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ⟨hna, hndt⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hfab⟩
      have hba := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfab
      exact hna (hba ▸ hb)
    · exact ih hndt (fun x hx y hy =>
        hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))

private theorem nodup_bijection_mem {α β : Type} [DecidableEq β]
    {f : α → β} {l1 : List α} {l2 : List β}
    (hnd1 : l1.Nodup)
    (himg : ∀ x ∈ l1, f x ∈ l2)
    (hinj : ∀ x ∈ l1, ∀ y ∈ l1, f x = f y → x = y)
    (hlen : l1.length = l2.length) :
    ∀ y, y ∈ l1.map f ↔ y ∈ l2 := by
  have hndm : (l1.map f).Nodup := nodup_map_of_inj hnd1 hinj
  have hsub : ∀ y ∈ l1.map f, y ∈ l2 := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact himg x hx
  intro y
  constructor
  · exact hsub y
  · intro hy
    exact Classical.byContradiction fun hny => by
      have hsub' : ∀ z ∈ l1.map f, z ∈ l2.erase y := by
        intro z hz
        have hne : z ≠ y := fun h => hny (h ▸ hz)
        exact (List.mem_erase_of_ne hne).mpr (hsub z hz)
      have hle := nodup_length_le_of_subset hndm hsub'
      rw [List.length_map, List.length_erase_of_mem hy] at hle
      have hpos := List.length_pos_of_mem hy
      omega

private theorem nodup_flatMap_of_disjoint {α β : Type} {l : List α} {g : α → List β}
    (hnd : l.Nodup)
    (hndg : ∀ a ∈ l, (g a).Nodup)
    (hdisj : ∀ a1 ∈ l, ∀ a2 ∈ l, a1 ≠ a2 → ∀ z, z ∈ g a1 → z ∈ g a2 → False) :
    (l.flatMap g).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ⟨hna, hndt⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hndg a (List.mem_cons_self ..), ?_, ?_⟩
    · exact ih hndt
        (fun x hx => hndg x (List.mem_cons_of_mem a hx))
        (fun x hx y hy => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
    · intro z hza w hwt heq
      subst heq
      rcases List.mem_flatMap.mp hwt with ⟨b, hb, hzb⟩
      have hne : a ≠ b := fun h => hna (h ▸ hb)
      exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hne z hza hzb

private theorem not_mem_erase_of_nodup' {α : Type} [DecidableEq α] {l : List α} {a : α}
    (hnd : l.Nodup) : a ∉ l.erase a := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    have ⟨hny, hndy⟩ := List.nodup_cons.mp hnd
    by_cases hya : y = a
    · subst hya; simp [List.erase_cons_head, hny]
    · have her : (y :: ys).erase a = y :: ys.erase a :=
        List.erase_cons_tail (by simp [beq_iff_eq, hya])
      rw [her]
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | h
      · exact hya rfl
      · exact ih hndy h

private theorem sum_map_eq_of_same_mem_int {α : Type} [DecidableEq α]
    {l1 l2 : List α} (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) (f : α → Int) :
    (l1.map f).sum = (l2.map f).sum := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b _ =>
      have : b ∈ ([] : List α) := (hmem b).mpr (List.mem_cons_self ..)
      simp at this
  | cons a t ih =>
    have ⟨hna, hndt⟩ := List.nodup_cons.mp hnd1
    have ha2 : a ∈ l2 := (hmem a).mp (List.mem_cons_self ..)
    have hmem' : ∀ x, x ∈ t ↔ x ∈ l2.erase a := by
      intro x
      by_cases hxa : x = a
      · subst hxa
        simp [hna, not_mem_erase_of_nodup' hnd2]
      · rw [List.mem_erase_of_ne hxa, ← hmem x]
        simp [hxa]
    have hrec := ih hndt (hnd2.erase a) hmem'
    have herase_sum : ∀ (xs : List α), a ∈ xs → (xs.map f).sum = f a + ((xs.erase a).map f).sum := by
      intro xs hxs
      induction xs with
      | nil => simp at hxs
      | cons y ys ihy =>
        by_cases hya : y = a
        · subst hya
          simp [List.erase_cons_head]
        · have hay : a ∈ ys := by
            rcases List.mem_cons.mp hxs with rfl | h
            · exact absurd rfl hya
            · exact h
          have her : (y :: ys).erase a = y :: ys.erase a :=
            List.erase_cons_tail (by simp [beq_iff_eq, hya])
          rw [her, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihy hay]
          omega
    rw [List.map_cons, List.sum_cons, hrec, herase_sum l2 ha2]

private theorem sum_map_eq_of_same_mem_nat {α : Type} [DecidableEq α]
    {l1 l2 : List α} (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) (f : α → Nat) :
    (l1.map f).sum = (l2.map f).sum := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b _ =>
      have : b ∈ ([] : List α) := (hmem b).mpr (List.mem_cons_self ..)
      simp at this
  | cons a t ih =>
    have ⟨hna, hndt⟩ := List.nodup_cons.mp hnd1
    have ha2 : a ∈ l2 := (hmem a).mp (List.mem_cons_self ..)
    have hmem' : ∀ x, x ∈ t ↔ x ∈ l2.erase a := by
      intro x
      by_cases hxa : x = a
      · subst hxa
        simp [hna, not_mem_erase_of_nodup' hnd2]
      · rw [List.mem_erase_of_ne hxa, ← hmem x]
        simp [hxa]
    have hrec := ih hndt (hnd2.erase a) hmem'
    have herase_sum : ∀ (xs : List α), a ∈ xs → (xs.map f).sum = f a + ((xs.erase a).map f).sum := by
      intro xs hxs
      induction xs with
      | nil => simp at hxs
      | cons y ys ihy =>
        by_cases hya : y = a
        · subst hya
          simp [List.erase_cons_head]
        · have hay : a ∈ ys := by
            rcases List.mem_cons.mp hxs with rfl | h
            · exact absurd rfl hya
            · exact h
          have her : (y :: ys).erase a = y :: ys.erase a :=
            List.erase_cons_tail (by simp [beq_iff_eq, hya])
          rw [her, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihy hay]
          omega
    rw [List.map_cons, List.sum_cons, hrec, herase_sum l2 ha2]

/-! ## Section 3: Euler's Totient φ(n) and Exact GCD-Class Multiplicity -/

def totient (n : Nat) : Nat :=
  (List.range n).countP (fun k => decide (Nat.gcd k n = 1))

theorem totient_one : totient 1 = 1 := by decide

private theorem countP_not_dvd_mul (p m : Nat) (hp : 1 ≤ p) :
    (List.range (m * p)).countP (fun k => decide (¬ p ∣ k)) = m * (p - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, List.range_add, List.countP_append, ih]
    have hmap : ((List.range p).map (fun x => m * p + x)).countP (fun k => decide (¬ p ∣ k))
        = (List.range p).countP (fun x => decide (x ≠ 0)) := by
      rw [List.countP_map]
      apply List.countP_congr
      intro x hx
      have hxp : x < p := List.mem_range.mp hx
      simp only [Function.comp]
      have hiff : (¬ p ∣ m * p + x) ↔ (x ≠ 0) := by
        constructor
        · intro hnd h0
          apply hnd
          rw [h0, Nat.add_zero]
          exact Nat.dvd_mul_left p m
        · intro hne hdvd
          have hdx : p ∣ x := (Nat.dvd_add_right (Nat.dvd_mul_left p m)).mp hdvd
          rcases hdx with ⟨t, rfl⟩
          cases t with
          | zero => exact hne (by simp)
          | succ t =>
            have : p * (t + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos t)
            omega
      by_cases h : x ≠ 0
      · simp [h, hiff.mpr h]
      · simp [h, mt hiff.mp h]
    rw [hmap]
    have hrange_ne0 : (List.range p).countP (fun x => decide (x ≠ 0)) = p - 1 := by
      cases p with
      | zero => omega
      | succ r =>
        rw [List.range_succ_eq_map, List.countP_cons]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero, List.countP_map]
        have : (List.range r).countP ((fun x => decide (x ≠ 0)) ∘ Nat.succ) =
               (List.range r).length := by
          rw [List.countP_eq_length]
          intro x _
          simp
        rw [this, List.length_range]
        omega
    rw [hrange_ne0, Nat.succ_mul]

theorem totient_prime_pow {p k : Nat} (hp : IsPrime p) (hk : 1 ≤ k) :
    totient (p ^ k) = p ^ (k - 1) * (p - 1) := by
  unfold totient
  have hpow : p ^ k = p ^ (k - 1) * p := by
    cases k with
    | zero => omega
    | succ k => simp [Nat.pow_succ]
  have hcongr : (List.range (p ^ k)).countP (fun x => decide (Nat.gcd x (p ^ k) = 1)) =
                (List.range (p ^ k)).countP (fun x => decide (¬ p ∣ x)) := by
    apply List.countP_congr
    intro x _
    have hiff : Nat.gcd x (p ^ k) = 1 ↔ ¬ p ∣ x := by
      constructor
      · intro hcop hpx
        have hppk : p ∣ p ^ k := by rw [hpow]; exact Nat.dvd_mul_left p _
        have : p ∣ Nat.gcd x (p ^ k) := Nat.dvd_gcd hpx hppk
        rw [hcop] at this
        exact hp.ne_one (Nat.dvd_one.mp this)
      · intro hnd
        exact (hp.coprime_of_not_dvd hnd).symm.pow_right k
    by_cases h : ¬ p ∣ x
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]
  rw [hcongr, hpow]
  exact countP_not_dvd_mul p (p ^ (k - 1)) (by have := hp.1; omega)

theorem totient_mul_of_coprime {m n : Nat} (hcop : m.Coprime n) :
    totient (m * n) = totient m * totient n := by
  by_cases hm : m = 0
  · subst hm; simp [totient]
  by_cases hn : n = 0
  · subst hn; simp [totient]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let f : Nat → Nat × Nat := fun k => (k % m, k % n)
  let l1 := List.range (m * n)
  let l2 := (List.range m).flatMap (fun a => (List.range n).map (fun b => (a, b)))
  have hnd1 : l1.Nodup := List.nodup_range
  have hnd2 : l2.Nodup := by
    apply nodup_flatMap_of_disjoint List.nodup_range
    · intro a _
      exact nodup_map_of_inj List.nodup_range (fun x _ y _ h => by cases h; rfl)
    · intro a1 _ a2 _ hne z hz1 hz2
      rcases List.mem_map.mp hz1 with ⟨b1, _, rfl⟩
      rcases List.mem_map.mp hz2 with ⟨b2, _, h⟩
      cases h
      exact hne rfl
  have himg : ∀ k ∈ l1, f k ∈ l2 := by
    intro k _
    rw [List.mem_flatMap]
    refine ⟨k % m, List.mem_range.mpr (Nat.mod_lt k hm_pos), ?_⟩
    rw [List.mem_map]
    exact ⟨k % n, List.mem_range.mpr (Nat.mod_lt k hn_pos), rfl⟩
  have hinj : ∀ x ∈ l1, ∀ y ∈ l1, f x = f y → x = y := by
    intro x hx y hy hxy
    have hxm : x % m = y % m := congrArg Prod.fst hxy
    have hxn : x % n = y % n := congrArg Prod.snd hxy
    have hxlt : x < m * n := List.mem_range.mp hx
    have hylt : y < m * n := List.mem_range.mp hy
    suffices hle : ∀ a b, a < m * n → b < m * n → a ≤ b → a % m = b % m → a % n = b % n → a = b by
      rcases Nat.le_total x y with h | h
      · exact hle x y hxlt hylt h hxm hxn
      · exact (hle y x hylt hxlt h hxm.symm hxn.symm).symm
    intro a b _ hblt hab ham han
    have hsub_mod : ∀ d, a % d = b % d → d ∣ b - a := by
      intro d hmod
      have h1 : a = d * (a / d) + a % d := (Nat.div_add_mod a d).symm
      have h2 : b = d * (b / d) + b % d := (Nat.div_add_mod b d).symm
      have hle_q : a / d ≤ b / d := Nat.div_le_div_right hab
      refine ⟨b / d - a / d, ?_⟩
      rw [Nat.mul_sub]
      omega
    have hdm : m ∣ b - a := hsub_mod m ham
    have hdn : n ∣ b - a := hsub_mod n han
    have hdmn : m * n ∣ b - a := hcop.mul_dvd_of_dvd_of_dvd hdm hdn
    rcases hdmn with ⟨t, ht⟩
    cases t with
    | zero => omega
    | succ t =>
      have : m * n * (t + 1) ≥ m * n := Nat.le_mul_of_pos_right (m * n) (Nat.succ_pos t)
      omega
  have hlen2 : l2.length = m * n := by
    simp only [l2, List.length_flatMap]
    have hmap_const : (List.range m).map (fun a => ((List.range n).map (fun b => (a, b))).length) =
        (List.range m).map (fun _ => n) := by
      apply List.map_congr_left; intro a _; simp
    rw [hmap_const]
    suffices ∀ (xs : List Nat), (xs.map (fun _ => n)).sum = xs.length * n by
      rw [this, List.length_range]
    intro xs
    induction xs with
    | nil => simp
    | cons _ _ ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  have hlen : l1.length = l2.length := by simp [l1, hlen2]
  have hbij := nodup_bijection_mem hnd1 himg hinj hlen
  let P : Nat × Nat → Bool := fun p => decide (Nat.gcd p.1 m = 1) && decide (Nat.gcd p.2 n = 1)
  have hfilt : ((l1.map f).filter P).length = (l2.filter P).length := by
    apply nodup_length_eq_of_same_mem
    · exact (nodup_map_of_inj hnd1 hinj).filter P
    · exact hnd2.filter P
    · intro z
      simp only [List.mem_filter, hbij z]
  have hlhs : ((l1.map f).filter P).length = totient (m * n) := by
    rw [List.filter_map, List.length_map, ← List.countP_eq_length_filter]
    unfold totient
    apply List.countP_congr
    intro k _
    simp only [Function.comp, P, f]
    have hgm : Nat.gcd (k % m) m = Nat.gcd k m := by
      have := Nat.gcd_rec m k
      rw [Nat.gcd_comm m k] at this
      exact this.symm
    have hgn : Nat.gcd (k % n) n = Nat.gcd k n := by
      have := Nat.gcd_rec n k
      rw [Nat.gcd_comm n k] at this
      exact this.symm
    simp only [hgm, hgn]
    have hiff : (Nat.gcd k m = 1 ∧ Nat.gcd k n = 1) ↔ Nat.gcd k (m * n) = 1 :=
      ⟨fun ⟨h1, h2⟩ => Nat.Coprime.mul_right h1 h2,
       fun h => ⟨Nat.Coprime.coprime_mul_right_right h, Nat.Coprime.coprime_mul_left_right h⟩⟩
    by_cases h : Nat.gcd k (m * n) = 1
    · have ⟨h1, h2⟩ := hiff.mpr h
      simp [h, h1, h2]
    · simp only [h, decide_false]
      by_cases h1 : Nat.gcd k m = 1
      · have h2 : Nat.gcd k n ≠ 1 := fun h2 => h (hiff.mp ⟨h1, h2⟩)
        simp [h1, h2]
      · simp [h1]
  have hrhs : (l2.filter P).length = totient m * totient n := by
    rw [← List.countP_eq_length_filter]
    simp only [l2, List.countP_flatMap]
    have hinner : ∀ a,
        ((List.range n).map (fun b => (a, b))).countP P =
        if decide (Nat.gcd a m = 1) then totient n else 0 := by
      intro a
      rw [List.countP_map]
      by_cases ha : Nat.gcd a m = 1
      · simp only [ha, decide_true, ↓reduceIte, totient]
        apply List.countP_congr; intro b _; simp [P, ha]
      · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [List.countP_eq_zero]
        intro b _; simp [P, ha]
    have hsum : ((List.range m).map (List.countP P ∘ fun a => (List.range n).map (fun b => (a, b)))).sum
        = ((List.range m).map (fun a => if decide (Nat.gcd a m = 1) then totient n else 0)).sum := by
      congr 1
      apply List.map_congr_left
      intro a _
      exact hinner a
    rw [hsum]
    suffices ∀ (xs : List Nat) (c : Nat) (Q : Nat → Bool),
        (xs.map (fun a => if Q a then c else 0)).sum = xs.countP Q * c by
      exact this (List.range m) (totient n) (fun a => decide (Nat.gcd a m = 1))
    intro xs c Q
    induction xs with
    | nil => simp
    | cons a t ih =>
      cases hq : Q a <;> simp [hq, ih, Nat.succ_mul, Nat.add_comm]
  omega

theorem count_gcd_eq_totient {n g : Nat} (hg_pos : 0 < g) (hdvd : g ∣ n) :
    (List.range n).countP (fun j => decide (Nat.gcd j n = g)) = totient (n / g) := by
  rcases hdvd with ⟨m, rfl⟩
  rw [Nat.mul_div_cancel_left m hg_pos]
  let s1 := (List.range m).filter (fun k => decide (Nat.gcd k m = 1))
  let s2 := (List.range (g * m)).filter (fun j => decide (Nat.gcd j (g * m) = g))
  have hlen : (s1.map (fun k => g * k)).length = s2.length := by
    apply nodup_length_eq_of_same_mem
    · apply nodup_map_of_inj (List.nodup_range.filter _)
      intro x _ y _ h
      exact Nat.eq_of_mul_eq_mul_left hg_pos h
    · exact List.nodup_range.filter _
    · intro j
      simp only [s1, s2, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨k, ⟨hkm, hcop⟩, rfl⟩
        refine ⟨Nat.mul_lt_mul_of_pos_left hkm hg_pos, ?_⟩
        rw [Nat.gcd_mul_left, hcop, Nat.mul_one]
      · rintro ⟨hj, hgcd⟩
        have hgj : g ∣ j := hgcd ▸ Nat.gcd_dvd_left j (g * m)
        rcases hgj with ⟨k, rfl⟩
        have hkm : k < m := Nat.lt_of_mul_lt_mul_left hj
        have hcop : Nat.gcd k m = 1 := by
          rw [Nat.gcd_mul_left] at hgcd
          exact Nat.eq_of_mul_eq_mul_left hg_pos (hgcd.trans (Nat.mul_one g).symm)
        exact ⟨k, ⟨hkm, hcop⟩, rfl⟩
  rw [List.length_map] at hlen
  rw [List.countP_eq_length_filter, ← hlen, ← List.countP_eq_length_filter]
  rfl

/-! ## Section 4: Divisors, Möbius Function μ, and Ramanujan Sum c(j, m) -/

def divisors (n : Nat) : List Nat :=
  (List.range (n + 1)).filter (fun d => decide (0 < d ∧ d ∣ n))

theorem mem_divisors {n d : Nat} (hn : 0 < n) : d ∈ divisors n ↔ d ∣ n := by
  simp only [divisors, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · exact fun ⟨_, _, h⟩ => h
  · intro h
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos h hn
    have hle : d ≤ n := Nat.le_of_dvd hn h
    exact ⟨Nat.lt_succ_of_le hle, hpos, h⟩

theorem nodup_divisors (n : Nat) : (divisors n).Nodup :=
  List.nodup_range.filter _

private def minDivAux (n d fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel' + 1 => if d ∣ n then d else minDivAux n (d + 1) fuel'

def minPrimeFactor (n : Nat) : Nat :=
  minDivAux n 2 n

private theorem minDivAux_dvd {n d fuel : Nat} : minDivAux n d fuel ∣ n := by
  induction fuel generalizing d with
  | zero => exact Nat.dvd_refl n
  | succ f ih =>
    unfold minDivAux
    split
    · assumption
    · exact ih

private theorem minDivAux_ge {n d fuel : Nat} (hd : d ≤ n) : d ≤ minDivAux n d fuel := by
  induction fuel generalizing d with
  | zero => exact hd
  | succ f ih =>
    unfold minDivAux
    split
    · exact Nat.le_refl d
    · by_cases hlt : d + 1 ≤ n
      · exact Nat.le_trans (Nat.le_succ d) (ih hlt)
      · have hdn : d = n := by omega
        subst hdn
        exact absurd (Nat.dvd_refl d) ‹¬ d ∣ d›

private theorem minDivAux_min {n d fuel : Nat} (hreach : n ≤ d + fuel) :
    ∀ k, d ≤ k → k ∣ n → minDivAux n d fuel ≤ k := by
  induction fuel generalizing d with
  | zero =>
    intro k hdk hkn
    unfold minDivAux
    omega
  | succ f ih =>
    intro k hdk hkn
    unfold minDivAux
    split
    · exact hdk
    · have hne : d ≠ k := fun h => ‹¬ d ∣ n› (h ▸ hkn)
      exact ih (by omega) k (by omega) hkn

theorem minPrimeFactor_dvd {n : Nat} : minPrimeFactor n ∣ n := minDivAux_dvd

theorem minPrimeFactor_ge_two {n : Nat} (hn : 2 ≤ n) : 2 ≤ minPrimeFactor n :=
  minDivAux_ge hn

theorem minPrimeFactor_le_of_dvd {n k : Nat} (hk : 2 ≤ k) (hd : k ∣ n) :
    minPrimeFactor n ≤ k :=
  minDivAux_min (by omega) k hk hd

theorem minPrimeFactor_isPrime {n : Nat} (hn : 2 ≤ n) : IsPrime (minPrimeFactor n) := by
  refine ⟨minPrimeFactor_ge_two hn, ?_⟩
  intro d hd
  by_cases h1 : d = 1
  · exact Or.inl h1
  · right
    have hmp2 : 2 ≤ minPrimeFactor n := minPrimeFactor_ge_two hn
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hd2 : 2 ≤ d := by omega
    have hdn : d ∣ n := Nat.dvd_trans hd minPrimeFactor_dvd
    have hle1 : minPrimeFactor n ≤ d := minPrimeFactor_le_of_dvd hd2 hdn
    have hle2 : d ≤ minPrimeFactor n := Nat.le_of_dvd (by omega) hd
    omega

theorem minPrimeFactor_of_prime {p : Nat} (hp : IsPrime p) : minPrimeFactor p = p := by
  rcases hp.2 _ minPrimeFactor_dvd with h1 | h2
  · have := minPrimeFactor_ge_two hp.1; omega
  · exact h2

def mobius (n : Nat) : Int :=
  if _ : n ≤ 1 then
    if n = 1 then 1 else 0
  else
    let p := minPrimeFactor n
    if p * p ∣ n then 0 else -mobius (n / p)
termination_by n
decreasing_by
  have hn2 : 2 ≤ n := by omega
  have hp2 : 2 ≤ minPrimeFactor n := minPrimeFactor_ge_two hn2
  exact Nat.div_lt_self (by omega) (by omega)

private theorem nat_strong_ind {P : Nat → Prop} (h : ∀ n, (∀ m < n, P m) → P n) : ∀ n, P n :=
  fun n => Nat.strongRecOn n h

private theorem mobius_of_ge_two {n : Nat} (hn : 2 ≤ n) :
    mobius n = if minPrimeFactor n * minPrimeFactor n ∣ n then 0 else -mobius (n / minPrimeFactor n) := by
  conv => lhs; unfold mobius
  have hn1 : ¬ n ≤ 1 := by omega
  simp only [hn1, ↓reduceDIte]

theorem mobius_one : mobius 1 = 1 := by
  unfold mobius; simp

theorem mobius_prime {p : Nat} (hp : IsPrime p) : mobius p = -1 := by
  rw [mobius_of_ge_two hp.1, minPrimeFactor_of_prime hp]
  have hnsq : ¬ p * p ∣ p := by
    intro h
    have hle := Nat.le_of_dvd hp.pos h
    have hp2 := hp.1
    have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2
    omega
  simp [hnsq, Nat.div_self hp.pos, mobius_one]

theorem mobius_prime_pow {p : Nat} (hp : IsPrime p) (k : Nat) :
    mobius (p ^ k) = if k = 0 then 1 else if k = 1 then -1 else 0 := by
  cases k with
  | zero => simp [mobius_one]
  | succ k =>
    cases k with
    | zero => simp [mobius_prime hp]
    | succ k =>
      have hge2 : 2 ≤ p ^ (k + 2) := by
        have hp2 := hp.1
        calc 2 ≤ p := hp2
          _ = p ^ 1 := (Nat.pow_one p).symm
          _ ≤ p ^ (k + 2) := Nat.pow_le_pow_right hp.pos (by omega)
      have hmp : minPrimeFactor (p ^ (k + 2)) = p := by
        let q := minPrimeFactor (p ^ (k + 2))
        have hdvd : q ∣ p ^ (k + 2) := minPrimeFactor_dvd
        have hpr : IsPrime q := minPrimeFactor_isPrime hge2
        have hdp : q ∣ p := by
          rcases hp.dvd_prime_pow_iff.mp hdvd with ⟨i, _, hi⟩
          cases i with
          | zero => simp at hi; have := hpr.1; omega
          | succ i =>
            rw [Nat.pow_succ] at hi
            have hpd : p ∣ q := ⟨p ^ i, by rw [hi, Nat.mul_comm]⟩
            rcases hpr.2 p hpd with h1 | h2
            · exact absurd h1 hp.ne_one
            · rw [← h2]; exact Nat.dvd_refl p
        rcases hp.2 q hdp with h1 | h2
        · exact absurd h1 hpr.ne_one
        · exact h2
      have hsq : p * p ∣ p ^ (k + 2) := by
        rw [Nat.pow_add, Nat.pow_two]
        exact Nat.dvd_mul_left (p * p) (p ^ k)
      rw [mobius_of_ge_two hge2, hmp]
      simp [hsq]

private theorem mobius_mul_prime_of_not_dvd {p m : Nat} (hp : IsPrime p) (hm : 1 ≤ m)
    (hnd : ¬ p ∣ m) : mobius (p * m) = -mobius m := by
  induction m using nat_strong_ind with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; rw [Nat.mul_one, mobius_prime hp, mobius_one]
    have hm2 : 2 ≤ m := by omega
    have hpm2 : 2 ≤ p * m := by
      have hp2 := hp.1
      have : p * 1 ≤ p * m := Nat.mul_le_mul_left p hm
      omega
    let r := minPrimeFactor (p * m)
    have hr_pr : IsPrime r := minPrimeFactor_isPrime hpm2
    have hr_dvd : r ∣ p * m := minPrimeFactor_dvd
    rcases hr_pr.dvd_mul hr_dvd with hrp | hrm
    · have hr_eq : r = p := by
        rcases hp.2 r hrp with h1 | h2
        · exact absurd h1 hr_pr.ne_one
        · exact h2
      rw [mobius_of_ge_two hpm2]
      change (if r * r ∣ p * m then 0 else -mobius (p * m / r)) = -mobius m
      rw [hr_eq]
      have hnsq : ¬ p * p ∣ p * m := fun h => hnd (Nat.dvd_of_mul_dvd_mul_left hp.pos h)
      simp [hnsq, Nat.mul_div_cancel_left m hp.pos]
    · have hr_eq : r = minPrimeFactor m := by
        have h1 : minPrimeFactor m ≤ r := minPrimeFactor_le_of_dvd hr_pr.1 hrm
        have h2 : r ≤ minPrimeFactor m :=
          minPrimeFactor_le_of_dvd (minPrimeFactor_ge_two hm2)
            (Nat.dvd_trans minPrimeFactor_dvd (Nat.dvd_mul_left m p))
        omega
      have hr_ne_p : r ≠ p := fun h => hnd (h ▸ hrm)
      have hcop_rp : r.Coprime p := hr_pr.coprime_of_ne hp hr_ne_p
      have hsq_iff : r * r ∣ p * m ↔ r * r ∣ m := by
        constructor
        · intro h; exact (hcop_rp.mul_left hcop_rp).dvd_of_dvd_mul_left h
        · intro h; exact Nat.dvd_trans h (Nat.dvd_mul_left m p)
      rw [mobius_of_ge_two hpm2, mobius_of_ge_two hm2]
      change (if r * r ∣ p * m then 0 else -mobius (p * m / r)) =
             -(if minPrimeFactor m * minPrimeFactor m ∣ m then 0 else -mobius (m / minPrimeFactor m))
      rw [← hr_eq]
      by_cases hsq : r * r ∣ m
      · simp [hsq, hsq_iff.mpr hsq]
      · simp only [hsq, mt hsq_iff.mp hsq, ↓reduceIte]
        have hdiv_eq : p * m / r = p * (m / r) := Nat.mul_div_assoc p hrm
        rw [hdiv_eq]
        have hmr_lt : m / r < m := Nat.div_lt_self (by omega) hr_pr.1
        have hmr_pos : 1 ≤ m / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrm) hr_pr.pos
        have hnd' : ¬ p ∣ m / r := fun h => hnd (Nat.dvd_trans h (Nat.div_dvd_of_dvd hrm))
        rw [ih (m / r) hmr_lt hmr_pos hnd']

private theorem mobius_mul_prime_sq {p m : Nat} (hp : IsPrime p) (hm : 1 ≤ m)
    (hd : p ∣ m) : mobius (p * m) = 0 := by
  induction m using nat_strong_ind with
  | h m ih =>
    have hpm2 : 2 ≤ p * m := by
      have hp2 := hp.1
      have : p * 1 ≤ p * m := Nat.mul_le_mul_left p hm
      omega
    let r := minPrimeFactor (p * m)
    have hr_pr : IsPrime r := minPrimeFactor_isPrime hpm2
    have hr_dvd : r ∣ p * m := minPrimeFactor_dvd
    rw [mobius_of_ge_two hpm2]
    change (if r * r ∣ p * m then 0 else -mobius (p * m / r)) = 0
    by_cases hsq : r * r ∣ p * m
    · simp [hsq]
    · simp only [hsq, ↓reduceIte]
      have hr_ne_p : r ≠ p := by
        intro h; apply hsq; rw [h]; exact Nat.mul_dvd_mul_left p hd
      rcases hr_pr.dvd_mul hr_dvd with hrp | hrm
      · rcases hp.2 r hrp with h1 | h2
        · exact absurd h1 hr_pr.ne_one
        · exact absurd h2 hr_ne_p
      · have hdiv_eq : p * m / r = p * (m / r) := Nat.mul_div_assoc p hrm
        rw [hdiv_eq]
        have hmr_lt : m / r < m := Nat.div_lt_self (by omega) hr_pr.1
        have hmr_pos : 1 ≤ m / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrm) hr_pr.pos
        have hp_dvd' : p ∣ m / r := by
          have hcop : p.Coprime r := hp.coprime_of_ne hr_pr hr_ne_p.symm
          have : p ∣ r * (m / r) := by rw [Nat.mul_div_cancel' hrm]; exact hd
          exact hcop.dvd_of_dvd_mul_left this
        rw [ih (m / r) hmr_lt hmr_pos hp_dvd']
        simp

theorem mobius_mul_coprime {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : m.Coprime n) :
    mobius (m * n) = mobius m * mobius n := by
  induction m using nat_strong_ind with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp [mobius_one]
    have hm2 : 2 ≤ m := by omega
    let p := minPrimeFactor m
    have hp : IsPrime p := minPrimeFactor_isPrime hm2
    have hpm : p ∣ m := minPrimeFactor_dvd
    have hmp_lt : m / p < m := Nat.div_lt_self (by omega) hp.1
    have hmp_pos : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp.pos
    have hcop' : (m / p).Coprime n := hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hpm)
    have hp_nd_n : ¬ p ∣ n := by
      intro hpn
      have : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm hpn
      rw [hcop] at this
      exact hp.ne_one (Nat.dvd_one.mp this)
    have hmul_eq : m * n = p * (m / p * n) := by
      rw [← Nat.mul_assoc, Nat.mul_div_cancel' hpm]
    by_cases hp_dvd_mp : p ∣ m / p
    · have hmn_eq : mobius (m * n) = 0 := by
        rw [hmul_eq]
        exact mobius_mul_prime_sq hp (Nat.mul_pos hmp_pos hn)
          (Nat.dvd_trans hp_dvd_mp (Nat.dvd_mul_right (m / p) n))
      have hm_eq : mobius m = 0 := by
        have hm_split : m = p * (m / p) := (Nat.mul_div_cancel' hpm).symm
        conv => lhs; rw [hm_split]
        exact mobius_mul_prime_sq hp hmp_pos hp_dvd_mp
      rw [hmn_eq, hm_eq, Int.zero_mul]
    · have hp_nd_prod : ¬ p ∣ m / p * n := by
        intro h
        rcases hp.dvd_mul h with h1 | h2
        · exact hp_dvd_mp h1
        · exact hp_nd_n h2
      have hmn_eq : mobius (m * n) = -mobius (m / p * n) := by
        rw [hmul_eq]
        exact mobius_mul_prime_of_not_dvd hp (Nat.mul_pos hmp_pos hn) hp_nd_prod
      have hm_eq : mobius m = -mobius (m / p) := by
        have hm_split : m = p * (m / p) := (Nat.mul_div_cancel' hpm).symm
        conv => lhs; rw [hm_split]
        exact mobius_mul_prime_of_not_dvd hp hmp_pos hp_dvd_mp
      rw [hmn_eq, hm_eq, ih (m / p) hmp_lt hmp_pos hcop', Int.neg_mul]

private theorem sum_map_mul_left_int (c : Int) (xs : List Nat) (f : Nat → Int) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a t ih => simp [ih, Int.mul_add]

private theorem sum_flatMap_int {α β : Type} (xs : List α) (g : α → List β) (f : β → Int) :
    ((xs.flatMap g).map f).sum = (xs.map (fun a => ((g a).map f).sum)).sum := by
  induction xs with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem sum_divisors_mul_coprime_gen {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : m.Coprime n)
    (f g h : Nat → Int) (fm : ∀ a b, a ∣ m → b ∣ n → f (a * b) = g a * h b) :
    ((divisors (m * n)).map f).sum = ((divisors m).map g).sum * ((divisors n).map h).sum := by
  let prodList := (divisors m).flatMap (fun a => (divisors n).map (fun b => a * b))
  have hnd_prod : prodList.Nodup := by
    apply nodup_flatMap_of_disjoint (nodup_divisors m)
    · intro a ha
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ((mem_divisors hm).mp ha) hm
      exact nodup_map_of_inj (nodup_divisors n) (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left ha_pos h)
    · intro a1 ha1 a2 ha2 hne z hz1 hz2
      rcases List.mem_map.mp hz1 with ⟨b1, hb1, rfl⟩
      rcases List.mem_map.mp hz2 with ⟨b2, hb2, h⟩
      have ⟨heq, _⟩ := coprime_mul_eq_unique hcop
        ((mem_divisors hm).mp ha1) ((mem_divisors hn).mp hb1)
        ((mem_divisors hm).mp ha2) ((mem_divisors hn).mp hb2) h.symm
      exact hne heq
  have hmem : ∀ d, d ∈ divisors (m * n) ↔ d ∈ prodList := by
    intro d
    rw [mem_divisors (Nat.mul_pos hm hn), dvd_mul_coprime_iff hcop]
    simp only [prodList, List.mem_flatMap, List.mem_map, mem_divisors hm, mem_divisors hn]
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, b, ha, hb, rfl⟩
  rw [sum_map_eq_of_same_mem_int (nodup_divisors (m * n)) hnd_prod hmem f]
  rw [sum_flatMap_int]
  have hinner : ((divisors m).map (fun a => (((divisors n).map (fun b => a * b)).map f).sum)).sum
      = ((divisors m).map (fun a => g a * ((divisors n).map h).sum)).sum := by
    congr 1
    apply List.map_congr_left
    intro a ha
    rw [List.map_map]
    have hcongr : (divisors n).map (f ∘ fun b => a * b) = (divisors n).map (fun b => g a * h b) := by
      apply List.map_congr_left
      intro b hb
      exact fm a b ((mem_divisors hm).mp ha) ((mem_divisors hn).mp hb)
    rw [hcongr, sum_map_mul_left_int]
  rw [hinner]
  suffices ∀ (xs : List Nat) (c : Int) (k : Nat → Int),
      (xs.map (fun a => k a * c)).sum = (xs.map k).sum * c by
    exact this (divisors m) ((divisors n).map h).sum g
  intro xs c k
  induction xs with
  | nil => simp
  | cons a t ih => simp [ih, Int.add_mul]

private theorem sum_divisors_mul_coprime {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : m.Coprime n)
    (f : Nat → Int) (fm : ∀ a b, a ∣ m → b ∣ n → f (a * b) = f a * f b) :
    ((divisors (m * n)).map f).sum = ((divisors m).map f).sum * ((divisors n).map f).sum :=
  sum_divisors_mul_coprime_gen hm hn hcop f f f fm

private theorem sum_divisors_prime_pow {p : Nat} (hp : IsPrime p) (k : Nat) (f : Nat → Int) :
    ((divisors (p ^ k)).map f).sum = ((List.range (k + 1)).map (fun i => f (p ^ i))).sum := by
  have hpow_pos : 0 < p ^ k := Nat.pow_pos hp.pos
  let powList := (List.range (k + 1)).map (fun i => p ^ i)
  have hnd_pow : powList.Nodup :=
    nodup_map_of_inj List.nodup_range (fun x _ y _ h => hp.pow_inj h)
  have hmem : ∀ d, d ∈ divisors (p ^ k) ↔ d ∈ powList := by
    intro d
    rw [mem_divisors hpow_pos, hp.dvd_prime_pow_iff]
    simp only [powList, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hik, rfl⟩; exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hik, rfl⟩; exact ⟨i, by omega, rfl⟩
  rw [sum_map_eq_of_same_mem_int (nodup_divisors (p ^ k)) hnd_pow hmem f, List.map_map]
  rfl

-- Möbius orthogonality: ∑_{d | n} μ(d) = if n = 1 then 1 else 0
theorem sum_divisors_mobius {n : Nat} (hn : 1 ≤ n) :
    ((divisors n).map mobius).sum = if n = 1 then 1 else 0 := by
  induction n using nat_strong_ind with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      have hd1 : divisors 1 = [1] := by decide
      rw [hd1]
      simp [mobius_one]
    simp only [hn1, ↓reduceIte]
    have hn2 : 2 ≤ n := by omega
    let p := minPrimeFactor n
    have hp : IsPrime p := minPrimeFactor_isPrime hn2
    -- Factor out the highest power of p dividing n: n = p^k * m with k ≥ 1 and ¬ p ∣ m
    have hex : ∃ k m, 1 ≤ k ∧ 1 ≤ m ∧ ¬ p ∣ m ∧ n = p ^ k * m := by
      -- Inductively divide n by p while p ∣ n
      suffices ∀ t, 1 ≤ t → p ∣ t → ∃ k m, 1 ≤ k ∧ 1 ≤ m ∧ ¬ p ∣ m ∧ t = p ^ k * m from
        this n hn minPrimeFactor_dvd
      intro t
      induction t using nat_strong_ind with
      | h t iht =>
        intro ht hpt
        by_cases h2 : p ∣ t / p
        · have hlt : t / p < t := Nat.div_lt_self ht hp.1
          have hpos : 1 ≤ t / p := Nat.div_pos (Nat.le_of_dvd ht hpt) hp.pos
          rcases iht (t / p) hlt hpos h2 with ⟨k, m, hk, hm, hnd, heq⟩
          refine ⟨k + 1, m, by omega, hm, hnd, ?_⟩
          have hsplit : t = p * (t / p) := (Nat.mul_div_cancel' hpt).symm
          rw [hsplit, heq, Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc]
        · refine ⟨1, t / p, Nat.le_refl 1, Nat.div_pos (Nat.le_of_dvd ht hpt) hp.pos, h2, ?_⟩
          rw [Nat.pow_one, Nat.mul_div_cancel' hpt]
    rcases hex with ⟨k, m, hk, hm, hnd, hn_eq⟩
    rw [hn_eq]
    have hcop : (p ^ k).Coprime m := (hp.coprime_of_not_dvd hnd).pow_left k
    rw [sum_divisors_mul_coprime (Nat.pow_pos hp.pos) hm hcop mobius (fun a b ha hb =>
      mobius_mul_coprime (Nat.pos_of_dvd_of_pos ha (Nat.pow_pos hp.pos))
        (Nat.pos_of_dvd_of_pos hb hm) ((hcop.coprime_dvd_left ha).coprime_dvd_right hb))]
    rw [sum_divisors_prime_pow hp k mobius]
    have hzero : ((List.range (k + 1)).map (fun i => mobius (p ^ i))).sum = 0 := by
      cases k with
      | zero => omega
      | succ k' =>
        -- range (k' + 2) starts with 0, 1, then all ≥ 2 give 0
        have hstep : ∀ r, ((List.range (r + 2)).map (fun i => mobius (p ^ i))).sum = 0 := by
          intro r
          induction r with
          | zero =>
            simp [List.range_succ, mobius_prime_pow hp]
          | succ r ihr =>
            rw [List.range_succ, List.map_append, List.sum_append, ihr]
            simp [mobius_prime_pow hp]
        exact hstep k'
    rw [hzero, Int.zero_mul]

/-- The Ramanujan sum c(j, m) via Apostol's Theorem 8.6 (Möbius-divisor formula). -/
def ramanujan (j m : Nat) : Int :=
  ((divisors m).map (fun d => if d ∣ j then (d : Int) * mobius (m / d) else 0)).sum

-- FUNDAMENTAL CHARACTERIZATION: ∑_{d | m} c(j, d) = if m ∣ j then m else 0
-- This uniquely characterizes the trigonometric Ramanujan sum ∑_{gcd(a,m)=1} e^{2πi aj/m}.
theorem sum_divisors_ramanujan (j m : Nat) (hm : 1 ≤ m) :
    ((divisors m).map (fun d => ramanujan j d)).sum = if m ∣ j then (m : Int) else 0 := by
  -- Swap the double sum over e | d | m via pairs (e, k) with e * k = d | m
  -- Direct proof: rewrite RHS using sum_divisors_mobius on m / e!
  have hrhs : (if m ∣ j then (m : Int) else 0) =
      ((divisors m).map (fun e =>
        (if e ∣ j then (e : Int) else 0) * ((divisors (m / e)).map mobius).sum)).sum := by
    -- Only e = m has m / e = 1, where sum_divisors_mobius = 1; all other e | m have sum = 0!
    have hcongr : (divisors m).map (fun e =>
        (if e ∣ j then (e : Int) else 0) * ((divisors (m / e)).map mobius).sum) =
        (divisors m).map (fun e => if e = m then (if m ∣ j then (m : Int) else 0) else 0) := by
      apply List.map_congr_left
      intro e he
      have hem : e ∣ m := (mem_divisors hm).mp he
      have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hem hm
      have hdiv_pos : 1 ≤ m / e := Nat.div_pos (Nat.le_of_dvd hm hem) he_pos
      rw [sum_divisors_mobius hdiv_pos]
      by_cases heq : e = m
      · subst heq
        simp [Nat.div_self hm]
      · have hne1 : m / e ≠ 1 := by
          intro h1
          have := Nat.mul_div_cancel' hem
          rw [h1, Nat.mul_one] at this
          exact heq this
        simp [heq, hne1]
    rw [hcongr]
    -- Sum of (if e = m then c else 0) over Nodup list containing m is c
    have hm_mem : m ∈ divisors m := (mem_divisors hm).mpr (Nat.dvd_refl m)
    suffices ∀ (xs : List Nat) (c : Int), xs.Nodup → m ∈ xs →
        (xs.map (fun e => if e = m then c else 0)).sum = c by
      exact (this (divisors m) (if m ∣ j then (m : Int) else 0) (nodup_divisors m) hm_mem).symm
    intro xs c hnd hmem
    induction xs with
    | nil => simp at hmem
    | cons a t ih =>
      have ⟨hna, hndt⟩ := List.nodup_cons.mp hnd
      by_cases ham : a = m
      · subst ham
        have hzero : (t.map (fun e => if e = a then c else 0)).sum = 0 := by
          have : t.map (fun e => if e = a then c else 0) = t.map (fun _ => (0 : Int)) := by
            apply List.map_congr_left
            intro x hx
            have hxa : x ≠ a := fun h => hna (h ▸ hx)
            simp [hxa]
          rw [this]
          clear this hna hndt hmem ih hnd
          induction t with
          | nil => rfl
          | cons _ _ ih' => simp [ih']
        simp [hzero]
      · have hmt : m ∈ t := by
          rcases List.mem_cons.mp hmem with rfl | h
          · exact absurd rfl ham
          · exact h
        simp [ham, ih hndt hmt]
  rw [hrhs]
  -- Now both sides are sums over the exact same set of pairs (e, k) with e * k | m!
  let pairs1 := (divisors m).flatMap (fun d => (divisors d).map (fun e => (e, d / e)))
  let pairs2 := (divisors m).flatMap (fun e => (divisors (m / e)).map (fun k => (e, k)))
  let g : Nat × Nat → Int := fun p => if p.1 ∣ j then (p.1 : Int) * mobius p.2 else 0
  have h1 : ((divisors m).map (fun d => ramanujan j d)).sum = (pairs1.map g).sum := by
    rw [sum_flatMap_int]
    congr 1
    apply List.map_congr_left
    intro d _
    unfold ramanujan
    rw [List.map_map]
    rfl
  have h2 : ((divisors m).map (fun e =>
      (if e ∣ j then (e : Int) else 0) * ((divisors (m / e)).map mobius).sum)).sum =
      (pairs2.map g).sum := by
    rw [sum_flatMap_int]
    congr 1
    apply List.map_congr_left
    intro e _
    rw [List.map_map, ← sum_map_mul_left_int]
    congr 1
    apply List.map_congr_left
    intro k _
    by_cases h : e ∣ j <;> simp [g, h]
  rw [h1, h2]
  apply sum_map_eq_of_same_mem_int
  · apply nodup_flatMap_of_disjoint (nodup_divisors m)
    · intro d _
      exact nodup_map_of_inj (nodup_divisors d) (fun x _ y _ h => by cases h; rfl)
    · intro d1 hd1 d2 hd2 hne p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨e1, he1, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨e2, he2, h⟩
      have he_eq : e2 = e1 := congrArg Prod.fst h
      have hq_eq : d2 / e2 = d1 / e1 := congrArg Prod.snd h
      subst he_eq
      have hd1_pos : 0 < d1 := Nat.pos_of_dvd_of_pos ((mem_divisors hm).mp hd1) hm
      have hd2_pos : 0 < d2 := Nat.pos_of_dvd_of_pos ((mem_divisors hm).mp hd2) hm
      have he1_dvd : e2 ∣ d1 := (mem_divisors hd1_pos).mp he1
      have he2_dvd : e2 ∣ d2 := (mem_divisors hd2_pos).mp he2
      have hmul1 : e2 * (d1 / e2) = d1 := Nat.mul_div_cancel' he1_dvd
      have hmul2 : e2 * (d2 / e2) = d2 := Nat.mul_div_cancel' he2_dvd
      rw [hq_eq] at hmul2
      exact hne (hmul1.symm.trans hmul2)
  · apply nodup_flatMap_of_disjoint (nodup_divisors m)
    · intro e _
      exact nodup_map_of_inj (nodup_divisors (m / e)) (fun x _ y _ h => by cases h; rfl)
    · intro e1 _ e2 _ hne p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨k1, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨k2, _, h⟩
      have he_eq : e2 = e1 := congrArg Prod.fst h
      exact hne he_eq.symm
  · intro ⟨e, k⟩
    simp only [pairs1, pairs2, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨d, hd, e', he', hpair⟩
      have he_eq : e' = e := congrArg Prod.fst hpair
      have hk_eq : d / e' = k := congrArg Prod.snd hpair
      subst he_eq; subst hk_eq
      have hdm : d ∣ m := (mem_divisors hm).mp hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm hm
      have hed : e' ∣ d := (mem_divisors hd_pos).mp he'
      have hem : e' ∣ m := Nat.dvd_trans hed hdm
      have he_pos : 0 < e' := Nat.pos_of_dvd_of_pos hed hd_pos
      have hdiv_pos : 0 < m / e' := Nat.div_pos (Nat.le_of_dvd hm hem) he_pos
      refine ⟨e', (mem_divisors hm).mpr hem, d / e', ?_, rfl⟩
      rw [mem_divisors hdiv_pos]
      rcases hdm with ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      rw [Nat.mul_comm d t, Nat.mul_div_assoc t hed, Nat.mul_comm]
    · rintro ⟨e', he', k', hk', hpair⟩
      have he_eq : e' = e := congrArg Prod.fst hpair
      have hk_eq : k' = k := congrArg Prod.snd hpair
      subst he_eq; subst hk_eq
      have hem : e' ∣ m := (mem_divisors hm).mp he'
      have he_pos : 0 < e' := Nat.pos_of_dvd_of_pos hem hm
      have hdiv_pos : 0 < m / e' := Nat.div_pos (Nat.le_of_dvd hm hem) he_pos
      have hk_dvd : k' ∣ m / e' := (mem_divisors hdiv_pos).mp hk'
      have hk_pos : 0 < k' := Nat.pos_of_dvd_of_pos hk_dvd hdiv_pos
      have hek_dvd : e' * k' ∣ m := by
        have := Nat.mul_dvd_mul_left e' hk_dvd
        rwa [Nat.mul_div_cancel' hem] at this
      refine ⟨e' * k', (mem_divisors hm).mpr hek_dvd, e', ?_, ?_⟩
      · exact (mem_divisors (Nat.mul_pos he_pos hk_pos)).mpr (Nat.dvd_mul_right e' k')
      · rw [Nat.mul_div_cancel_left k' he_pos]

-- Uniqueness: any function f satisfying the Ramanujan divisor-sum identity equals ramanujan j
theorem ramanujan_unique {j : Nat} {f : Nat → Int}
    (hf : ∀ m, 1 ≤ m → ((divisors m).map f).sum = if m ∣ j then (m : Int) else 0) :
    ∀ m, 1 ≤ m → f m = ramanujan j m := by
  intro m
  induction m using nat_strong_ind with
  | h m ih =>
    intro hm
    have h1 := hf m hm
    have h2 := sum_divisors_ramanujan j m hm
    have heq : ((divisors m).map f).sum = ((divisors m).map (ramanujan j)).sum := h1.trans h2.symm
    -- Separate the m term from proper divisors (all < m)
    have hm_mem : m ∈ divisors m := (mem_divisors hm).mpr (Nat.dvd_refl m)
    have hsplit : ∀ (g : Nat → Int),
        ((divisors m).map g).sum = g m + (((divisors m).erase m).map g).sum := by
      intro g
      have hnd := nodup_divisors m
      suffices ∀ (xs : List Nat), m ∈ xs → (xs.map g).sum = g m + ((xs.erase m).map g).sum from
        this (divisors m) hm_mem
      intro xs hxs
      induction xs with
      | nil => simp at hxs
      | cons y ys ihy =>
        by_cases hym : y = m
        · subst hym; simp [List.erase_cons_head]
        · have hmy : m ∈ ys := by
            rcases List.mem_cons.mp hxs with rfl | h
            · exact absurd rfl hym
            · exact h
          have her : (y :: ys).erase m = y :: ys.erase m :=
            List.erase_cons_tail (by simp [beq_iff_eq, hym])
          rw [her, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihy hmy]
          omega
    rw [hsplit f, hsplit (ramanujan j)] at heq
    have hrest : (((divisors m).erase m).map f).sum = (((divisors m).erase m).map (ramanujan j)).sum := by
      congr 1
      apply List.map_congr_left
      intro d hd
      have hne : d ≠ m := by
        intro h
        rw [h] at hd
        exact not_mem_erase_of_nodup' (nodup_divisors m) hd
      have hdm : d ∣ m := (mem_divisors hm).mp (List.mem_of_mem_erase hd)
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdm hm
      have hd_le : d ≤ m := Nat.le_of_dvd hm hdm
      exact ih d (by omega) hd_pos
    omega

theorem ramanujan_gcd (j m : Nat) (hm : 1 ≤ m) :
    ramanujan j m = ramanujan (Nat.gcd j m) m := by
  unfold ramanujan
  congr 1
  apply List.map_congr_left
  intro d hd
  have hdm : d ∣ m := (mem_divisors hm).mp hd
  have hiff : d ∣ j ↔ d ∣ Nat.gcd j m :=
    ⟨fun hdj => Nat.dvd_gcd hdj hdm, fun h => Nat.dvd_trans h (Nat.gcd_dvd_left j m)⟩
  by_cases hdj : d ∣ j
  · simp [hdj, hiff.mp hdj]
  · simp [hdj, mt hiff.mpr hdj]

theorem ramanujan_mul_coprime (j : Nat) {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcop : m.Coprime n) :
    ramanujan j (m * n) = ramanujan j m * ramanujan j n := by
  unfold ramanujan
  apply sum_divisors_mul_coprime_gen hm hn hcop
  intro a b ha hb
  have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos ha hm
  have hb_pos : 1 ≤ b := Nat.pos_of_dvd_of_pos hb hn
  have hcop_ab : a.Coprime b := (hcop.coprime_dvd_left ha).coprime_dvd_right hb
  have hdvd_iff : a * b ∣ j ↔ a ∣ j ∧ b ∣ j :=
    ⟨fun h => ⟨Nat.dvd_trans (Nat.dvd_mul_right a b) h, Nat.dvd_trans (Nat.dvd_mul_left b a) h⟩,
     fun ⟨h1, h2⟩ => hcop_ab.mul_dvd_of_dvd_of_dvd h1 h2⟩
  have hdiv_eq : m * n / (a * b) = (m / a) * (n / b) := by
    rcases ha with ⟨ma, rfl⟩
    rcases hb with ⟨nb, rfl⟩
    rw [Nat.mul_div_cancel_left ma ha_pos, Nat.mul_div_cancel_left nb hb_pos]
    have hre : a * ma * (b * nb) = (a * b) * (ma * nb) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc ma b nb, Nat.mul_comm ma b, Nat.mul_assoc, ← Nat.mul_assoc]
    rw [hre, Nat.mul_div_cancel_left _ (Nat.mul_pos ha_pos hb_pos)]
  have hcop_q : (m / a).Coprime (n / b) :=
    (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd ha)).coprime_dvd_right (Nat.div_dvd_of_dvd hb)
  have hma_pos : 1 ≤ m / a := Nat.div_pos (Nat.le_of_dvd hm ha) ha_pos
  have hnb_pos : 1 ≤ n / b := Nat.div_pos (Nat.le_of_dvd hn hb) hb_pos
  by_cases hab : a * b ∣ j
  · have ⟨haj, hbj⟩ := hdvd_iff.mp hab
    simp only [hab, haj, hbj, ↓reduceIte, hdiv_eq, mobius_mul_coprime hma_pos hnb_pos hcop_q,
      Int.natCast_mul]
    rw [Int.mul_assoc (a : Int) (b : Int), ← Int.mul_assoc (b : Int) (mobius (m / a)),
        Int.mul_comm (b : Int) (mobius (m / a)), Int.mul_assoc (mobius (m / a)),
        ← Int.mul_assoc (a : Int)]
  · simp only [hab, ↓reduceIte]
    by_cases haj : a ∣ j
    · have hnbj : ¬ b ∣ j := fun hbj => hab (hdvd_iff.mpr ⟨haj, hbj⟩)
      simp [haj, hnbj]
    · simp [haj]

theorem ramanujan_prime_pow {p : Nat} (hp : IsPrime p) (a k : Nat) :
    ramanujan (p ^ a) (p ^ k) =
      if k = 0 then 1
      else if k ≤ a then ((p ^ (k - 1) * (p - 1) : Nat) : Int)
      else if a + 1 = k then -((p ^ a : Nat) : Int)
      else 0 := by
  unfold ramanujan
  rw [sum_divisors_prime_pow hp k]
  cases k with
  | zero =>
    simp [List.range_succ, mobius_one]
  | succ k' =>
    -- Every i ≤ k'+1 has p^(k'+1) / p^i = p^(k'+1 - i)
    have hterm : ∀ i ∈ List.range (k' + 2),
        (if p ^ i ∣ p ^ a then ((p ^ i : Nat) : Int) * mobius (p ^ (k' + 1) / p ^ i) else 0) =
        if i = k' + 1 then (if k' + 1 ≤ a then ((p ^ (k' + 1) : Nat) : Int) else 0)
        else if i = k' then (if k' ≤ a then -((p ^ k' : Nat) : Int) else 0)
        else 0 := by
      intro i hi
      have hik : i ≤ k' + 1 := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
      have hdiv : p ^ (k' + 1) / p ^ i = p ^ (k' + 1 - i) := by
        have hsplit : p ^ (k' + 1) = p ^ i * p ^ (k' + 1 - i) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hsplit, Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)]
      have hdvd_iff : p ^ i ∣ p ^ a ↔ i ≤ a := by
        constructor
        · intro h
          rcases hp.dvd_prime_pow_iff.mp h with ⟨j, hja, heq⟩
          have := hp.pow_inj heq
          omega
        · exact Nat.pow_dvd_pow p
      rw [hdiv, mobius_prime_pow hp]
      by_cases h1 : i = k' + 1
      · rw [h1] at hdvd_iff ⊢
        have hsub : k' + 1 - (k' + 1) = 0 := by omega
        rw [hsub]
        by_cases hle : k' + 1 ≤ a
        · simp [hdvd_iff.mpr hle, hle]
        · simp [mt hdvd_iff.mp hle, hle]
      · by_cases h2 : i = k'
        · rw [h2] at hdvd_iff ⊢
          have hsub : k' + 1 - k' = 1 := by omega
          rw [hsub]
          by_cases hle : k' ≤ a
          · simp [hdvd_iff.mpr hle, hle]
          · simp [mt hdvd_iff.mp hle, hle]
        · have hsub1 : k' + 1 - i ≠ 0 := by omega
          have hsub2 : k' + 1 - i ≠ 1 := by omega
          simp [h1, h2, hsub1, hsub2]
    have hmap_eq : ((List.range (k' + 2)).map (fun i =>
        if p ^ i ∣ p ^ a then ((p ^ i : Nat) : Int) * mobius (p ^ (k' + 1) / p ^ i) else 0)).sum =
      ((List.range (k' + 2)).map (fun i =>
        if i = k' + 1 then (if k' + 1 ≤ a then ((p ^ (k' + 1) : Nat) : Int) else 0)
        else if i = k' then (if k' ≤ a then -((p ^ k' : Nat) : Int) else 0)
        else 0)).sum := by
      congr 1
      exact List.map_congr_left hterm
    rw [hmap_eq]
    -- Split off the last two elements k' and k'+1 from List.range (k'+2)
    rw [List.range_succ, List.range_succ, List.map_append, List.sum_append,
        List.map_append, List.sum_append]
    have hinit : ((List.range k').map (fun i =>
        if i = k' + 1 then (if k' + 1 ≤ a then ((p ^ (k' + 1) : Nat) : Int) else 0)
        else if i = k' then (if k' ≤ a then -((p ^ k' : Nat) : Int) else 0)
        else 0)).sum = 0 := by
      have : (List.range k').map (fun i =>
          if i = k' + 1 then (if k' + 1 ≤ a then ((p ^ (k' + 1) : Nat) : Int) else 0)
          else if i = k' then (if k' ≤ a then -((p ^ k' : Nat) : Int) else 0)
          else 0) = (List.range k').map (fun _ => (0 : Int)) := by
        apply List.map_congr_left
        intro i hi
        have := List.mem_range.mp hi
        have h1 : i ≠ k' + 1 := by omega
        have h2 : i ≠ k' := by omega
        simp [h1, h2]
      rw [this]
      clear this
      induction (List.range k') with
      | nil => simp
      | cons _ _ ih => simp [ih]
    rw [hinit]
    simp only [List.map_singleton, List.sum_singleton, Int.zero_add,
      ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
    have hne : k' ≠ k' + 1 := by omega
    simp only [hne, ↓reduceIte]
    by_cases h1 : k' + 1 ≤ a
    · have h2 : k' ≤ a := by omega
      simp only [h1, h2, ↓reduceIte]
      have hp1 : 1 ≤ p := by have := hp.1; omega
      have hpow : p ^ (k' + 1) = p ^ k' * p := Nat.pow_succ p k'
      have hmul : p ^ k' * (p - 1) + p ^ k' = p ^ (k' + 1) := by
        rw [hpow, Nat.mul_sub, Nat.mul_one]
        have : p ^ k' ≤ p ^ k' * p := Nat.le_mul_of_pos_right _ hp.pos
        omega
      omega
    · by_cases h2 : a + 1 = k' + 1
      · have ha : k' = a := by omega
        subst ha
        simp [h1]
      · have hnot : ¬ k' ≤ a := by omega
        have hne2 : a ≠ k' := by omega
        simp [h1, hnot, hne2]

/-! ## Section 5: Direct Spectral Energy and Exact Matrix Reduction for n = p^2 q^3 -/

/-- The j-th adjacency eigenvalue of ICG(n, D), via So (2006) / Klotz–Sander (2007). -/
def eigenvalue (n : Nat) (D : List Nat) (j : Nat) : Int :=
  (D.map (fun d => ramanujan j (n / d))).sum

/-- The graph energy E(n, D) = ∑_{j=0}^{n-1} |λ_j(D)| of ICG(n, D). -/
def icgEnergy (n : Nat) (D : List Nat) : Nat :=
  ((List.range n).map (fun j => (eigenvalue n D j).natAbs)).sum

/-- A valid set of proper divisors of n (represented as a duplicate-free list). -/
def IsProperDivisorSet (n : Nat) (D : List Nat) : Prop :=
  D.Nodup ∧ ∀ d ∈ D, d ∣ n ∧ d < n

/-- Extensional equality of divisor sets. -/
def SameSet (D1 D2 : List Nat) : Prop :=
  ∀ d, d ∈ D1 ↔ d ∈ D2

/-- Roldán's conjectured unique maximiser D* = {1, p^2, pq, q^2, p^2 q^2, p q^3}. -/
def dStarList (p q : Nat) : List Nat :=
  [1, p ^ 2, p * q, q ^ 2, p ^ 2 * q ^ 2, p * q ^ 3]

/-- Secondary maximiser for q = 2: D' = {1, 2, 4, p^2, 2 p^2, 4 p^2, 8 p}. -/
def dTieList (p : Nat) : List Nat :=
  [1, 2, 4, p ^ 2, 2 * p ^ 2, 4 * p ^ 2, 8 * p]

/-- Indicator structure for the 11 proper divisor exponent pairs (c, f) ∈ {0,1,2}×{0,1,2,3} \ {(2,3)}. -/
structure Ind11 where
  x00 : Bool
  x01 : Bool
  x02 : Bool
  x03 : Bool
  x10 : Bool
  x11 : Bool
  x12 : Bool
  x13 : Bool
  x20 : Bool
  x21 : Bool
  x22 : Bool
  deriving DecidableEq

def Ind11.get (X : Ind11) (c f : Nat) : Int :=
  let b :=
    match c, f with
    | 0, 0 => X.x00 | 0, 1 => X.x01 | 0, 2 => X.x02 | 0, 3 => X.x03
    | 1, 0 => X.x10 | 1, 1 => X.x11 | 1, 2 => X.x12 | 1, 3 => X.x13
    | 2, 0 => X.x20 | 2, 1 => X.x21 | 2, 2 => X.x22
    | _, _ => false
  if b then 1 else 0

def indStar : Ind11 :=
  ⟨true, false, true, false, false, true, false, true, true, false, true⟩

def indTie : Ind11 :=
  ⟨true, true, true, false, false, false, false, true, true, true, true⟩

def indOf (p q : Nat) (D : List Nat) : Ind11 :=
  ⟨decide (1 ∈ D), decide (q ∈ D), decide (q ^ 2 ∈ D), decide (q ^ 3 ∈ D),
   decide (p ∈ D), decide (p * q ∈ D), decide (p * q ^ 2 ∈ D), decide (p * q ^ 3 ∈ D),
   decide (p ^ 2 ∈ D), decide (p ^ 2 * q ∈ D), decide (p ^ 2 * q ^ 2 ∈ D)⟩

/-- Unweighted Ramanujan table A_{a, c}(p) = c(p^a, p^{2-c}). -/
def aFactor (p : Int) (a c : Nat) : Int :=
  match a, c with
  | 0, 0 => 0           | 0, 1 => -1    | 0, 2 => 1
  | 1, 0 => -p          | 1, 1 => p - 1 | 1, 2 => 1
  | 2, 0 => p * (p - 1) | 2, 1 => p - 1 | 2, 2 => 1
  | _, _ => 0

/-- Unweighted Ramanujan table B_{b, f}(q) = c(q^b, q^{3-f}). -/
def bFactor (q : Int) (b f : Nat) : Int :=
  match b, f with
  | 0, 0 => 0               | 0, 1 => 0           | 0, 2 => -1    | 0, 3 => 1
  | 1, 0 => 0               | 1, 1 => -q          | 1, 2 => q - 1 | 1, 3 => 1
  | 2, 0 => -(q * q)        | 2, 1 => q * (q - 1) | 2, 2 => q - 1 | 2, 3 => 1
  | 3, 0 => q * q * (q - 1) | 3, 1 => q * (q - 1) | 3, 2 => q - 1 | 3, 3 => 1
  | _, _ => 0

def phiP (p : Int) (a : Nat) : Int :=
  match a with
  | 0 => p * (p - 1)
  | 1 => p - 1
  | 2 => 1
  | _ => 0

def phiQ (q : Int) (b : Nat) : Int :=
  match b with
  | 0 => q * q * (q - 1)
  | 1 => q * (q - 1)
  | 2 => q - 1
  | 3 => 1
  | _ => 0

/-- Symmetric weighted Ramanujan matrix M_p(p)_{a,c} = φ(p^{2-a}) c(p^a, p^{2-c}). -/
def mpMat (p : Int) (a c : Nat) : Int := phiP p a * aFactor p a c

/-- Symmetric weighted Ramanujan matrix M_q(q)_{b,f} = φ(q^{3-b}) c(q^b, q^{3-f}). -/
def mqMat (q : Int) (b f : Nat) : Int := phiQ q b * bFactor q b f

/-- Unweighted eigenvalue λ_{a,b}(X) = ∑_{(c,f)} X_{c,f} A_{a,c}(p) B_{b,f}(q). -/
def lamAB (p q : Int) (X : Ind11) (a b : Nat) : Int :=
  let r (c : Nat) : Int :=
    X.get c 0 * bFactor q b 0 + X.get c 1 * bFactor q b 1 +
    X.get c 2 * bFactor q b 2 + X.get c 3 * bFactor q b 3
  aFactor p a 0 * r 0 + aFactor p a 1 * r 1 + aFactor p a 2 * r 2

/-- Weighted eigenvalue T_{a,b}(X) = (M_p(p) X M_q(q)^T)_{a,b}. -/
def weightedEntry (p q : Int) (X : Ind11) (a b : Nat) : Int :=
  let r (c : Nat) : Int :=
    X.get c 0 * mqMat q b 0 + X.get c 1 * mqMat q b 1 +
    X.get c 2 * mqMat q b 2 + X.get c 3 * mqMat q b 3
  mpMat p a 0 * r 0 + mpMat p a 1 * r 1 + mpMat p a 2 * r 2

theorem weightedEntry_eq (p q : Int) (X : Ind11) (a b : Nat) :
    weightedEntry p q X a b = phiP p a * phiQ q b * lamAB p q X a b := by
  simp only [weightedEntry, lamAB, mpMat, mqMat]
  grind

/-- Entrywise ℓ1-norm ||M_p(p) X M_q(q)^T||_1. -/
def matrixEnergy (p q : Int) (X : Ind11) : Nat :=
  let row (a : Nat) : Nat :=
    (weightedEntry p q X a 0).natAbs + (weightedEntry p q X a 1).natAbs +
    (weightedEntry p q X a 2).natAbs + (weightedEntry p q X a 3).natAbs
  row 0 + row 1 + row 2

-- Helper lemmas connecting prime-power Ramanujan sums and totients to aFactor, bFactor, phiP, phiQ
private theorem ramanujan_p_table {p : Nat} (hp : IsPrime p) (a c : Nat) (ha : a ≤ 2) (hc : c ≤ 2) :
    ramanujan (p ^ a) (p ^ (2 - c)) = aFactor (p : Int) a c := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  rw [ramanujan_prime_pow hp]
  match a, c with
  | 0, 0 => simp [aFactor]
  | 0, 1 => simp [aFactor]
  | 0, 2 => simp [aFactor]
  | 1, 0 => simp [aFactor]
  | 1, 1 => simp [aFactor, Int.natCast_sub hp1]
  | 1, 2 => simp [aFactor]
  | 2, 0 =>
    simp only [Nat.sub_zero, Nat.le_refl, Nat.reduceSub, Nat.pow_one,
      aFactor, Int.natCast_mul, Int.natCast_sub hp1, Int.natCast_one, ↓reduceIte]
    have h20 : (2 : Nat) ≠ 0 := by decide
    simp [h20]
  | 2, 1 => simp [aFactor, Int.natCast_sub hp1]
  | 2, 2 => simp [aFactor]

private theorem ramanujan_q_table {q : Nat} (hq : IsPrime q) (b f : Nat) (hb : b ≤ 3) (hf : f ≤ 3) :
    ramanujan (q ^ b) (q ^ (3 - f)) = bFactor (q : Int) b f := by
  have hq1 : 1 ≤ q := by have := hq.1; omega
  rw [ramanujan_prime_pow hq]
  match b, f with
  | 0, 0 => simp [bFactor]
  | 0, 1 => simp [bFactor]
  | 0, 2 => simp [bFactor]
  | 0, 3 => simp [bFactor]
  | 1, 0 => simp [bFactor]
  | 1, 1 => simp [bFactor]
  | 1, 2 => simp [bFactor, Int.natCast_sub hq1]
  | 1, 3 => simp [bFactor]
  | 2, 0 => simp [bFactor, Nat.pow_two, Int.natCast_mul]
  | 2, 1 => simp [bFactor, Int.natCast_mul, Int.natCast_sub hq1]
  | 2, 2 => simp [bFactor, Int.natCast_sub hq1]
  | 2, 3 => simp [bFactor]
  | 3, 0 => simp [bFactor, Nat.pow_two, Int.natCast_mul, Int.natCast_sub hq1]
  | 3, 1 => simp [bFactor, Int.natCast_mul, Int.natCast_sub hq1]
  | 3, 2 => simp [bFactor, Int.natCast_sub hq1]
  | 3, 3 => simp [bFactor]

private theorem totient_p_table {p : Nat} (hp : IsPrime p) (a : Nat) (ha : a ≤ 2) :
    (totient (p ^ (2 - a)) : Int) = phiP (p : Int) a := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  match a with
  | 0 =>
    simp only [Nat.sub_zero, totient_prime_pow hp (by omega : 1 ≤ 2), Nat.reduceSub, Nat.pow_one,
      phiP, Int.natCast_mul, Int.natCast_sub hp1, Int.natCast_one]
  | 1 =>
    simp only [Nat.reduceSub, totient_prime_pow hp (by omega : 1 ≤ 1), Nat.sub_self, Nat.pow_zero,
      Nat.one_mul, phiP, Int.natCast_sub hp1, Int.natCast_one]
  | 2 =>
    simp [totient_one, phiP]

private theorem totient_q_table {q : Nat} (hq : IsPrime q) (b : Nat) (hb : b ≤ 3) :
    (totient (q ^ (3 - b)) : Int) = phiQ (q : Int) b := by
  have hq1 : 1 ≤ q := by have := hq.1; omega
  match b with
  | 0 =>
    simp only [Nat.sub_zero, totient_prime_pow hq (by omega : 1 ≤ 3), Nat.reduceSub, Nat.pow_two,
      phiQ, Int.natCast_mul, Int.natCast_sub hq1, Int.natCast_one]
  | 1 =>
    simp only [Nat.reduceSub, totient_prime_pow hq (by omega : 1 ≤ 2), Nat.pow_one,
      phiQ, Int.natCast_mul, Int.natCast_sub hq1, Int.natCast_one]
  | 2 =>
    simp only [Nat.reduceSub, totient_prime_pow hq (by omega : 1 ≤ 1), Nat.sub_self, Nat.pow_zero,
      Nat.one_mul, phiQ, Int.natCast_sub hq1, Int.natCast_one]
  | 3 =>
    simp [totient_one, phiQ]

-- Core Ramanujan evaluation at gcd(j, p^2 q^3) = p^a q^b and proper divisor d = p^c q^f
private theorem ramanujan_at_gcd_p2q3 {p q j a b c f : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q)
    (ha : a ≤ 2) (hb : b ≤ 3) (hc : c ≤ 2) (hf : f ≤ 3)
    (hgcd : Nat.gcd j (p ^ 2 * q ^ 3) = p ^ a * q ^ b) :
    ramanujan j (p ^ 2 * q ^ 3 / (p ^ c * q ^ f)) = aFactor (p : Int) a c * bFactor (q : Int) b f := by
  have hdiv : p ^ 2 * q ^ 3 / (p ^ c * q ^ f) = p ^ (2 - c) * q ^ (3 - f) := by
    have hsplit : p ^ 2 * q ^ 3 = (p ^ c * q ^ f) * (p ^ (2 - c) * q ^ (3 - f)) := by
      have hp_s : p ^ 2 = p ^ c * p ^ (2 - c) := by rw [← Nat.pow_add]; congr 1; omega
      have hq_s : q ^ 3 = q ^ f * q ^ (3 - f) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hp_s, hq_s]
      rw [Nat.mul_assoc, ← Nat.mul_assoc (p ^ (2 - c)), Nat.mul_comm (p ^ (2 - c)) (q ^ f),
          Nat.mul_assoc, ← Nat.mul_assoc]
    rw [hsplit, Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos))]
  rw [hdiv]
  have hcop : (p ^ (2 - c)).Coprime (q ^ (3 - f)) := (hp.coprime_of_ne hq hne).pow _ _
  rw [ramanujan_mul_coprime j (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos) hcop]
  -- Reduce j to gcd(j, p^(2-c)) = p^(min a (2-c))? Even easier: gcd(j, p^(2-c)) = gcd(p^a, p^(2-c))!
  have hgp : Nat.gcd j (p ^ (2 - c)) = Nat.gcd (p ^ a) (p ^ (2 - c)) := by
    have hsub : p ^ (2 - c) ∣ p ^ 2 * q ^ 3 :=
      Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) (Nat.dvd_mul_right _ _)
    have h1 : Nat.gcd j (p ^ (2 - c)) = Nat.gcd (Nat.gcd j (p ^ 2 * q ^ 3)) (p ^ (2 - c)) := by
      apply Nat.dvd_antisymm
      · exact Nat.dvd_gcd (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_right _ _) hsub))
          (Nat.gcd_dvd_right _ _)
      · exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
          (Nat.gcd_dvd_right _ _)
    rw [h1, hgcd]
    have hcop_qb : (q ^ b).Coprime (p ^ (2 - c)) := ((hp.coprime_of_ne hq hne).symm).pow _ _
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have hdiv_all : Nat.gcd (p ^ a * q ^ b) (p ^ (2 - c)) ∣ p ^ a * q ^ b := Nat.gcd_dvd_left _ _
      have hcop_g : (Nat.gcd (p ^ a * q ^ b) (p ^ (2 - c))).Coprime (q ^ b) :=
        hcop_qb.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
      exact hcop_g.dvd_of_dvd_mul_right hdiv_all
    · exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_right _ _))
        (Nat.gcd_dvd_right _ _)
  have hgq : Nat.gcd j (q ^ (3 - f)) = Nat.gcd (q ^ b) (q ^ (3 - f)) := by
    have hsub : q ^ (3 - f) ∣ p ^ 2 * q ^ 3 :=
      Nat.dvd_trans (Nat.pow_dvd_pow q (by omega)) (Nat.dvd_mul_left _ _)
    have h1 : Nat.gcd j (q ^ (3 - f)) = Nat.gcd (Nat.gcd j (p ^ 2 * q ^ 3)) (q ^ (3 - f)) := by
      apply Nat.dvd_antisymm
      · exact Nat.dvd_gcd (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_right _ _) hsub))
          (Nat.gcd_dvd_right _ _)
      · exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
          (Nat.gcd_dvd_right _ _)
    rw [h1, hgcd]
    have hcop_pa : (p ^ a).Coprime (q ^ (3 - f)) := (hp.coprime_of_ne hq hne).pow _ _
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have hdiv_all : Nat.gcd (p ^ a * q ^ b) (q ^ (3 - f)) ∣ p ^ a * q ^ b := Nat.gcd_dvd_left _ _
      have hcop_g : (Nat.gcd (p ^ a * q ^ b) (q ^ (3 - f))).Coprime (p ^ a) :=
        hcop_pa.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
      exact hcop_g.dvd_of_dvd_mul_left hdiv_all
    · exact Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_left _ _))
        (Nat.gcd_dvd_right _ _)
  rw [ramanujan_gcd j (p ^ (2 - c)) (Nat.pow_pos hp.pos), hgp,
      ← ramanujan_gcd (p ^ a) (p ^ (2 - c)) (Nat.pow_pos hp.pos)]
  rw [ramanujan_gcd j (q ^ (3 - f)) (Nat.pow_pos hq.pos), hgq,
      ← ramanujan_gcd (q ^ b) (q ^ (3 - f)) (Nat.pow_pos hq.pos)]
  rw [ramanujan_p_table hp a c ha hc, ramanujan_q_table hq b f hb hf]

-- List of all 11 proper divisor exponent pairs
private def properExps : List (Nat × Nat) :=
  [(0,0), (0,1), (0,2), (0,3), (1,0), (1,1), (1,2), (1,3), (2,0), (2,1), (2,2)]

-- Eigenvalue at any j with gcd(j, p^2 q^3) = p^a q^b equals lamAB p q (indOf p q D) a b
theorem eigenvalue_eq_lamAB {p q j a b : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q)
    (ha : a ≤ 2) (hb : b ≤ 3) (hgcd : Nat.gcd j (p ^ 2 * q ^ 3) = p ^ a * q ^ b)
    {D : List Nat} (hD : IsProperDivisorSet (p ^ 2 * q ^ 3) D) :
    eigenvalue (p ^ 2 * q ^ 3) D j = lamAB (p : Int) (q : Int) (indOf p q D) a b := by
  let allProper := properExps.map (fun cf => p ^ cf.1 * q ^ cf.2)
  have hnd_all : allProper.Nodup := by
    apply nodup_map_of_inj (by decide : properExps.Nodup)
    intro x _ y _ h
    have ⟨h1, h2⟩ := p2q3_exp_unique hp hq hne h
    cases x; cases y; simp at h1 h2; subst h1; subst h2; rfl
  let filt := allProper.filter (fun d => decide (d ∈ D))
  have hsame : ∀ d, d ∈ D ↔ d ∈ filt := by
    intro d
    simp only [filt, allProper, List.mem_filter, List.mem_map, decide_eq_true_eq]
    constructor
    · intro hd
      refine ⟨?_, hd⟩
      have ⟨hdvd, hlt⟩ := hD.2 d hd
      rcases (dvd_p2q3_iff hp hq hne).mp hdvd with ⟨c, f, hc, hf, rfl⟩
      have hne23 : ¬ (c = 2 ∧ f = 3) := by
        rintro ⟨rfl, rfl⟩; omega
      refine ⟨(c, f), ?_, rfl⟩
      match c, f with
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 2 => decide
      | 2, 3 => exact absurd ⟨rfl, rfl⟩ hne23
    · exact fun ⟨_, hd⟩ => hd
  unfold eigenvalue
  rw [sum_map_eq_of_same_mem_int hD.1 (hnd_all.filter _) hsame]
  -- Convert filtered sum over allProper to conditional sum over properExps
  have hfilt_sum : ∀ (xs : List Nat) (P : Nat → Bool) (f : Nat → Int),
      ((xs.filter P).map f).sum = (xs.map (fun x => if P x then f x else 0)).sum := by
    intro xs P f
    induction xs with
    | nil => simp
    | cons x t ih =>
      cases h : P x <;> simp [h, ih]
  rw [hfilt_sum, List.map_map]
  -- Evaluate each of the 11 terms!
  simp only [properExps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Function.comp, Nat.pow_zero, Nat.pow_one, Nat.one_mul, Nat.mul_one]
  -- Rewrite every ramanujan j (p^2 q^3 / (p^c q^f)) via ramanujan_at_gcd_p2q3
  have r00 := ramanujan_at_gcd_p2q3 hp hq hne ha hb (by omega : 0 ≤ 2) (by omega : 0 ≤ 3) hgcd
  have r01 := ramanujan_at_gcd_p2q3 hp hq hne ha hb (by omega : 0 ≤ 2) (by omega : 1 ≤ 3) hgcd
  have r02 := ramanujan_at_gcd_p2q3 hp hq hne ha hb (by omega : 0 ≤ 2) (by omega : 2 ≤ 3) hgcd
  have r03 := ramanujan_at_gcd_p2q3 hp hq hne ha hb (by omega : 0 ≤ 2) (by omega : 3 ≤ 3) hgcd
  have r10 := ramanujan_at_gcd_p2q3 hp hq hne ha hb (by omega : 1 ≤ 2) (by omega : 0 ≤ 3) hgcd
  have r11 := ramanujan_at_gcd_p2q3 hp hq hne ha hb (by omega : 1 ≤ 2) (by omega : 1 ≤ 3) hgcd
  have r12 := ramanujan_at_gcd_p2q3 hp hq hne ha hb (by omega : 1 ≤ 2) (by omega : 2 ≤ 3) hgcd
  have r13 := ramanujan_at_gcd_p2q3 hp hq hne ha hb (by omega : 1 ≤ 2) (by omega : 3 ≤ 3) hgcd
  have r20 := ramanujan_at_gcd_p2q3 hp hq hne ha hb (by omega : 2 ≤ 2) (by omega : 0 ≤ 3) hgcd
  have r21 := ramanujan_at_gcd_p2q3 hp hq hne ha hb (by omega : 2 ≤ 2) (by omega : 1 ≤ 3) hgcd
  have r22 := ramanujan_at_gcd_p2q3 hp hq hne ha hb (by omega : 2 ≤ 2) (by omega : 2 ≤ 3) hgcd
  simp only [Nat.pow_zero, Nat.pow_one, Nat.one_mul, Nat.mul_one] at r00 r01 r02 r03 r10 r11 r12 r13 r20 r21 r22
  rw [r00, r01, r02, r03, r10, r11, r12, r13, r20, r21, r22]
  unfold lamAB Ind11.get indOf
  have hite : ∀ (b : Bool) (u v : Int), (if b then u * v else 0) = u * ((if b then 1 else 0) * v) := by
    intro b u v; cases b <;> simp
  simp only [hite]
  grind

-- All 12 divisor exponent pairs of p^2 q^3
private def allExps : List (Nat × Nat) :=
  [(0,0), (0,1), (0,2), (0,3), (1,0), (1,1), (1,2), (1,3), (2,0), (2,1), (2,2), (2,3)]

-- Main spectral reduction: E(p^2 q^3, D) = ||M_p(p) X_D M_q(q)^T||_1
theorem icgEnergy_eq_matrixEnergy {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q)
    {D : List Nat} (hD : IsProperDivisorSet (p ^ 2 * q ^ 3) D) :
    icgEnergy (p ^ 2 * q ^ 3) D = matrixEnergy (p : Int) (q : Int) (indOf p q D) := by
  let n := p ^ 2 * q ^ 3
  -- Partition List.range n into the 12 gcd classes (a, b) ∈ allExps
  let bucket (ab : Nat × Nat) : List Nat :=
    (List.range n).filter (fun j => decide (Nat.gcd j n = p ^ ab.1 * q ^ ab.2))
  let partitioned := allExps.flatMap bucket
  have hnd_part : partitioned.Nodup := by
    apply nodup_flatMap_of_disjoint (by decide : allExps.Nodup)
    · intro ab _; exact List.nodup_range.filter _
    · intro ab1 _ ab2 _ hne_ab j hj1 hj2
      simp only [bucket, List.mem_filter, decide_eq_true_eq] at hj1 hj2
      have heq : p ^ ab1.1 * q ^ ab1.2 = p ^ ab2.1 * q ^ ab2.2 := hj1.2.symm.trans hj2.2
      have ⟨h1, h2⟩ := p2q3_exp_unique hp hq hne heq
      cases ab1; cases ab2; simp at h1 h2; subst h1; subst h2; exact hne_ab rfl
  have hsame : ∀ j, j ∈ List.range n ↔ j ∈ partitioned := by
    intro j
    simp only [partitioned, bucket, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hj
      have hgdvd : Nat.gcd j n ∣ p ^ 2 * q ^ 3 := Nat.gcd_dvd_right j n
      rcases (dvd_p2q3_iff hp hq hne).mp hgdvd with ⟨a, b, ha, hb, hgcd⟩
      refine ⟨(a, b), ?_, hj, hgcd⟩
      match a, b with
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 2 | 2, 3 => decide
    · rintro ⟨_, _, hj, _⟩; exact hj
  unfold icgEnergy
  change ((List.range n).map (fun j => (eigenvalue n D j).natAbs)).sum = _
  rw [sum_map_eq_of_same_mem_nat List.nodup_range hnd_part hsame]
  -- Sum over flatMap = sum over allExps of sum over each bucket
  have hsum_flat : ∀ (xs : List (Nat × Nat)) (g : Nat × Nat → List Nat) (f : Nat → Nat),
      ((xs.flatMap g).map f).sum = (xs.map (fun ab => ((g ab).map f).sum)).sum := by
    intro xs g f
    induction xs with
    | nil => simp
    | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  rw [hsum_flat]
  -- Evaluate each bucket sum: constant value |(lamAB a b)| repeated (totient (p^(2-a)) * totient (q^(3-b))) times!
  have hbucket : ∀ ab ∈ allExps,
      ((bucket ab).map (fun j => (eigenvalue n D j).natAbs)).sum =
      (weightedEntry (p : Int) (q : Int) (indOf p q D) ab.1 ab.2).natAbs := by
    intro ⟨a, b⟩ hab
    have ⟨ha, hb⟩ : a ≤ 2 ∧ b ≤ 3 := by
      simp only [allExps, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
      omega
    have hconst : (bucket (a, b)).map (fun j => (eigenvalue n D j).natAbs) =
        (bucket (a, b)).map (fun _ => (lamAB (p : Int) (q : Int) (indOf p q D) a b).natAbs) := by
      apply List.map_congr_left
      intro j hj
      simp only [bucket, List.mem_filter, decide_eq_true_eq] at hj
      rw [eigenvalue_eq_lamAB hp hq hne ha hb hj.2 hD]
    rw [hconst]
    have hsum_const : ∀ (xs : List Nat) (c : Nat), (xs.map (fun _ => c)).sum = xs.length * c := by
      intro xs c
      induction xs with
      | nil => simp
      | cons _ _ ih => simp [ih, Nat.succ_mul, Nat.add_comm]
    rw [hsum_const]
    have hlen : (bucket (a, b)).length = totient (p ^ (2 - a)) * totient (q ^ (3 - b)) := by
      rw [← List.countP_eq_length_filter]
      have hdvd : p ^ a * q ^ b ∣ n :=
        Nat.mul_dvd_mul (Nat.pow_dvd_pow p ha) (Nat.pow_dvd_pow q hb)
      rw [count_gcd_eq_totient (Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos)) hdvd]
      have hdiv : n / (p ^ a * q ^ b) = p ^ (2 - a) * q ^ (3 - b) := by
        have hsplit : n = (p ^ a * q ^ b) * (p ^ (2 - a) * q ^ (3 - b)) := by
          have hp_s : p ^ 2 = p ^ a * p ^ (2 - a) := by rw [← Nat.pow_add]; congr 1; omega
          have hq_s : q ^ 3 = q ^ b * q ^ (3 - b) := by rw [← Nat.pow_add]; congr 1; omega
          change p ^ 2 * q ^ 3 = _
          rw [hp_s, hq_s]
          rw [Nat.mul_assoc, ← Nat.mul_assoc (p ^ (2 - a)), Nat.mul_comm (p ^ (2 - a)) (q ^ b),
              Nat.mul_assoc, ← Nat.mul_assoc]
        rw [hsplit, Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos))]
      rw [hdiv]
      exact totient_mul_of_coprime ((hp.coprime_of_ne hq hne).pow _ _)
    rw [hlen, weightedEntry_eq]
    rw [← totient_p_table hp a ha, ← totient_q_table hq b hb]
    rw [← Int.natCast_mul, Int.natAbs_mul, Int.natAbs_natCast]
  have hcongr := List.map_congr_left hbucket
  rw [hcongr]
  simp only [allExps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, matrixEnergy]
  omega

-- Helper: dStarList p q is a valid nonempty proper divisor set and indOf (dStarList p q) = indStar
theorem dStarList_isProper {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    IsProperDivisorSet (p ^ 2 * q ^ 3) (dStarList p q) := by
  have hp2 := hp.1
  have hq2 := hq.1
  have hlt_pow : ∀ a b, a ≤ 2 → b ≤ 3 → ¬ (a = 2 ∧ b = 3) → p ^ a * q ^ b < p ^ 2 * q ^ 3 := by
    intro a b ha hb hne23
    have hpa : p ^ a ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos ha
    have hqb : q ^ b ≤ q ^ 3 := Nat.pow_le_pow_right hq.pos hb
    by_cases ha2 : a < 2
    · have hlt1 : p ^ a < p ^ 2 := Nat.pow_lt_pow_right hp2 ha2
      calc p ^ a * q ^ b ≤ p ^ a * q ^ 3 := Nat.mul_le_mul_left _ hqb
        _ < p ^ 2 * q ^ 3 := Nat.mul_lt_mul_of_pos_right hlt1 (Nat.pow_pos hq.pos)
    · have hb3 : b < 3 := by omega
      have hlt2 : q ^ b < q ^ 3 := Nat.pow_lt_pow_right hq2 hb3
      calc p ^ a * q ^ b ≤ p ^ 2 * q ^ b := Nat.mul_le_mul_right _ hpa
        _ < p ^ 2 * q ^ 3 := Nat.mul_lt_mul_of_pos_left hlt2 (Nat.pow_pos hp.pos)
  constructor
  · -- Nodup via p2q3_exp_unique
    let expsStar : List (Nat × Nat) := [(0,0), (2,0), (1,1), (0,2), (2,2), (1,3)]
    have heq : dStarList p q = expsStar.map (fun cf => p ^ cf.1 * q ^ cf.2) := by
      simp [dStarList, expsStar]
    rw [heq]
    apply nodup_map_of_inj (by decide : expsStar.Nodup)
    intro x _ y _ h
    have ⟨h1, h2⟩ := p2q3_exp_unique hp hq hne h
    cases x; cases y; simp at h1 h2; subst h1; subst h2; rfl
  · intro d hd
    simp only [dStarList, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.one_dvd _, by simpa using hlt_pow 0 0 (by omega) (by omega) (by omega)⟩
    · exact ⟨Nat.dvd_mul_right _ _, by simpa using hlt_pow 2 0 (by omega) (by omega) (by omega)⟩
    · exact ⟨by simpa using Nat.mul_dvd_mul (Nat.pow_dvd_pow p (by omega : 1 ≤ 2)) (Nat.pow_dvd_pow q (by omega : 1 ≤ 3)),
        by simpa using hlt_pow 1 1 (by omega) (by omega) (by omega)⟩
    · exact ⟨Nat.dvd_trans (Nat.pow_dvd_pow q (by omega : 2 ≤ 3)) (Nat.dvd_mul_left _ _),
        by simpa using hlt_pow 0 2 (by omega) (by omega) (by omega)⟩
    · exact ⟨Nat.mul_dvd_mul (Nat.dvd_refl _) (Nat.pow_dvd_pow q (by omega : 2 ≤ 3)),
        by simpa using hlt_pow 2 2 (by omega) (by omega) (by omega)⟩
    · exact ⟨by simpa using Nat.mul_dvd_mul (Nat.pow_dvd_pow p (by omega : 1 ≤ 2)) (Nat.dvd_refl (q ^ 3)),
        by simpa using hlt_pow 1 3 (by omega) (by omega) (by omega)⟩

theorem indOf_dStarList {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    indOf p q (dStarList p q) = indStar := by
  have hne_exp : ∀ a1 b1 a2 b2, (a1 ≠ a2 ∨ b1 ≠ b2) → p ^ a1 * q ^ b1 ≠ p ^ a2 * q ^ b2 := by
    intro a1 b1 a2 b2 h hEq
    have ⟨h1, h2⟩ := p2q3_exp_unique hp hq hne hEq
    omega
  -- Check each of the 11 memberships in dStarList p q
  have hm00 : 1 ∈ dStarList p q := by simp [dStarList]
  have hm20 : p ^ 2 ∈ dStarList p q := by simp [dStarList]
  have hm11 : p * q ∈ dStarList p q := by simp [dStarList]
  have hm02 : q ^ 2 ∈ dStarList p q := by simp [dStarList]
  have hm22 : p ^ 2 * q ^ 2 ∈ dStarList p q := by simp [dStarList]
  have hm13 : p * q ^ 3 ∈ dStarList p q := by simp [dStarList]
  have hnm : ∀ a b, (a, b) ∉ ([(0,0), (2,0), (1,1), (0,2), (2,2), (1,3)] : List (Nat × Nat)) →
      p ^ a * q ^ b ∉ dStarList p q := by
    intro a b hnot hmem
    simp only [dStarList, List.mem_cons, List.not_mem_nil, or_false] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or] at hnot
    rcases hmem with h | h | h | h | h | h
    · exact hne_exp a b 0 0 (by omega) (by simpa using h)
    · exact hne_exp a b 2 0 (by omega) (by simpa using h)
    · exact hne_exp a b 1 1 (by omega) (by simpa using h)
    · exact hne_exp a b 0 2 (by omega) (by simpa using h)
    · exact hne_exp a b 2 2 (by omega) (by simpa using h)
    · exact hne_exp a b 1 3 (by omega) (by simpa using h)
  have hnm01 : q ∉ dStarList p q := by simpa using hnm 0 1 (by decide)
  have hnm03 : q ^ 3 ∉ dStarList p q := by simpa using hnm 0 3 (by decide)
  have hnm10 : p ∉ dStarList p q := by simpa using hnm 1 0 (by decide)
  have hnm12 : p * q ^ 2 ∉ dStarList p q := by simpa using hnm 1 2 (by decide)
  have hnm21 : p ^ 2 * q ∉ dStarList p q := by simpa using hnm 2 1 (by decide)
  simp [indOf, indStar, hm00, hm20, hm11, hm02, hm22, hm13, hnm01, hnm03, hnm10, hnm12, hnm21]

theorem indOf_eq_indStar_iff {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q)
    {D : List Nat} (hD : IsProperDivisorSet (p ^ 2 * q ^ 3) D) :
    indOf p q D = indStar ↔ SameSet D (dStarList p q) := by
  constructor
  · intro heq d
    have h00 : 1 ∈ D := by
      have := congrArg Ind11.x00 heq; simpa [indOf, indStar] using this
    have h01 : q ∉ D := by
      have := congrArg Ind11.x01 heq; simpa [indOf, indStar] using this
    have h02 : q ^ 2 ∈ D := by
      have := congrArg Ind11.x02 heq; simpa [indOf, indStar] using this
    have h03 : q ^ 3 ∉ D := by
      have := congrArg Ind11.x03 heq; simpa [indOf, indStar] using this
    have h10 : p ∉ D := by
      have := congrArg Ind11.x10 heq; simpa [indOf, indStar] using this
    have h11 : p * q ∈ D := by
      have := congrArg Ind11.x11 heq; simpa [indOf, indStar] using this
    have h12 : p * q ^ 2 ∉ D := by
      have := congrArg Ind11.x12 heq; simpa [indOf, indStar] using this
    have h13 : p * q ^ 3 ∈ D := by
      have := congrArg Ind11.x13 heq; simpa [indOf, indStar] using this
    have h20 : p ^ 2 ∈ D := by
      have := congrArg Ind11.x20 heq; simpa [indOf, indStar] using this
    have h21 : p ^ 2 * q ∉ D := by
      have := congrArg Ind11.x21 heq; simpa [indOf, indStar] using this
    have h22 : p ^ 2 * q ^ 2 ∈ D := by
      have := congrArg Ind11.x22 heq; simpa [indOf, indStar] using this
    constructor
    · intro hd
      have ⟨hdvd, hlt⟩ := hD.2 d hd
      rcases (dvd_p2q3_iff hp hq hne).mp hdvd with ⟨c, f, hc, hf, rfl⟩
      match c, f with
      | 0, 0 => simp [dStarList]
      | 0, 1 => simp at hd; exact absurd hd h01
      | 0, 2 => simp [dStarList]
      | 0, 3 => simp at hd; exact absurd hd h03
      | 1, 0 => simp at hd; exact absurd hd h10
      | 1, 1 => simp [dStarList]
      | 1, 2 => simp at hd; exact absurd hd h12
      | 1, 3 => simp [dStarList]
      | 2, 0 => simp [dStarList]
      | 2, 1 => simp at hd; exact absurd hd h21
      | 2, 2 => simp [dStarList]
      | 2, 3 => omega
    · intro hd
      simp only [dStarList, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h00
      · exact h20
      · exact h11
      · exact h02
      · exact h22
      · exact h13
  · intro hsame
    have hcongr : indOf p q D = indOf p q (dStarList p q) := by
      unfold indOf
      have hdec : ∀ x, decide (x ∈ D) = decide (x ∈ dStarList p q) := by
        intro x
        by_cases h : x ∈ dStarList p q
        · simp [h, (hsame x).mpr h]
        · simp [h, mt (hsame x).mp h]
      simp [hdec]
    rw [hcongr, indOf_dStarList hp hq hne]

/-! ## Section 6: Exact Proofs of Roldán's Theorem 1.1 & Theorem 1.2 -/

def alphaStar (p : Int) (a : Nat) : Int :=
  match a with
  | 0 => -2
  | 1 => 2 * (p - 1)
  | 2 => -(p * p - 2 * p + 2)
  | _ => 0

def sPoly (q : Int) (b : Nat) : Int :=
  match b with
  | 0 => 1
  | 1 => 1 - q
  | 2 => 1 - q + q * q
  | _ => 0

/-- Roldán's Theorem 1.1 (Kronecker factorisation): exact closed-form eigenvalues at D*. -/
theorem theorem_1_1_kronecker {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q)
    (a b : Nat) (ha : a ≤ 2) (hb : b ≤ 3) :
    let pi : Int := (p : Int)
    let qi : Int := (q : Int)
    eigenvalue (p ^ 2 * q ^ 3) (dStarList p q) (p ^ a * q ^ b) =
      if b ≤ 2 then alphaStar pi a * sPoly qi b
      else if a = 0 then qi ^ 3 - 2 * qi ^ 2 + 2 * qi - 2
      else if a = 1 then (pi - 1) * (2 - 2 * qi + 2 * qi ^ 2 - qi ^ 3)
      else (pi ^ 2 - 2 * pi + 2) * (qi - 1) * (qi ^ 2 + 1) + (pi - 1) * qi ^ 3 := by
  have hgcd : Nat.gcd (p ^ a * q ^ b) (p ^ 2 * q ^ 3) = p ^ a * q ^ b :=
    Nat.gcd_eq_left (Nat.mul_dvd_mul (Nat.pow_dvd_pow p ha) (Nat.pow_dvd_pow q hb))
  rw [eigenvalue_eq_lamAB hp hq hne ha hb hgcd (dStarList_isProper hp hq hne),
      indOf_dStarList hp hq hne]
  match a, b with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 2 | 2, 3 =>
    simp only [lamAB, Ind11.get, indStar, aFactor, bFactor, alphaStar, sPoly,
      Int.pow_succ, Int.pow_zero]
    grind

/-! ## Section 7: Shifted-Monomial Matrix Decomposition & Proof of Conjecture 1.3 -/

/-- Constant 3×3 coefficient matrices α^(i) of M_p(x + 2) = α^(0) + x α^(1) + x^2 α^(2). -/
def aCoeff (i a c : Nat) : Int :=
  match i, a, c with
  | 0, 0, 1 => -2 | 0, 0, 2 => 2
  | 0, 1, 0 => -2 | 0, 1, 1 => 1 | 0, 1, 2 => 1
  | 0, 2, 0 => 2  | 0, 2, 1 => 1 | 0, 2, 2 => 1
  | 1, 0, 1 => -3 | 1, 0, 2 => 3
  | 1, 1, 0 => -3 | 1, 1, 1 => 2 | 1, 1, 2 => 1
  | 1, 2, 0 => 3  | 1, 2, 1 => 1
  | 2, 0, 1 => -1 | 2, 0, 2 => 1
  | 2, 1, 0 => -1 | 2, 1, 1 => 1
  | 2, 2, 0 => 1
  | _, _, _ => 0

/-- Constant 4×4 coefficient matrices β^(j) of M_q(y + 3) = β^(0) + y β^(1) + y^2 β^(2) + y^3 β^(3). -/
def bCoeff (j b f : Nat) : Int :=
  match j, b, f with
  | 0, 0, 2 => -18 | 0, 0, 3 => 18
  | 0, 1, 1 => -18 | 0, 1, 2 => 12 | 0, 1, 3 => 6
  | 0, 2, 0 => -18 | 0, 2, 1 => 12 | 0, 2, 2 => 4 | 0, 2, 3 => 2
  | 0, 3, 0 => 18  | 0, 3, 1 => 6  | 0, 3, 2 => 2 | 0, 3, 3 => 1
  | 1, 0, 2 => -21 | 1, 0, 3 => 21
  | 1, 1, 1 => -21 | 1, 1, 2 => 16 | 1, 1, 3 => 5
  | 1, 2, 0 => -21 | 1, 2, 1 => 16 | 1, 2, 2 => 4 | 1, 2, 3 => 1
  | 1, 3, 0 => 21  | 1, 3, 1 => 5  | 1, 3, 2 => 1
  | 2, 0, 2 => -8  | 2, 0, 3 => 8
  | 2, 1, 1 => -8  | 2, 1, 2 => 7  | 2, 1, 3 => 1
  | 2, 2, 0 => -8  | 2, 2, 1 => 7  | 2, 2, 2 => 1
  | 2, 3, 0 => 8   | 2, 3, 1 => 1
  | 3, 0, 2 => -1  | 3, 0, 3 => 1
  | 3, 1, 1 => -1  | 3, 1, 2 => 1
  | 3, 2, 0 => -1  | 3, 2, 1 => 1
  | 3, 3, 0 => 1
  | _, _, _ => 0

theorem mpMat_decomp (x : Int) (a c : Nat) (ha : a ≤ 2) (hc : c ≤ 2) :
    mpMat (x + 2) a c = aCoeff 0 a c + x * aCoeff 1 a c + x * x * aCoeff 2 a c := by
  match a, c with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp only [mpMat, phiP, aFactor, aCoeff]
    grind

theorem mqMat_decomp (y : Int) (b f : Nat) (hb : b ≤ 3) (hf : f ≤ 3) :
    mqMat (y + 3) b f =
      bCoeff 0 b f + y * bCoeff 1 b f + y * y * bCoeff 2 b f + y * y * y * bCoeff 3 b f := by
  match b, f with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp only [mqMat, phiQ, bFactor, bCoeff]
    grind

/-- Entry (a, b) of the constant coefficient matrix α^(i) X (β^(j))^T. -/
def coeffEntry (i j : Nat) (X : Ind11) (a b : Nat) : Int :=
  let r (c : Nat) : Int :=
    X.get c 0 * bCoeff j b 0 + X.get c 1 * bCoeff j b 1 +
    X.get c 2 * bCoeff j b 2 + X.get c 3 * bCoeff j b 3
  aCoeff i a 0 * r 0 + aCoeff i a 1 * r 1 + aCoeff i a 2 * r 2

/-- Entrywise ℓ1-norm ||α^(i) X (β^(j))^T||_1. -/
def normIJ (i j : Nat) (X : Ind11) : Nat :=
  let row (a : Nat) : Nat :=
    (coeffEntry i j X a 0).natAbs + (coeffEntry i j X a 1).natAbs +
    (coeffEntry i j X a 2).natAbs + (coeffEntry i j X a 3).natAbs
  row 0 + row 1 + row 2

/-- Polynomial expansion of weightedEntry (x + 2) (y + 3) X a b in x^i y^j. -/
theorem weightedEntry_decomp (x y : Nat) (X : Ind11) (a b : Nat) (ha : a ≤ 2) (hb : b ≤ 3) :
    let xi : Int := (x : Int)
    let yi : Int := (y : Int)
    weightedEntry (xi + 2) (yi + 3) X a b =
      (coeffEntry 0 0 X a b + yi * coeffEntry 0 1 X a b +
       yi * yi * coeffEntry 0 2 X a b + yi * yi * yi * coeffEntry 0 3 X a b) +
      xi * (coeffEntry 1 0 X a b + yi * coeffEntry 1 1 X a b +
            yi * yi * coeffEntry 1 2 X a b + yi * yi * yi * coeffEntry 1 3 X a b) +
      xi * xi * (coeffEntry 2 0 X a b + yi * coeffEntry 2 1 X a b +
                 yi * yi * coeffEntry 2 2 X a b + yi * yi * yi * coeffEntry 2 3 X a b) := by
  intro xi yi
  unfold weightedEntry coeffEntry
  rw [mpMat_decomp xi a 0 ha (by omega), mpMat_decomp xi a 1 ha (by omega), mpMat_decomp xi a 2 ha (by omega)]
  rw [mqMat_decomp yi b 0 hb (by omega), mqMat_decomp yi b 1 hb (by omega),
      mqMat_decomp yi b 2 hb (by omega), mqMat_decomp yi b 3 hb (by omega)]
  grind

/-- The polynomial majorant U(X; x, y) = ∑_{i=0}^2 ∑_{j=0}^3 x^i y^j ||α^(i) X (β^(j))^T||_1. -/
def majorant (x y : Nat) (X : Ind11) : Nat :=
  (normIJ 0 0 X + y * normIJ 0 1 X + y * y * normIJ 0 2 X + y * y * y * normIJ 0 3 X) +
  x * (normIJ 1 0 X + y * normIJ 1 1 X + y * y * normIJ 1 2 X + y * y * y * normIJ 1 3 X) +
  x * x * (normIJ 2 0 X + y * normIJ 2 1 X + y * y * normIJ 2 2 X + y * y * y * normIJ 2 3 X)

-- Triangle inequality on 4-term and 3-term sums
private theorem natAbs_sum4_le (c0 c1 c2 c3 : Int) (y : Nat) :
    (c0 + (y : Int) * c1 + (y : Int) * (y : Int) * c2 + (y : Int) * (y : Int) * (y : Int) * c3).natAbs ≤
    c0.natAbs + y * c1.natAbs + y * y * c2.natAbs + y * y * y * c3.natAbs := by
  have h1 := Int.natAbs_add_le
    (c0 + (y : Int) * c1 + (y : Int) * (y : Int) * c2)
    ((y : Int) * (y : Int) * (y : Int) * c3)
  have h2 := Int.natAbs_add_le
    (c0 + (y : Int) * c1)
    ((y : Int) * (y : Int) * c2)
  have h3 := Int.natAbs_add_le c0 ((y : Int) * c1)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1 h2 h3
  omega

private theorem natAbs_entry_le (x y : Nat) (X : Ind11) (a b : Nat) (ha : a ≤ 2) (hb : b ≤ 3) :
    (weightedEntry ((x : Int) + 2) ((y : Int) + 3) X a b).natAbs ≤
      ((coeffEntry 0 0 X a b).natAbs + y * (coeffEntry 0 1 X a b).natAbs +
       y * y * (coeffEntry 0 2 X a b).natAbs + y * y * y * (coeffEntry 0 3 X a b).natAbs) +
      x * ((coeffEntry 1 0 X a b).natAbs + y * (coeffEntry 1 1 X a b).natAbs +
           y * y * (coeffEntry 1 2 X a b).natAbs + y * y * y * (coeffEntry 1 3 X a b).natAbs) +
      x * x * ((coeffEntry 2 0 X a b).natAbs + y * (coeffEntry 2 1 X a b).natAbs +
               y * y * (coeffEntry 2 2 X a b).natAbs + y * y * y * (coeffEntry 2 3 X a b).natAbs) := by
  rw [weightedEntry_decomp x y X a b ha hb]
  let S0 := coeffEntry 0 0 X a b + (y : Int) * coeffEntry 0 1 X a b +
            (y : Int) * (y : Int) * coeffEntry 0 2 X a b + (y : Int) * (y : Int) * (y : Int) * coeffEntry 0 3 X a b
  let S1 := coeffEntry 1 0 X a b + (y : Int) * coeffEntry 1 1 X a b +
            (y : Int) * (y : Int) * coeffEntry 1 2 X a b + (y : Int) * (y : Int) * (y : Int) * coeffEntry 1 3 X a b
  let S2 := coeffEntry 2 0 X a b + (y : Int) * coeffEntry 2 1 X a b +
            (y : Int) * (y : Int) * coeffEntry 2 2 X a b + (y : Int) * (y : Int) * (y : Int) * coeffEntry 2 3 X a b
  have htop1 := Int.natAbs_add_le (S0 + (x : Int) * S1) ((x : Int) * (x : Int) * S2)
  have htop2 := Int.natAbs_add_le S0 ((x : Int) * S1)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at htop1 htop2
  have hb0 := natAbs_sum4_le (coeffEntry 0 0 X a b) (coeffEntry 0 1 X a b) (coeffEntry 0 2 X a b) (coeffEntry 0 3 X a b) y
  have hb1 := natAbs_sum4_le (coeffEntry 1 0 X a b) (coeffEntry 1 1 X a b) (coeffEntry 1 2 X a b) (coeffEntry 1 3 X a b) y
  have hb2 := natAbs_sum4_le (coeffEntry 2 0 X a b) (coeffEntry 2 1 X a b) (coeffEntry 2 2 X a b) (coeffEntry 2 3 X a b) y
  have hm1 : x * S1.natAbs ≤ x * _ := Nat.mul_le_mul_left x hb1
  have hm2 : x * x * S2.natAbs ≤ x * x * _ := Nat.mul_le_mul_left (x * x) hb2
  exact Nat.le_trans htop1 (Nat.le_trans (Nat.add_le_add_right htop2 _) (Nat.add_le_add (Nat.add_le_add hb0 hm1) hm2))

/-- Pillar A (Triangle Inequality Majorant): E(p^2 q^3, X) ≤ U(X; p-2, q-3) for all p ≥ 2, q ≥ 3. -/
theorem matrixEnergy_le_majorant (x y : Nat) (X : Ind11) :
    matrixEnergy ((x : Int) + 2) ((y : Int) + 3) X ≤ majorant x y X := by
  have e00 := natAbs_entry_le x y X 0 0 (by omega) (by omega)
  have e01 := natAbs_entry_le x y X 0 1 (by omega) (by omega)
  have e02 := natAbs_entry_le x y X 0 2 (by omega) (by omega)
  have e03 := natAbs_entry_le x y X 0 3 (by omega) (by omega)
  have e10 := natAbs_entry_le x y X 1 0 (by omega) (by omega)
  have e11 := natAbs_entry_le x y X 1 1 (by omega) (by omega)
  have e12 := natAbs_entry_le x y X 1 2 (by omega) (by omega)
  have e13 := natAbs_entry_le x y X 1 3 (by omega) (by omega)
  have e20 := natAbs_entry_le x y X 2 0 (by omega) (by omega)
  have e21 := natAbs_entry_le x y X 2 1 (by omega) (by omega)
  have e22 := natAbs_entry_le x y X 2 2 (by omega) (by omega)
  have e23 := natAbs_entry_le x y X 2 3 (by omega) (by omega)
  unfold matrixEnergy majorant normIJ
  dsimp only
  simp only [Nat.mul_add]
  grind

-- Helper: when all terms have the same sign s ∈ {-1, +1}, natAbs of sum equals sum of natAbs!
private theorem natAbs_of_same_sign_pos {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v).natAbs = u.natAbs + v.natAbs := by omega

private theorem natAbs_of_same_sign_neg {u v : Int} (hu : u ≤ 0) (hv : v ≤ 0) :
    (u + v).natAbs = u.natAbs + v.natAbs := by omega

private def sigmaStar (a b : Nat) : Int :=
  if (a + b) % 2 = 0 then -1 else 1

private theorem star_sign_aligned :
    ∀ a : Fin 3, ∀ b : Fin 4, ∀ i : Fin 3, ∀ j : Fin 4,
      0 ≤ sigmaStar a.1 b.1 * coeffEntry i.1 j.1 indStar a.1 b.1 := by
  decide

private theorem natAbs_entry_star_eq (x y : Nat) (a b : Nat) (ha : a ≤ 2) (hb : b ≤ 3) :
    (weightedEntry ((x : Int) + 2) ((y : Int) + 3) indStar a b).natAbs =
      ((coeffEntry 0 0 indStar a b).natAbs + y * (coeffEntry 0 1 indStar a b).natAbs +
       y * y * (coeffEntry 0 2 indStar a b).natAbs + y * y * y * (coeffEntry 0 3 indStar a b).natAbs) +
      x * ((coeffEntry 1 0 indStar a b).natAbs + y * (coeffEntry 1 1 indStar a b).natAbs +
           y * y * (coeffEntry 1 2 indStar a b).natAbs + y * y * y * (coeffEntry 1 3 indStar a b).natAbs) +
      x * x * ((coeffEntry 2 0 indStar a b).natAbs + y * (coeffEntry 2 1 indStar a b).natAbs +
               y * y * (coeffEntry 2 2 indStar a b).natAbs + y * y * y * (coeffEntry 2 3 indStar a b).natAbs) := by
  rw [weightedEntry_decomp x y indStar a b ha hb]
  have halign : ∀ i j, i ≤ 2 → j ≤ 3 → 0 ≤ sigmaStar a b * coeffEntry i j indStar a b := by
    intro i j hi hj
    exact star_sign_aligned ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨i, by omega⟩ ⟨j, by omega⟩
  have hxi : (0 : Int) ≤ (x : Int) := Int.natCast_nonneg x
  have hyi : (0 : Int) ≤ (y : Int) := Int.natCast_nonneg y
  have hy2 : (0 : Int) ≤ (y : Int) * (y : Int) := Int.mul_nonneg hyi hyi
  have hy3 : (0 : Int) ≤ (y : Int) * (y : Int) * (y : Int) := Int.mul_nonneg hy2 hyi
  have hx2 : (0 : Int) ≤ (x : Int) * (x : Int) := Int.mul_nonneg hxi hxi
  -- Either sigmaStar a b = 1 (all 12 terms ≥ 0) or sigmaStar a b = -1 (all 12 terms ≤ 0)
  by_cases hpar : (a + b) % 2 = 0
  · -- All coeffEntry i j indStar a b ≤ 0
    have hle : ∀ i j, i ≤ 2 → j ≤ 3 → coeffEntry i j indStar a b ≤ 0 := by
      intro i j hi hj
      have h := halign i j hi hj
      simp [sigmaStar, hpar] at h
      omega
    have hneg_sum : ∀ i, i ≤ 2 →
        coeffEntry i 0 indStar a b + (y : Int) * coeffEntry i 1 indStar a b +
        (y : Int) * (y : Int) * coeffEntry i 2 indStar a b +
        (y : Int) * (y : Int) * (y : Int) * coeffEntry i 3 indStar a b ≤ 0 ∧
        (coeffEntry i 0 indStar a b + (y : Int) * coeffEntry i 1 indStar a b +
         (y : Int) * (y : Int) * coeffEntry i 2 indStar a b +
         (y : Int) * (y : Int) * (y : Int) * coeffEntry i 3 indStar a b).natAbs =
        (coeffEntry i 0 indStar a b).natAbs + y * (coeffEntry i 1 indStar a b).natAbs +
        y * y * (coeffEntry i 2 indStar a b).natAbs + y * y * y * (coeffEntry i 3 indStar a b).natAbs := by
      intro i hi
      have t0 := hle i 0 hi (by omega)
      have t1 : (y : Int) * coeffEntry i 1 indStar a b ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos hyi (hle i 1 hi (by omega))
      have t2 : (y : Int) * (y : Int) * coeffEntry i 2 indStar a b ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos hy2 (hle i 2 hi (by omega))
      have t3 : (y : Int) * (y : Int) * (y : Int) * coeffEntry i 3 indStar a b ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos hy3 (hle i 3 hi (by omega))
      refine ⟨by omega, ?_⟩
      rw [natAbs_of_same_sign_neg (by omega) t3, natAbs_of_same_sign_neg (by omega) t2,
          natAbs_of_same_sign_neg t0 t1]
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
    have ⟨s0_le, s0_eq⟩ := hneg_sum 0 (by omega)
    have ⟨s1_le, s1_eq⟩ := hneg_sum 1 (by omega)
    have ⟨s2_le, s2_eq⟩ := hneg_sum 2 (by omega)
    have m1 : (x : Int) * _ ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hxi s1_le
    have m2 : (x : Int) * (x : Int) * _ ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hx2 s2_le
    rw [natAbs_of_same_sign_neg (by omega) m2, natAbs_of_same_sign_neg s0_le m1]
    simp only [Int.natAbs_mul, Int.natAbs_natCast, s0_eq, s1_eq, s2_eq]
  · -- All coeffEntry i j indStar a b ≥ 0
    have hge : ∀ i j, i ≤ 2 → j ≤ 3 → 0 ≤ coeffEntry i j indStar a b := by
      intro i j hi hj
      have h := halign i j hi hj
      simp [sigmaStar, hpar] at h
      omega
    have hpos_sum : ∀ i, i ≤ 2 →
        0 ≤ coeffEntry i 0 indStar a b + (y : Int) * coeffEntry i 1 indStar a b +
            (y : Int) * (y : Int) * coeffEntry i 2 indStar a b +
            (y : Int) * (y : Int) * (y : Int) * coeffEntry i 3 indStar a b ∧
        (coeffEntry i 0 indStar a b + (y : Int) * coeffEntry i 1 indStar a b +
         (y : Int) * (y : Int) * coeffEntry i 2 indStar a b +
         (y : Int) * (y : Int) * (y : Int) * coeffEntry i 3 indStar a b).natAbs =
        (coeffEntry i 0 indStar a b).natAbs + y * (coeffEntry i 1 indStar a b).natAbs +
        y * y * (coeffEntry i 2 indStar a b).natAbs + y * y * y * (coeffEntry i 3 indStar a b).natAbs := by
      intro i hi
      have t0 := hge i 0 hi (by omega)
      have t1 : 0 ≤ (y : Int) * coeffEntry i 1 indStar a b :=
        Int.mul_nonneg hyi (hge i 1 hi (by omega))
      have t2 : 0 ≤ (y : Int) * (y : Int) * coeffEntry i 2 indStar a b :=
        Int.mul_nonneg hy2 (hge i 2 hi (by omega))
      have t3 : 0 ≤ (y : Int) * (y : Int) * (y : Int) * coeffEntry i 3 indStar a b :=
        Int.mul_nonneg hy3 (hge i 3 hi (by omega))
      refine ⟨by omega, ?_⟩
      rw [natAbs_of_same_sign_pos (by omega) t3, natAbs_of_same_sign_pos (by omega) t2,
          natAbs_of_same_sign_pos t0 t1]
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
    have ⟨s0_ge, s0_eq⟩ := hpos_sum 0 (by omega)
    have ⟨s1_ge, s1_eq⟩ := hpos_sum 1 (by omega)
    have ⟨s2_ge, s2_eq⟩ := hpos_sum 2 (by omega)
    have m1 : 0 ≤ (x : Int) * _ := Int.mul_nonneg hxi s1_ge
    have m2 : 0 ≤ (x : Int) * (x : Int) * _ := Int.mul_nonneg hx2 s2_ge
    rw [natAbs_of_same_sign_pos (by omega) m2, natAbs_of_same_sign_pos s0_ge m1]
    simp only [Int.natAbs_mul, Int.natAbs_natCast, s0_eq, s1_eq, s2_eq]

/-- Pillar B (Exact Equality at D*): E(p^2 q^3, D*) = U(D*; p-2, q-3) for all p ≥ 2, q ≥ 3. -/
theorem matrixEnergy_star_eq_majorant (x y : Nat) :
    matrixEnergy ((x : Int) + 2) ((y : Int) + 3) indStar = majorant x y indStar := by
  have e00 := natAbs_entry_star_eq x y 0 0 (by omega) (by omega)
  have e01 := natAbs_entry_star_eq x y 0 1 (by omega) (by omega)
  have e02 := natAbs_entry_star_eq x y 0 2 (by omega) (by omega)
  have e03 := natAbs_entry_star_eq x y 0 3 (by omega) (by omega)
  have e10 := natAbs_entry_star_eq x y 1 0 (by omega) (by omega)
  have e11 := natAbs_entry_star_eq x y 1 1 (by omega) (by omega)
  have e12 := natAbs_entry_star_eq x y 1 2 (by omega) (by omega)
  have e13 := natAbs_entry_star_eq x y 1 3 (by omega) (by omega)
  have e20 := natAbs_entry_star_eq x y 2 0 (by omega) (by omega)
  have e21 := natAbs_entry_star_eq x y 2 1 (by omega) (by omega)
  have e22 := natAbs_entry_star_eq x y 2 2 (by omega) (by omega)
  have e23 := natAbs_entry_star_eq x y 2 3 (by omega) (by omega)
  unfold matrixEnergy majorant normIJ
  dsimp only
  rw [e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23]
  simp only [Nat.mul_add]
  grind

/-- Roldán's Theorem 1.2 (Closed-form energy polynomial): exact formula (7) for all distinct primes p ≥ 2, q ≥ 3. -/
theorem theorem_1_2_closed_form {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q)
    (hq3 : 3 ≤ q) :
    let pi : Int := (p : Int)
    let qi : Int := (q : Int)
    (icgEnergy (p ^ 2 * q ^ 3) (dStarList p q) : Int) =
      (5 * pi ^ 2 - 8 * pi + 4) * (qi - 1) * (3 * qi ^ 2 - 2 * qi + 1) +
      (pi - 1) * (2 * pi - 1) * (qi ^ 3 - 2 * qi ^ 2 + 2 * qi - 2) +
      (pi ^ 2 - 2 * pi + 2) * (qi - 1) * (qi ^ 2 + 1) +
      (pi - 1) * qi ^ 3 := by
  rw [icgEnergy_eq_matrixEnergy hp hq hne (dStarList_isProper hp hq hne), indOf_dStarList hp hq hne]
  have hx : (p : Int) = ((p - 2 : Nat) : Int) + 2 := by have := hp.1; omega
  have hy : (q : Int) = ((q - 3 : Nat) : Int) + 3 := by omega
  rw [hx, hy, matrixEnergy_star_eq_majorant (p - 2) (q - 3)]
  -- Evaluate the 12 constant normIJ values of indStar
  have n00 : normIJ 0 0 indStar = 458 := by decide
  have n01 : normIJ 0 1 indStar = 554 := by decide
  have n02 : normIJ 0 2 indStar = 222 := by decide
  have n03 : normIJ 0 3 indStar = 30  := by decide
  have n10 : normIJ 1 0 indStar = 660 := by decide
  have n11 : normIJ 1 1 indStar = 804 := by decide
  have n12 : normIJ 1 2 indStar = 324 := by decide
  have n13 : normIJ 1 3 indStar = 44  := by decide
  have n20 : normIJ 2 0 indStar = 266 := by decide
  have n21 : normIJ 2 1 indStar = 326 := by decide
  have n22 : normIJ 2 2 indStar = 132 := by decide
  have n23 : normIJ 2 3 indStar = 18  := by decide
  simp only [majorant, n00, n01, n02, n03, n10, n11, n12, n13, n20, n21, n22, n23,
    Int.natCast_add, Int.natCast_mul]
  -- Pure polynomial identity in x = p - 2, y = q - 3!
  have hpoly : ∀ x y : Int,
      let pi := x + 2
      let qi := y + 3
      (458 + y * 554 + y * y * 222 + y * y * y * 30) +
      x * (660 + y * 804 + y * y * 324 + y * y * y * 44) +
      x * x * (266 + y * 326 + y * y * 132 + y * y * y * 18) =
      (5 * pi ^ 2 - 8 * pi + 4) * (qi - 1) * (3 * qi ^ 2 - 2 * qi + 1) +
      (pi - 1) * (2 * pi - 1) * (qi ^ 3 - 2 * qi ^ 2 + 2 * qi - 2) +
      (pi ^ 2 - 2 * pi + 2) * (qi - 1) * (qi ^ 2 + 1) +
      (pi - 1) * qi ^ 3 := by
    intro x y
    dsimp only
    simp only [Int.pow_succ, Int.pow_zero]
    grind
  exact hpoly ((p - 2 : Nat) : Int) ((q - 3 : Nat) : Int)

-- Pillar C (Term-by-Term Strict Dominance over ALL 12 Coefficient Matrices, Pure Kernel `decide`!)

private def forallBool (f : Bool → Bool) : Bool := f false && f true

private theorem forallBool_spec {f : Bool → Bool} (h : forallBool f = true) :
    ∀ b : Bool, f b = true := by
  intro b
  unfold forallBool at h
  cases b
  · exact (Bool.and_eq_true _ _).mp h |>.1
  · exact (Bool.and_eq_true _ _).mp h |>.2

private def b2i (b : Bool) : Int := if b then 1 else 0

private def normDirect (i j : Nat)
    (x00 x01 x02 x03 x10 x11 x12 x13 x20 x21 x22 : Int) : Nat :=
  let r0 (b : Nat) : Int :=
    x00 * bCoeff j b 0 + x01 * bCoeff j b 1 + x02 * bCoeff j b 2 + x03 * bCoeff j b 3
  let r1 (b : Nat) : Int :=
    x10 * bCoeff j b 0 + x11 * bCoeff j b 1 + x12 * bCoeff j b 2 + x13 * bCoeff j b 3
  let r2 (b : Nat) : Int :=
    x20 * bCoeff j b 0 + x21 * bCoeff j b 1 + x22 * bCoeff j b 2
  let ent (a b : Nat) : Int :=
    aCoeff i a 0 * r0 b + aCoeff i a 1 * r1 b + aCoeff i a 2 * r2 b
  let row (a : Nat) : Nat :=
    (ent a 0).natAbs + (ent a 1).natAbs + (ent a 2).natAbs + (ent a 3).natAbs
  row 0 + row 1 + row 2

private theorem normDirect_eq_normIJ (i j : Nat)
    (x00 x01 x02 x03 x10 x11 x12 x13 x20 x21 x22 : Bool) :
    normDirect i j (b2i x00) (b2i x01) (b2i x02) (b2i x03)
                   (b2i x10) (b2i x11) (b2i x12) (b2i x13)
                   (b2i x20) (b2i x21) (b2i x22) =
    normIJ i j ⟨x00, x01, x02, x03, x10, x11, x12, x13, x20, x21, x22⟩ := by
  simp [normDirect, normIJ, coeffEntry, Ind11.get, b2i]

private def isDStarBool (x00 x01 x02 x03 x10 x11 x12 x13 x20 x21 x22 : Bool) : Bool :=
  x00 && !x01 && x02 && !x03 && !x10 && x11 && !x12 && x13 && x20 && !x21 && x22

private theorem eq_indStar_of_isDStarBool
    {x00 x01 x02 x03 x10 x11 x12 x13 x20 x21 x22 : Bool}
    (h : isDStarBool x00 x01 x02 x03 x10 x11 x12 x13 x20 x21 x22 = true) :
    (⟨x00, x01, x02, x03, x10, x11, x12, x13, x20, x21, x22⟩ : Ind11) = indStar := by
  cases x00 <;> cases x01 <;> cases x02 <;> cases x03 <;>
  cases x10 <;> cases x11 <;> cases x12 <;> cases x13 <;>
  cases x20 <;> cases x21 <;> cases x22 <;> first | rfl | exact absurd h (by decide)

private def checkNormIJ (i j : Nat) : Bool :=
  let s := normDirect i j 1 0 1 0 0 1 0 1 1 0 1
  forallBool fun x00 =>
  forallBool fun x01 =>
  forallBool fun x02 =>
  forallBool fun x03 =>
  forallBool fun x10 =>
  forallBool fun x11 =>
  forallBool fun x12 =>
  forallBool fun x13 =>
  forallBool fun x20 =>
  forallBool fun x21 =>
  forallBool fun x22 =>
    isDStarBool x00 x01 x02 x03 x10 x11 x12 x13 x20 x21 x22 ||
    decide (normDirect i j (b2i x00) (b2i x01) (b2i x02) (b2i x03)
                           (b2i x10) (b2i x11) (b2i x12) (b2i x13)
                           (b2i x20) (b2i x21) (b2i x22) < s)

private theorem checkNorm_00 : checkNormIJ 0 0 = true := by decide
private theorem checkNorm_01 : checkNormIJ 0 1 = true := by decide
private theorem checkNorm_02 : checkNormIJ 0 2 = true := by decide
private theorem checkNorm_03 : checkNormIJ 0 3 = true := by decide
private theorem checkNorm_10 : checkNormIJ 1 0 = true := by decide
private theorem checkNorm_11 : checkNormIJ 1 1 = true := by decide
private theorem checkNorm_12 : checkNormIJ 1 2 = true := by decide
private theorem checkNorm_13 : checkNormIJ 1 3 = true := by decide
private theorem checkNorm_20 : checkNormIJ 2 0 = true := by decide
private theorem checkNorm_21 : checkNormIJ 2 1 = true := by decide
private theorem checkNorm_22 : checkNormIJ 2 2 = true := by decide
private theorem checkNorm_23 : checkNormIJ 2 3 = true := by decide

private theorem normIJ_lt_star_of_check {i j : Nat} (hc : checkNormIJ i j = true)
    {X : Ind11} (hne : X ≠ indStar) : normIJ i j X < normIJ i j indStar := by
  rcases X with ⟨x00, x01, x02, x03, x10, x11, x12, x13, x20, x21, x22⟩
  unfold checkNormIJ at hc
  dsimp only at hc
  have h := forallBool_spec hc x00
  have h := forallBool_spec h x01
  have h := forallBool_spec h x02
  have h := forallBool_spec h x03
  have h := forallBool_spec h x10
  have h := forallBool_spec h x11
  have h := forallBool_spec h x12
  have h := forallBool_spec h x13
  have h := forallBool_spec h x20
  have h := forallBool_spec h x21
  have h := forallBool_spec h x22
  rcases (Bool.or_eq_true _ _).mp h with heq | hlt
  · exact absurd (eq_indStar_of_isDStarBool heq) hne
  · have hlt' := of_decide_eq_true hlt
    rw [normDirect_eq_normIJ] at hlt'
    have hstar : normDirect i j 1 0 1 0 0 1 0 1 1 0 1 = normIJ i j indStar :=
      normDirect_eq_normIJ i j true false true false false true false true true false true
    rw [hstar] at hlt'
    exact hlt'

theorem matrixEnergy_strict_max (x y : Nat) {X : Ind11} (hne : X ≠ indStar) :
    matrixEnergy ((x : Int) + 2) ((y : Int) + 3) X <
    matrixEnergy ((x : Int) + 2) ((y : Int) + 3) indStar := by
  have hle := matrixEnergy_le_majorant x y X
  rw [matrixEnergy_star_eq_majorant x y]
  have h00 := normIJ_lt_star_of_check checkNorm_00 hne
  have h01 := normIJ_lt_star_of_check checkNorm_01 hne
  have h02 := normIJ_lt_star_of_check checkNorm_02 hne
  have h03 := normIJ_lt_star_of_check checkNorm_03 hne
  have h10 := normIJ_lt_star_of_check checkNorm_10 hne
  have h11 := normIJ_lt_star_of_check checkNorm_11 hne
  have h12 := normIJ_lt_star_of_check checkNorm_12 hne
  have h13 := normIJ_lt_star_of_check checkNorm_13 hne
  have h20 := normIJ_lt_star_of_check checkNorm_20 hne
  have h21 := normIJ_lt_star_of_check checkNorm_21 hne
  have h22 := normIJ_lt_star_of_check checkNorm_22 hne
  have h23 := normIJ_lt_star_of_check checkNorm_23 hne
  have m01 := Nat.mul_le_mul_left y (Nat.le_of_lt h01)
  have m02 := Nat.mul_le_mul_left (y * y) (Nat.le_of_lt h02)
  have m03 := Nat.mul_le_mul_left (y * y * y) (Nat.le_of_lt h03)
  have m11 := Nat.mul_le_mul_left y (Nat.le_of_lt h11)
  have m12 := Nat.mul_le_mul_left (y * y) (Nat.le_of_lt h12)
  have m13 := Nat.mul_le_mul_left (y * y * y) (Nat.le_of_lt h13)
  have m21 := Nat.mul_le_mul_left y (Nat.le_of_lt h21)
  have m22 := Nat.mul_le_mul_left (y * y) (Nat.le_of_lt h22)
  have m23 := Nat.mul_le_mul_left (y * y * y) (Nat.le_of_lt h23)
  have r1 : normIJ 1 0 X + y * normIJ 1 1 X + y * y * normIJ 1 2 X + y * y * y * normIJ 1 3 X ≤
            normIJ 1 0 indStar + y * normIJ 1 1 indStar + y * y * normIJ 1 2 indStar + y * y * y * normIJ 1 3 indStar := by
    omega
  have r2 : normIJ 2 0 X + y * normIJ 2 1 X + y * y * normIJ 2 2 X + y * y * y * normIJ 2 3 X ≤
            normIJ 2 0 indStar + y * normIJ 2 1 indStar + y * y * normIJ 2 2 indStar + y * y * y * normIJ 2 3 indStar := by
    omega
  have mr1 := Nat.mul_le_mul_left x r1
  have mr2 := Nat.mul_le_mul_left (x * x) r2
  unfold majorant at hle ⊢
  omega

/--
  GENERALIZED CONJECTURE 1.3 (STRENGTHENED TO p ≥ 2, q ≥ 3):
  For every pair of distinct primes (p, q) with q ≥ 3 (including p = 2!),
  D* = {1, p^2, pq, q^2, p^2 q^2, p q^3} is the UNIQUE maximiser of E(p^2 q^3, D)
  over ALL proper divisor sets D ⊆ div(p^2 q^3) \ {p^2 q^3}.
-/
theorem conjecture_1_3_general {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q)
    (hq3 : 3 ≤ q) {D : List Nat} (hD : IsProperDivisorSet (p ^ 2 * q ^ 3) D)
    (hDne : ¬ SameSet D (dStarList p q)) :
    icgEnergy (p ^ 2 * q ^ 3) D < icgEnergy (p ^ 2 * q ^ 3) (dStarList p q) := by
  rw [icgEnergy_eq_matrixEnergy hp hq hne hD,
      icgEnergy_eq_matrixEnergy hp hq hne (dStarList_isProper hp hq hne),
      indOf_dStarList hp hq hne]
  have hXne : indOf p q D ≠ indStar := fun h => hDne ((indOf_eq_indStar_iff hp hq hne hD).mp h)
  have hx : (p : Int) = ((p - 2 : Nat) : Int) + 2 := by have := hp.1; omega
  have hy : (q : Int) = ((q - 3 : Nat) : Int) + 3 := by omega
  rw [hx, hy]
  exact matrixEnergy_strict_max (p - 2) (q - 3) hXne

/--
  ROLDÁN'S CONJECTURE 1.3 (arXiv:2604.09491, verbatim):
  For every pair of distinct odd primes (p, q), the set
  D* = {1, p^2, pq, q^2, p^2 q^2, p q^3}
  is the unique maximiser of E(p^2 q^3, D) over all nonempty proper divisor sets D of p^2 q^3.
-/
theorem roldan_conjecture_1_3 {p q : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (_hp_odd : p % 2 = 1) (hq_odd : q % 2 = 1) (hne : p ≠ q)
    {D : List Nat} (_hneD : D ≠ []) (hD : IsProperDivisorSet (p ^ 2 * q ^ 3) D)
    (hDne : ¬ SameSet D (dStarList p q)) :
    icgEnergy (p ^ 2 * q ^ 3) D < icgEnergy (p ^ 2 * q ^ 3) (dStarList p q) := by
  have hq3 : 3 ≤ q := by have := hq.1; omega
  exact conjecture_1_3_general hp hq hne hq3 hD hDne

/-! ## Section 8: Sharpness at q = 2 (Exact Non-Isomorphic Tie for Every Odd Prime p) -/

theorem two_isPrime : IsPrime 2 := by
  refine ⟨Nat.le_refl 2, ?_⟩
  intro d hd
  have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  omega

theorem dTieList_isProper {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1) :
    IsProperDivisorSet (p ^ 2 * 2 ^ 3) (dTieList p) := by
  have hne : p ≠ 2 := by omega
  have hq := two_isPrime
  have hlt_pow : ∀ a b, a ≤ 2 → b ≤ 3 → ¬ (a = 2 ∧ b = 3) → p ^ a * 2 ^ b < p ^ 2 * 2 ^ 3 := by
    intro a b ha hb hne23
    have hpa : p ^ a ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos ha
    have hqb : 2 ^ b ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hb
    by_cases ha2 : a < 2
    · have hlt1 : p ^ a < p ^ 2 := Nat.pow_lt_pow_right hp.1 ha2
      calc p ^ a * 2 ^ b ≤ p ^ a * 2 ^ 3 := Nat.mul_le_mul_left _ hqb
        _ < p ^ 2 * 2 ^ 3 := Nat.mul_lt_mul_of_pos_right hlt1 (by omega)
    · have hb3 : b < 3 := by omega
      have hlt2 : 2 ^ b < 2 ^ 3 := Nat.pow_lt_pow_right (by omega) hb3
      calc p ^ a * 2 ^ b ≤ p ^ 2 * 2 ^ b := Nat.mul_le_mul_right _ hpa
        _ < p ^ 2 * 2 ^ 3 := Nat.mul_lt_mul_of_pos_left hlt2 (Nat.pow_pos hp.pos)
  constructor
  · let expsTie : List (Nat × Nat) := [(0,0), (0,1), (0,2), (2,0), (2,1), (2,2), (1,3)]
    have heq : dTieList p = expsTie.map (fun cf => p ^ cf.1 * 2 ^ cf.2) := by
      simp [dTieList, expsTie, Nat.mul_comm]
    rw [heq]
    apply nodup_map_of_inj (by decide : expsTie.Nodup)
    intro x _ y _ h
    have ⟨h1, h2⟩ := p2q3_exp_unique hp hq hne h
    cases x; cases y; simp at h1 h2; subst h1; subst h2; rfl
  · intro d hd
    simp only [dTieList, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.one_dvd _, by simpa using hlt_pow 0 0 (by omega) (by omega) (by omega)⟩
    · exact ⟨Nat.dvd_trans (by decide : 2 ∣ 2 ^ 3) (Nat.dvd_mul_left _ _),
        by simpa using hlt_pow 0 1 (by omega) (by omega) (by omega)⟩
    · exact ⟨Nat.dvd_trans (by decide : 4 ∣ 2 ^ 3) (Nat.dvd_mul_left _ _),
        by simpa using hlt_pow 0 2 (by omega) (by omega) (by omega)⟩
    · exact ⟨Nat.dvd_mul_right _ _, by simpa using hlt_pow 2 0 (by omega) (by omega) (by omega)⟩
    · exact ⟨Nat.mul_comm (p ^ 2) 2 ▸ Nat.mul_dvd_mul (Nat.dvd_refl _) (by decide : 2 ∣ 2 ^ 3),
        by have := hlt_pow 2 1 (by omega) (by omega) (by omega); simp at this; omega⟩
    · exact ⟨Nat.mul_comm (p ^ 2) 4 ▸ Nat.mul_dvd_mul (Nat.dvd_refl _) (by decide : 4 ∣ 2 ^ 3),
        by have := hlt_pow 2 2 (by omega) (by omega) (by omega); simp at this; omega⟩
    · exact ⟨by
          have h1 : p * 2 ^ 3 ∣ p ^ 2 * 2 ^ 3 :=
            Nat.mul_dvd_mul (by simpa using Nat.pow_dvd_pow p (by omega : 1 ≤ 2)) (Nat.dvd_refl (2 ^ 3))
          rwa [Nat.mul_comm p (2 ^ 3)] at h1,
        by have := hlt_pow 1 3 (by omega) (by omega) (by omega); simp at this; omega⟩

theorem indOf_dTieList {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1) :
    indOf p 2 (dTieList p) = indTie := by
  have hne : p ≠ 2 := by omega
  have hq := two_isPrime
  have hne_exp : ∀ a1 b1 a2 b2, (a1 ≠ a2 ∨ b1 ≠ b2) → p ^ a1 * 2 ^ b1 ≠ p ^ a2 * 2 ^ b2 := by
    intro a1 b1 a2 b2 h hEq
    have ⟨h1, h2⟩ := p2q3_exp_unique hp hq hne hEq
    omega
  have hnm : ∀ a b, (a, b) ∉ ([(0,0), (0,1), (0,2), (2,0), (2,1), (2,2), (1,3)] : List (Nat × Nat)) →
      p ^ a * 2 ^ b ∉ dTieList p := by
    intro a b hnot hmem
    simp only [dTieList, List.mem_cons, List.not_mem_nil, or_false] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or] at hnot
    rcases hmem with h | h | h | h | h | h | h
    · exact hne_exp a b 0 0 (by omega) (by simpa using h)
    · exact hne_exp a b 0 1 (by omega) (by simpa using h)
    · exact hne_exp a b 0 2 (by omega) (by simpa using h)
    · exact hne_exp a b 2 0 (by omega) (by simpa using h)
    · exact hne_exp a b 2 1 (by omega) (by simpa [Nat.mul_comm] using h)
    · exact hne_exp a b 2 2 (by omega) (by simpa [Nat.mul_comm] using h)
    · exact hne_exp a b 1 3 (by omega) (by simpa [Nat.mul_comm] using h)
  have hm00 : 1 ∈ dTieList p := by simp [dTieList]
  have hm01 : 2 ∈ dTieList p := by simp [dTieList]
  have hm02 : 2 ^ 2 ∈ dTieList p := by simp [dTieList]
  have hm20 : p ^ 2 ∈ dTieList p := by simp [dTieList]
  have hm21 : p ^ 2 * 2 ∈ dTieList p := by simp [dTieList, Nat.mul_comm]
  have hm22 : p ^ 2 * 2 ^ 2 ∈ dTieList p := by simp [dTieList, Nat.mul_comm]
  have hm13 : p * 2 ^ 3 ∈ dTieList p := by simp [dTieList, Nat.mul_comm]
  have hnm03 : 2 ^ 3 ∉ dTieList p := by simpa using hnm 0 3 (by decide)
  have hnm10 : p ∉ dTieList p := by simpa using hnm 1 0 (by decide)
  have hnm11 : p * 2 ∉ dTieList p := by simpa using hnm 1 1 (by decide)
  have hnm12 : p * 2 ^ 2 ∉ dTieList p := by simpa using hnm 1 2 (by decide)
  simp [indOf, indTie, hm00, hm01, hm02, hm20, hm21, hm22, hm13, hnm03, hnm10, hnm11, hnm12]

/--
  SHARPNESS AT q = 2:
  For every odd prime p, D' = {1, 2, 4, p^2, 2p^2, 4p^2, 8p} ≠ D* has the EXACT SAME energy
  as D* for n = p^2 · 2^3 = 8p^2. Thus the hypothesis q ≥ 3 (odd q) is strictly necessary for uniqueness!
-/
theorem sharpness_q_eq_2 {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1) :
    dTieList p ≠ [] ∧
    IsProperDivisorSet (p ^ 2 * 2 ^ 3) (dTieList p) ∧
    ¬ SameSet (dTieList p) (dStarList p 2) ∧
    icgEnergy (p ^ 2 * 2 ^ 3) (dTieList p) = icgEnergy (p ^ 2 * 2 ^ 3) (dStarList p 2) := by
  have hne : p ≠ 2 := by omega
  have hq := two_isPrime
  have hprop := dTieList_isProper hp hp_odd
  refine ⟨by simp [dTieList], hprop, ?_, ?_⟩
  · intro hsame
    have hEq := (indOf_eq_indStar_iff hp hq hne hprop).mpr hsame
    rw [indOf_dTieList hp hp_odd] at hEq
    exact absurd hEq (by decide)
  · rw [icgEnergy_eq_matrixEnergy hp hq hne hprop,
        icgEnergy_eq_matrixEnergy hp hq hne (dStarList_isProper hp hq hne),
        indOf_dTieList hp hp_odd, indOf_dStarList hp hq hne]
    have hx : (p : Int) = ((p - 2 : Nat) : Int) + 2 := by have := hp.1; omega
    rw [hx]
    suffices ∀ x : Nat, matrixEnergy ((x : Int) + 2) 2 indTie = matrixEnergy ((x : Int) + 2) 2 indStar from
      this (p - 2)
    intro x
    have hx0 : (0 : Int) ≤ (x : Int) := Int.natCast_nonneg x
    have hx2 : (0 : Int) ≤ (x : Int) * (x : Int) := Int.mul_nonneg hx0 hx0
    have hpos : ∀ u : Int, 0 ≤ u → (u.natAbs : Int) = u := fun u hu => by omega
    have hneg : ∀ u : Int, u ≤ 0 → (u.natAbs : Int) = -u := fun u hu => by omega
    -- Compute each of the 12 weightedEntry values at (x + 2, 2) for indTie and indStar!
    -- Both equal 54 x^2 + 136 x + 96 (= 54 p^2 - 80 p + 40).
    have ht_eq : (matrixEnergy ((x : Int) + 2) 2 indTie : Int) =
        54 * ((x : Int) * (x : Int)) + 136 * (x : Int) + 96 := by
      unfold matrixEnergy
      simp only [Int.natCast_add]
      have t00 : weightedEntry ((x : Int) + 2) 2 indTie 0 0 = -(8 * ((x : Int) * (x : Int)) + 24 * (x : Int) + 16) := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indTie]; grind
      have t01 : weightedEntry ((x : Int) + 2) 2 indTie 0 1 = -(4 * ((x : Int) * (x : Int)) + 12 * (x : Int) + 8) := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indTie]; grind
      have t02 : weightedEntry ((x : Int) + 2) 2 indTie 0 2 = -(2 * ((x : Int) * (x : Int)) + 6 * (x : Int) + 4) := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indTie]; grind
      have t03 : weightedEntry ((x : Int) + 2) 2 indTie 0 3 = 6 * ((x : Int) * (x : Int)) + 18 * (x : Int) + 12 := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indTie]; grind
      have t10 : weightedEntry ((x : Int) + 2) 2 indTie 1 0 = 8 * ((x : Int) * (x : Int)) + 16 * (x : Int) + 8 := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indTie]; grind
      have t11 : weightedEntry ((x : Int) + 2) 2 indTie 1 1 = 4 * ((x : Int) * (x : Int)) + 8 * (x : Int) + 4 := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indTie]; grind
      have t12 : weightedEntry ((x : Int) + 2) 2 indTie 1 2 = 2 * ((x : Int) * (x : Int)) + 4 * (x : Int) + 2 := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indTie]; grind
      have t13 : weightedEntry ((x : Int) + 2) 2 indTie 1 3 = -(6 * ((x : Int) * (x : Int)) + 12 * (x : Int) + 6) := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indTie]; grind
      have t20 : weightedEntry ((x : Int) + 2) 2 indTie 2 0 = -(4 * ((x : Int) * (x : Int)) + 8 * (x : Int) + 8) := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indTie]; grind
      have t21 : weightedEntry ((x : Int) + 2) 2 indTie 2 1 = -(2 * ((x : Int) * (x : Int)) + 4 * (x : Int) + 4) := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indTie]; grind
      have t22 : weightedEntry ((x : Int) + 2) 2 indTie 2 2 = -((x : Int) * (x : Int) + 2 * (x : Int) + 2) := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indTie]; grind
      have t23 : weightedEntry ((x : Int) + 2) 2 indTie 2 3 = 7 * ((x : Int) * (x : Int)) + 22 * (x : Int) + 22 := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indTie]; grind
      rw [t00, t01, t02, t03, t10, t11, t12, t13, t20, t21, t22, t23]
      rw [hneg _ (by omega), hneg _ (by omega), hneg _ (by omega), hpos _ (by omega),
          hpos _ (by omega), hpos _ (by omega), hpos _ (by omega), hneg _ (by omega),
          hneg _ (by omega), hneg _ (by omega), hneg _ (by omega), hpos _ (by omega)]
      omega
    have hs_eq : (matrixEnergy ((x : Int) + 2) 2 indStar : Int) =
        54 * ((x : Int) * (x : Int)) + 136 * (x : Int) + 96 := by
      unfold matrixEnergy
      simp only [Int.natCast_add]
      have s00 : weightedEntry ((x : Int) + 2) 2 indStar 0 0 = -(8 * ((x : Int) * (x : Int)) + 24 * (x : Int) + 16) := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
      have s01 : weightedEntry ((x : Int) + 2) 2 indStar 0 1 = 4 * ((x : Int) * (x : Int)) + 12 * (x : Int) + 8 := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
      have s02 : weightedEntry ((x : Int) + 2) 2 indStar 0 2 = -(6 * ((x : Int) * (x : Int)) + 18 * (x : Int) + 12) := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
      have s03 : weightedEntry ((x : Int) + 2) 2 indStar 0 3 = 2 * ((x : Int) * (x : Int)) + 6 * (x : Int) + 4 := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
      have s10 : weightedEntry ((x : Int) + 2) 2 indStar 1 0 = 8 * ((x : Int) * (x : Int)) + 16 * (x : Int) + 8 := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
      have s11 : weightedEntry ((x : Int) + 2) 2 indStar 1 1 = -(4 * ((x : Int) * (x : Int)) + 8 * (x : Int) + 4) := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
      have s12 : weightedEntry ((x : Int) + 2) 2 indStar 1 2 = 6 * ((x : Int) * (x : Int)) + 12 * (x : Int) + 6 := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
      have s13 : weightedEntry ((x : Int) + 2) 2 indStar 1 3 = -(2 * ((x : Int) * (x : Int)) + 4 * (x : Int) + 2) := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
      have s20 : weightedEntry ((x : Int) + 2) 2 indStar 2 0 = -(4 * ((x : Int) * (x : Int)) + 8 * (x : Int) + 8) := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
      have s21 : weightedEntry ((x : Int) + 2) 2 indStar 2 1 = 2 * ((x : Int) * (x : Int)) + 4 * (x : Int) + 4 := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
      have s22 : weightedEntry ((x : Int) + 2) 2 indStar 2 2 = -(3 * ((x : Int) * (x : Int)) + 6 * (x : Int) + 6) := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
      have s23 : weightedEntry ((x : Int) + 2) 2 indStar 2 3 = 5 * ((x : Int) * (x : Int)) + 18 * (x : Int) + 18 := by
        simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
      rw [s00, s01, s02, s03, s10, s11, s12, s13, s20, s21, s22, s23]
      rw [hneg _ (by omega), hpos _ (by omega), hneg _ (by omega), hpos _ (by omega),
          hpos _ (by omega), hneg _ (by omega), hpos _ (by omega), hneg _ (by omega),
          hneg _ (by omega), hpos _ (by omega), hneg _ (by omega), hpos _ (by omega)]
      omega
    omega

/-- Constant 4×4 matrix M_q(2)_{b, f} = φ(2^{3-b}) c(2^b, 2^{3-f}). -/
private def mq2Coeff (b f : Nat) : Int :=
  match b, f with
  | 0, 2 => -4 | 0, 3 => 4
  | 1, 1 => -4 | 1, 2 => 2 | 1, 3 => 2
  | 2, 0 => -4 | 2, 1 => 2 | 2, 2 => 1 | 2, 3 => 1
  | 3, 0 => 4  | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 1
  | _, _ => 0

private theorem mqMat_two_eq (b f : Nat) (hb : b ≤ 3) (hf : f ≤ 3) :
    mqMat 2 b f = mq2Coeff b f := by
  match b, f with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => decide

private def coeffEntryQ2 (i : Nat) (X : Ind11) (a b : Nat) : Int :=
  let r (c : Nat) : Int :=
    X.get c 0 * mq2Coeff b 0 + X.get c 1 * mq2Coeff b 1 +
    X.get c 2 * mq2Coeff b 2 + X.get c 3 * mq2Coeff b 3
  aCoeff i a 0 * r 0 + aCoeff i a 1 * r 1 + aCoeff i a 2 * r 2

private def normQ2 (i : Nat) (X : Ind11) : Nat :=
  let row (a : Nat) : Nat :=
    (coeffEntryQ2 i X a 0).natAbs + (coeffEntryQ2 i X a 1).natAbs +
    (coeffEntryQ2 i X a 2).natAbs + (coeffEntryQ2 i X a 3).natAbs
  row 0 + row 1 + row 2

private theorem weightedEntry_q2_decomp (x : Nat) (X : Ind11) (a b : Nat) (ha : a ≤ 2) (hb : b ≤ 3) :
    weightedEntry ((x : Int) + 2) 2 X a b =
      coeffEntryQ2 0 X a b + (x : Int) * coeffEntryQ2 1 X a b +
      (x : Int) * (x : Int) * coeffEntryQ2 2 X a b := by
  unfold weightedEntry coeffEntryQ2
  rw [mpMat_decomp (x : Int) a 0 ha (by omega), mpMat_decomp (x : Int) a 1 ha (by omega),
      mpMat_decomp (x : Int) a 2 ha (by omega)]
  rw [mqMat_two_eq b 0 hb (by omega), mqMat_two_eq b 1 hb (by omega),
      mqMat_two_eq b 2 hb (by omega), mqMat_two_eq b 3 hb (by omega)]
  grind

private theorem natAbs_entry_q2_le (x : Nat) (X : Ind11) (a b : Nat) (ha : a ≤ 2) (hb : b ≤ 3) :
    (weightedEntry ((x : Int) + 2) 2 X a b).natAbs ≤
      (coeffEntryQ2 0 X a b).natAbs + x * (coeffEntryQ2 1 X a b).natAbs +
      x * x * (coeffEntryQ2 2 X a b).natAbs := by
  rw [weightedEntry_q2_decomp x X a b ha hb]
  have h1 := Int.natAbs_add_le
    (coeffEntryQ2 0 X a b + (x : Int) * coeffEntryQ2 1 X a b)
    ((x : Int) * (x : Int) * coeffEntryQ2 2 X a b)
  have h2 := Int.natAbs_add_le (coeffEntryQ2 0 X a b) ((x : Int) * coeffEntryQ2 1 X a b)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1 h2
  omega

private theorem matrixEnergy_q2_le_majorant (x : Nat) (X : Ind11) :
    matrixEnergy ((x : Int) + 2) 2 X ≤
      normQ2 0 X + x * normQ2 1 X + x * x * normQ2 2 X := by
  have e00 := natAbs_entry_q2_le x X 0 0 (by omega) (by omega)
  have e01 := natAbs_entry_q2_le x X 0 1 (by omega) (by omega)
  have e02 := natAbs_entry_q2_le x X 0 2 (by omega) (by omega)
  have e03 := natAbs_entry_q2_le x X 0 3 (by omega) (by omega)
  have e10 := natAbs_entry_q2_le x X 1 0 (by omega) (by omega)
  have e11 := natAbs_entry_q2_le x X 1 1 (by omega) (by omega)
  have e12 := natAbs_entry_q2_le x X 1 2 (by omega) (by omega)
  have e13 := natAbs_entry_q2_le x X 1 3 (by omega) (by omega)
  have e20 := natAbs_entry_q2_le x X 2 0 (by omega) (by omega)
  have e21 := natAbs_entry_q2_le x X 2 1 (by omega) (by omega)
  have e22 := natAbs_entry_q2_le x X 2 2 (by omega) (by omega)
  have e23 := natAbs_entry_q2_le x X 2 3 (by omega) (by omega)
  unfold matrixEnergy normQ2
  dsimp only
  simp only [Nat.mul_add]
  grind

private def normDirectQ2 (i : Nat)
    (x00 x01 x02 x03 x10 x11 x12 x13 x20 x21 x22 : Int) : Nat :=
  let r0 (b : Nat) : Int :=
    x00 * mq2Coeff b 0 + x01 * mq2Coeff b 1 + x02 * mq2Coeff b 2 + x03 * mq2Coeff b 3
  let r1 (b : Nat) : Int :=
    x10 * mq2Coeff b 0 + x11 * mq2Coeff b 1 + x12 * mq2Coeff b 2 + x13 * mq2Coeff b 3
  let r2 (b : Nat) : Int :=
    x20 * mq2Coeff b 0 + x21 * mq2Coeff b 1 + x22 * mq2Coeff b 2
  let ent (a b : Nat) : Int :=
    aCoeff i a 0 * r0 b + aCoeff i a 1 * r1 b + aCoeff i a 2 * r2 b
  let row (a : Nat) : Nat :=
    (ent a 0).natAbs + (ent a 1).natAbs + (ent a 2).natAbs + (ent a 3).natAbs
  row 0 + row 1 + row 2

private theorem normDirectQ2_eq_normQ2 (i : Nat)
    (x00 x01 x02 x03 x10 x11 x12 x13 x20 x21 x22 : Bool) :
    normDirectQ2 i (b2i x00) (b2i x01) (b2i x02) (b2i x03)
                   (b2i x10) (b2i x11) (b2i x12) (b2i x13)
                   (b2i x20) (b2i x21) (b2i x22) =
    normQ2 i ⟨x00, x01, x02, x03, x10, x11, x12, x13, x20, x21, x22⟩ := by
  simp [normDirectQ2, normQ2, coeffEntryQ2, Ind11.get, b2i]

private def isDTieBool (x00 x01 x02 x03 x10 x11 x12 x13 x20 x21 x22 : Bool) : Bool :=
  x00 && x01 && x02 && !x03 && !x10 && !x11 && !x12 && x13 && x20 && x21 && x22

private theorem eq_indTie_of_isDTieBool
    {x00 x01 x02 x03 x10 x11 x12 x13 x20 x21 x22 : Bool}
    (h : isDTieBool x00 x01 x02 x03 x10 x11 x12 x13 x20 x21 x22 = true) :
    (⟨x00, x01, x02, x03, x10, x11, x12, x13, x20, x21, x22⟩ : Ind11) = indTie := by
  cases x00 <;> cases x01 <;> cases x02 <;> cases x03 <;>
  cases x10 <;> cases x11 <;> cases x12 <;> cases x13 <;>
  cases x20 <;> cases x21 <;> cases x22 <;> first | rfl | exact absurd h (by decide)

private def checkQ2Le (i bound : Nat) : Bool :=
  forallBool fun x00 =>
  forallBool fun x01 =>
  forallBool fun x02 =>
  forallBool fun x03 =>
  forallBool fun x10 =>
  forallBool fun x11 =>
  forallBool fun x12 =>
  forallBool fun x13 =>
  forallBool fun x20 =>
  forallBool fun x21 =>
  forallBool fun x22 =>
    decide (normDirectQ2 i (b2i x00) (b2i x01) (b2i x02) (b2i x03)
                           (b2i x10) (b2i x11) (b2i x12) (b2i x13)
                           (b2i x20) (b2i x21) (b2i x22) ≤ bound)

private def checkQ2Strict2 : Bool :=
  forallBool fun x00 =>
  forallBool fun x01 =>
  forallBool fun x02 =>
  forallBool fun x03 =>
  forallBool fun x10 =>
  forallBool fun x11 =>
  forallBool fun x12 =>
  forallBool fun x13 =>
  forallBool fun x20 =>
  forallBool fun x21 =>
  forallBool fun x22 =>
    isDStarBool x00 x01 x02 x03 x10 x11 x12 x13 x20 x21 x22 ||
    isDTieBool x00 x01 x02 x03 x10 x11 x12 x13 x20 x21 x22 ||
    decide (normDirectQ2 2 (b2i x00) (b2i x01) (b2i x02) (b2i x03)
                           (b2i x10) (b2i x11) (b2i x12) (b2i x13)
                           (b2i x20) (b2i x21) (b2i x22) < 54)

private theorem checkQ2_0 : checkQ2Le 0 96 = true := by decide
private theorem checkQ2_1 : checkQ2Le 1 136 = true := by decide
private theorem checkQ2_2 : checkQ2Le 2 54 = true := by decide
private theorem checkQ2_2_strict : checkQ2Strict2 = true := by decide

private theorem normQ2_le_of_check {i bound : Nat} (hc : checkQ2Le i bound = true) (X : Ind11) :
    normQ2 i X ≤ bound := by
  rcases X with ⟨x00, x01, x02, x03, x10, x11, x12, x13, x20, x21, x22⟩
  unfold checkQ2Le at hc
  have h := forallBool_spec hc x00
  have h := forallBool_spec h x01
  have h := forallBool_spec h x02
  have h := forallBool_spec h x03
  have h := forallBool_spec h x10
  have h := forallBool_spec h x11
  have h := forallBool_spec h x12
  have h := forallBool_spec h x13
  have h := forallBool_spec h x20
  have h := forallBool_spec h x21
  have h := forallBool_spec h x22
  have hle := of_decide_eq_true h
  rwa [normDirectQ2_eq_normQ2] at hle

private theorem normQ2_2_lt_of_ne {X : Ind11} (hns : X ≠ indStar) (hnt : X ≠ indTie) :
    normQ2 2 X < 54 := by
  rcases X with ⟨x00, x01, x02, x03, x10, x11, x12, x13, x20, x21, x22⟩
  have hc := checkQ2_2_strict
  unfold checkQ2Strict2 at hc
  have h := forallBool_spec hc x00
  have h := forallBool_spec h x01
  have h := forallBool_spec h x02
  have h := forallBool_spec h x03
  have h := forallBool_spec h x10
  have h := forallBool_spec h x11
  have h := forallBool_spec h x12
  have h := forallBool_spec h x13
  have h := forallBool_spec h x20
  have h := forallBool_spec h x21
  have h := forallBool_spec h x22
  rcases (Bool.or_eq_true _ _).mp h with h12 | hlt
  · rcases (Bool.or_eq_true _ _).mp h12 with hs | ht
    · exact absurd (eq_indStar_of_isDStarBool hs) hns
    · exact absurd (eq_indTie_of_isDTieBool ht) hnt
  · have hlt' := of_decide_eq_true hlt
    rwa [normDirectQ2_eq_normQ2] at hlt'

private theorem indOf_eq_indTie_iff {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1)
    {D : List Nat} (hD : IsProperDivisorSet (p ^ 2 * 2 ^ 3) D) :
    indOf p 2 D = indTie ↔ SameSet D (dTieList p) := by
  have hne : p ≠ 2 := by omega
  have hq := two_isPrime
  constructor
  · intro heq d
    have h00 : 1 ∈ D := by have := congrArg Ind11.x00 heq; simpa [indOf, indTie] using this
    have h01 : 2 ∈ D := by have := congrArg Ind11.x01 heq; simpa [indOf, indTie] using this
    have h02 : 2 ^ 2 ∈ D := by have := congrArg Ind11.x02 heq; simpa [indOf, indTie] using this
    have h03 : 2 ^ 3 ∉ D := by have := congrArg Ind11.x03 heq; simpa [indOf, indTie] using this
    have h10 : p ∉ D := by have := congrArg Ind11.x10 heq; simpa [indOf, indTie] using this
    have h11 : p * 2 ∉ D := by have := congrArg Ind11.x11 heq; simpa [indOf, indTie] using this
    have h12 : p * 2 ^ 2 ∉ D := by have := congrArg Ind11.x12 heq; simpa [indOf, indTie] using this
    have h13 : p * 2 ^ 3 ∈ D := by have := congrArg Ind11.x13 heq; simpa [indOf, indTie] using this
    have h20 : p ^ 2 ∈ D := by have := congrArg Ind11.x20 heq; simpa [indOf, indTie] using this
    have h21 : p ^ 2 * 2 ∈ D := by have := congrArg Ind11.x21 heq; simpa [indOf, indTie] using this
    have h22 : p ^ 2 * 2 ^ 2 ∈ D := by have := congrArg Ind11.x22 heq; simpa [indOf, indTie] using this
    constructor
    · intro hd
      have ⟨hdvd, hlt⟩ := hD.2 d hd
      rcases (dvd_p2q3_iff hp hq hne).mp hdvd with ⟨c, f, hc, hf, rfl⟩
      match c, f with
      | 0, 0 => simp [dTieList]
      | 0, 1 => simp [dTieList]
      | 0, 2 => simp [dTieList]
      | 0, 3 => simp at hd; exact absurd hd h03
      | 1, 0 => simp at hd; exact absurd hd h10
      | 1, 1 => simp at hd; exact absurd hd h11
      | 1, 2 => simp at hd; exact absurd hd h12
      | 1, 3 => simp [dTieList, Nat.mul_comm]
      | 2, 0 => simp [dTieList]
      | 2, 1 => simp [dTieList, Nat.mul_comm]
      | 2, 2 => simp [dTieList, Nat.mul_comm]
      | 2, 3 => omega
    · intro hd
      simp only [dTieList, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h00
      · exact h01
      · exact h02
      · exact h20
      · simpa [Nat.mul_comm] using h21
      · simpa [Nat.mul_comm] using h22
      · simpa [Nat.mul_comm] using h13
  · intro hsame
    have hcongr : indOf p 2 D = indOf p 2 (dTieList p) := by
      unfold indOf
      have hdec : ∀ x, decide (x ∈ D) = decide (x ∈ dTieList p) := by
        intro x
        by_cases h : x ∈ dTieList p
        · simp [h, (hsame x).mpr h]
        · simp [h, mt (hsame x).mp h]
      simp [hdec]
    rw [hcongr, indOf_dTieList hp hp_odd]

private theorem matrixEnergy_star_q2_formula (x : Nat) :
    (matrixEnergy ((x : Int) + 2) 2 indStar : Int) =
      54 * ((x : Int) * (x : Int)) + 136 * (x : Int) + 96 := by
  have hx0 : (0 : Int) ≤ (x : Int) := Int.natCast_nonneg x
  have hx2 : (0 : Int) ≤ (x : Int) * (x : Int) := Int.mul_nonneg hx0 hx0
  have hpos : ∀ u : Int, 0 ≤ u → (u.natAbs : Int) = u := fun u hu => by omega
  have hneg : ∀ u : Int, u ≤ 0 → (u.natAbs : Int) = -u := fun u hu => by omega
  unfold matrixEnergy
  simp only [Int.natCast_add]
  have s00 : weightedEntry ((x : Int) + 2) 2 indStar 0 0 = -(8 * ((x : Int) * (x : Int)) + 24 * (x : Int) + 16) := by
    simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
  have s01 : weightedEntry ((x : Int) + 2) 2 indStar 0 1 = 4 * ((x : Int) * (x : Int)) + 12 * (x : Int) + 8 := by
    simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
  have s02 : weightedEntry ((x : Int) + 2) 2 indStar 0 2 = -(6 * ((x : Int) * (x : Int)) + 18 * (x : Int) + 12) := by
    simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
  have s03 : weightedEntry ((x : Int) + 2) 2 indStar 0 3 = 2 * ((x : Int) * (x : Int)) + 6 * (x : Int) + 4 := by
    simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
  have s10 : weightedEntry ((x : Int) + 2) 2 indStar 1 0 = 8 * ((x : Int) * (x : Int)) + 16 * (x : Int) + 8 := by
    simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
  have s11 : weightedEntry ((x : Int) + 2) 2 indStar 1 1 = -(4 * ((x : Int) * (x : Int)) + 8 * (x : Int) + 4) := by
    simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
  have s12 : weightedEntry ((x : Int) + 2) 2 indStar 1 2 = 6 * ((x : Int) * (x : Int)) + 12 * (x : Int) + 6 := by
    simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
  have s13 : weightedEntry ((x : Int) + 2) 2 indStar 1 3 = -(2 * ((x : Int) * (x : Int)) + 4 * (x : Int) + 2) := by
    simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
  have s20 : weightedEntry ((x : Int) + 2) 2 indStar 2 0 = -(4 * ((x : Int) * (x : Int)) + 8 * (x : Int) + 8) := by
    simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
  have s21 : weightedEntry ((x : Int) + 2) 2 indStar 2 1 = 2 * ((x : Int) * (x : Int)) + 4 * (x : Int) + 4 := by
    simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
  have s22 : weightedEntry ((x : Int) + 2) 2 indStar 2 2 = -(3 * ((x : Int) * (x : Int)) + 6 * (x : Int) + 6) := by
    simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
  have s23 : weightedEntry ((x : Int) + 2) 2 indStar 2 3 = 5 * ((x : Int) * (x : Int)) + 18 * (x : Int) + 18 := by
    simp only [weightedEntry, mpMat, mqMat, phiP, phiQ, aFactor, bFactor, Ind11.get, indStar]; grind
  rw [s00, s01, s02, s03, s10, s11, s12, s13, s20, s21, s22, s23]
  rw [hneg _ (by omega), hpos _ (by omega), hneg _ (by omega), hpos _ (by omega),
      hpos _ (by omega), hneg _ (by omega), hpos _ (by omega), hneg _ (by omega),
      hneg _ (by omega), hpos _ (by omega), hneg _ (by omega), hpos _ (by omega)]
  omega

/--
  COMPLETE GLOBAL MAXIMALITY & CLASSIFICATION AT q = 2:
  For every odd prime p and n = p^2 · 2^3 = 8p^2:
  1. E(8p^2, D*) = E(8p^2, D') = 54 p^2 - 80 p + 40;
  2. D* and D' have strictly distinct largest eigenvalues (vertex degrees):
     λ_0(D') - λ_0(D*) = 2((p - 1)^2 + 1) > 0, so ICG(8p^2, D') and ICG(8p^2, D*) are non-cospectral;
  3. EVERY proper divisor set D of 8p^2 satisfies E(8p^2, D) ≤ E(8p^2, D*) = E(8p^2, D');
  4. STRICTLY E(8p^2, D) < E(8p^2, D*) whenever D ≠ D* and D ≠ D' (exact two-maximiser classification!).
-/
theorem sharpness_q_eq_2_global_max {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1) :
    (icgEnergy (p ^ 2 * 2 ^ 3) (dStarList p 2) : Int) = 54 * (p : Int) ^ 2 - 80 * (p : Int) + 40 ∧
    icgEnergy (p ^ 2 * 2 ^ 3) (dTieList p) = icgEnergy (p ^ 2 * 2 ^ 3) (dStarList p 2) ∧
    eigenvalue (p ^ 2 * 2 ^ 3) (dTieList p) 0 - eigenvalue (p ^ 2 * 2 ^ 3) (dStarList p 2) 0 =
      2 * (((p : Int) - 1) ^ 2 + 1) ∧
    (∀ D, IsProperDivisorSet (p ^ 2 * 2 ^ 3) D →
      icgEnergy (p ^ 2 * 2 ^ 3) D ≤ icgEnergy (p ^ 2 * 2 ^ 3) (dStarList p 2)) ∧
    (∀ D, IsProperDivisorSet (p ^ 2 * 2 ^ 3) D →
      ¬ SameSet D (dStarList p 2) → ¬ SameSet D (dTieList p) →
      icgEnergy (p ^ 2 * 2 ^ 3) D < icgEnergy (p ^ 2 * 2 ^ 3) (dStarList p 2)) := by
  have hne : p ≠ 2 := by omega
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hq := two_isPrime
  have hx : (p : Int) = ((p - 2 : Nat) : Int) + 2 := by omega
  have hstar_nat : icgEnergy (p ^ 2 * 2 ^ 3) (dStarList p 2) =
      96 + (p - 2) * 136 + (p - 2) * (p - 2) * 54 := by
    rw [icgEnergy_eq_matrixEnergy hp hq hne (dStarList_isProper hp hq hne),
        indOf_dStarList hp hq hne, hx]
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    rw [h2]
    have hf := matrixEnergy_star_q2_formula (p - 2)
    have : ((96 + (p - 2) * 136 + (p - 2) * (p - 2) * 54 : Nat) : Int) =
        54 * (((p - 2 : Nat) : Int) * ((p - 2 : Nat) : Int)) + 136 * ((p - 2 : Nat) : Int) + 96 := by
      simp only [Int.natCast_add, Int.natCast_mul]
      omega
    omega
  refine ⟨?_, (sharpness_q_eq_2 hp hp_odd).2.2.2, ?_, ?_, ?_⟩
  · -- (1) Closed-form energy 54 p^2 - 80 p + 40
    rw [hstar_nat]
    simp only [Int.natCast_add, Int.natCast_mul, Int.pow_succ, Int.pow_zero]
    have : ((p - 2 : Nat) : Int) = (p : Int) - 2 := by omega
    rw [this]
    grind
  · -- (2) Distinct largest eigenvalues (vertex degrees at j = 0)
    have hgcd0 : Nat.gcd 0 (p ^ 2 * 2 ^ 3) = p ^ 2 * 2 ^ 3 := by simp
    rw [eigenvalue_eq_lamAB hp hq hne (by omega : 2 ≤ 2) (by omega : 3 ≤ 3) hgcd0 (dTieList_isProper hp hp_odd),
        eigenvalue_eq_lamAB hp hq hne (by omega : 2 ≤ 2) (by omega : 3 ≤ 3) hgcd0 (dStarList_isProper hp hq hne),
        indOf_dTieList hp hp_odd, indOf_dStarList hp hq hne]
    simp only [lamAB, Ind11.get, indTie, indStar, aFactor, bFactor, Int.pow_succ, Int.pow_zero]
    grind
  · -- (3) Global maximality over all proper divisor sets D of 8 p^2
    intro D hD
    rw [icgEnergy_eq_matrixEnergy hp hq hne hD, hx, hstar_nat]
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    rw [h2]
    have hle := matrixEnergy_q2_le_majorant (p - 2) (indOf p 2 D)
    have h0 := normQ2_le_of_check checkQ2_0 (indOf p 2 D)
    have h1 := normQ2_le_of_check checkQ2_1 (indOf p 2 D)
    have h2' := normQ2_le_of_check checkQ2_2 (indOf p 2 D)
    have m1 := Nat.mul_le_mul_left (p - 2) h1
    have m2 := Nat.mul_le_mul_left ((p - 2) * (p - 2)) h2'
    omega
  · -- (4) Exact two-maximiser classification: strict inequality for any D ∉ {D*, D'}
    intro D hD hns hnt
    rw [icgEnergy_eq_matrixEnergy hp hq hne hD, hx, hstar_nat]
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    rw [h2]
    have hle := matrixEnergy_q2_le_majorant (p - 2) (indOf p 2 D)
    have h0 := normQ2_le_of_check checkQ2_0 (indOf p 2 D)
    have h1 := normQ2_le_of_check checkQ2_1 (indOf p 2 D)
    have hXns : indOf p 2 D ≠ indStar := fun h => hns ((indOf_eq_indStar_iff hp hq hne hD).mp h)
    have hXnt : indOf p 2 D ≠ indTie := fun h => hnt ((indOf_eq_indTie_iff hp hp_odd hD).mp h)
    have h2' : normQ2 2 (indOf p 2 D) < 54 := normQ2_2_lt_of_ne hXns hXnt
    have hx_pos : 0 < (p - 2) * (p - 2) := Nat.mul_pos (by omega) (by omega)
    have m1 := Nat.mul_le_mul_left (p - 2) h1
    have m2 : (p - 2) * (p - 2) * normQ2 2 (indOf p 2 D) < (p - 2) * (p - 2) * 54 :=
      Nat.mul_lt_mul_of_pos_left h2' hx_pos
    omega

end ICG_P2Q3

#print axioms ICG_P2Q3.roldan_conjecture_1_3
#print axioms ICG_P2Q3.conjecture_1_3_general
#print axioms ICG_P2Q3.theorem_1_1_kronecker
#print axioms ICG_P2Q3.theorem_1_2_closed_form
#print axioms ICG_P2Q3.sharpness_q_eq_2
#print axioms ICG_P2Q3.sharpness_q_eq_2_global_max

