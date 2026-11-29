/-
  A309012/HalfRangeDiff.lean
  ==========================
  Half-Range Difference Lemma, Involution Ratio Class Lemma, and
  Intra-Fiber Difference-of-Squares Product Formulas (for both
  `p ≡ 1 (mod 4)` and `p ≡ 3 (mod 8)`).
-/
import A309012.Basic

namespace A309012

/-! ### Section 1: Ordered Pairs and Product Partition Utilities -/

/-- All ordered pairs `(x, y)` appearing in order in `L`. -/
def orderedPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ orderedPairs xs

theorem mem_orderedPairs_cons {α : Type} {x : α} {xs : List α} {p : α × α} :
    p ∈ orderedPairs (x :: xs) ↔ (p.1 = x ∧ p.2 ∈ xs) ∨ p ∈ orderedPairs xs := by
  simp only [orderedPairs, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨y, hy, rfl⟩ | h)
    · exact Or.inl ⟨rfl, hy⟩
    · exact Or.inr h
  · rintro (⟨h1, h2⟩ | h)
    · left; exact ⟨p.2, h2, by cases p; simp_all⟩
    · exact Or.inr h

theorem mem_orderedPairs_of_mem {α : Type} {L : List α} {a b : α}
    (h : (a, b) ∈ orderedPairs L) : a ∈ L ∧ b ∈ L := by
  induction L with
  | nil => simp [orderedPairs] at h
  | cons x xs ih =>
    rw [mem_orderedPairs_cons] at h
    rcases h with ⟨h1, h2⟩ | h
    · subst h1; exact ⟨by simp, by simp [h2]⟩
    · rcases ih h with ⟨ha, hb⟩
      exact ⟨by simp [ha], by simp [hb]⟩

theorem nodup_orderedPairs {α : Type} {L : List α} (hnd : L.Nodup) :
    (orderedPairs L).Nodup := by
  induction L with
  | nil => simp [orderedPairs]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hx_notin, hxs_nd⟩
    unfold orderedPairs
    rw [List.nodup_append]
    refine ⟨?_, ih hxs_nd, ?_⟩
    · exact nodup_map_of_injOn hxs_nd (fun _ _ _ _ h => (Prod.mk.inj h).2)
    · intro p hp1 q hq2 hpq
      subst hpq
      rw [List.mem_map] at hp1
      rcases hp1 with ⟨y, _, rfl⟩
      exact hx_notin (mem_orderedPairs_of_mem hq2).1

theorem mem_orderedPairs_range_map_succ {n i j : Nat} :
    (i, j) ∈ orderedPairs ((List.range n).map (· + 1)) ↔ 1 ≤ i ∧ i < j ∧ j ≤ n := by
  suffices h : ∀ (k len : Nat),
      (i, j) ∈ orderedPairs ((List.range len).map (· + k)) ↔ k ≤ i ∧ i < j ∧ j < k + len by
    rw [h 1 n]; omega
  intro k len
  induction len generalizing k with
  | zero => simp [orderedPairs]; omega
  | succ len ih =>
    have hstep : (List.range (len + 1)).map (· + k) = k :: (List.range len).map (· + (k + 1)) := by
      have hr : List.range (len + 1) = 0 :: (List.range len).map (· + 1) := List.range_succ_eq_map
      rw [hr, List.map_cons, List.map_map]
      simp only [Nat.zero_add, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro x _; simp [Function.comp]; omega
    rw [hstep, mem_orderedPairs_cons, ih (k + 1)]
    have hmem : j ∈ (List.range len).map (· + (k + 1)) ↔ k + 1 ≤ j ∧ j < k + 1 + len := by
      rw [List.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩; rw [List.mem_range] at hx; omega
      · intro ⟨h1, h2⟩; exact ⟨j - (k + 1), List.mem_range.mpr (by omega), by omega⟩
    rw [hmem]
    dsimp only
    omega

theorem mem_orderedPairs_halfRange {p i j : Nat} :
    (i, j) ∈ orderedPairs (halfRange p) ↔ 1 ≤ i ∧ i < j ∧ j ≤ (p - 1) / 2 :=
  mem_orderedPairs_range_map_succ

theorem invCount_eq_filter_orderedPairs (L : List Nat) (f : Nat → Nat) :
    invCount L f = ((orderedPairs L).filter (fun ij => decide (f ij.1 > f ij.2))).length := by
  induction L with
  | nil => rfl
  | cons i rest ih =>
    simp only [invCount, orderedPairs, List.filter_append, List.length_append, ih]
    congr 1
    rw [List.filter_map, List.length_map]
    rfl

theorem listProdInt_filter_partition {α : Type} (L : List α) (P : α → Bool) (f : α → Int) :
    listProdInt (L.map f) =
      listProdInt ((L.filter P).map f) * listProdInt ((L.filter (fun x => !P x)).map f) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, listProdInt_cons, List.filter_cons]
    cases h : P x
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map_cons, listProdInt_cons, ih]
      rw [← Int.mul_assoc, Int.mul_comm (f x), Int.mul_assoc]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.map_cons, listProdInt_cons, ih, Int.mul_assoc]

theorem listProdInt_map_neg_one_pow {α : Type} (L : List α) (P : α → Bool) :
    listProdInt (L.map (fun x => if P x = true then (-1 : Int) else 1)) =
      (-1 : Int) ^ ((L.filter P).length) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, listProdInt_cons, List.filter_cons]
    cases h : P x
    · simp [ih]
    · simp [ih, Int.pow_succ, Int.mul_comm]

theorem listSumNat_mod2_eq_filter_length {α : Type} (L : List α) (f : α → Nat) (P : α → Bool)
    (hpar : ∀ x ∈ L, f x % 2 = if P x = true then 1 else 0) :
    listSumNat (L.map f) % 2 = (L.filter P).length % 2 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx := hpar x (by simp)
    have hxs := ih (fun y hy => hpar y (by simp [hy]))
    simp only [List.map_cons, listSumNat_cons, List.filter_cons]
    cases h : P x
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hx ⊢
      omega
    · simp only [h, ↓reduceIte] at hx ⊢
      simp only [List.length_cons]
      omega

theorem listSumNat_range_map_succ (n : Nat) :
    2 * listSumNat ((List.range n).map (· + 1)) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, listSumNat_append]
    simp only [List.map_cons, List.map_nil, listSumNat_cons, listSumNat_nil, Nat.add_zero]
    rw [Nat.mul_add, ih]
    have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add]
      omega
    rw [h1]

/-! ### Section 2: `halfBar` Arithmetic and Multiplication Bijections -/

theorem halfBar_of_mem_halfRange {p x : Nat} (hx : x ∈ halfRange p) :
    halfBar p x = x := by
  rw [mem_halfRange] at hx
  unfold halfBar
  have hlt : x < p := by omega
  simp only [Nat.mod_eq_of_lt hlt, hx.2, ↓reduceIte]

theorem halfBar_eq_iff {p x y : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    halfBar p x = halfBar p y ↔ ((x : Int) ≡ (y : Int) [MOD p] ∨ (x : Int) ≡ -(y : Int) [MOD p]) := by
  have hp_pos : p > 0 := by have := hp.1; omega
  constructor
  · intro h
    have hx := halfBar_cong_pm (x := x) hp_pos
    have hy := halfBar_cong_pm (x := y) hp_pos
    rw [h] at hx
    split at hx <;> split at hy
    · exact Or.inl (cong_trans (cong_symm hx) hy)
    · exact Or.inr (cong_trans (cong_symm hx) hy)
    · have h1 := cong_trans (cong_symm hx) hy
      have h2 := cong_neg h1
      simp only [Int.neg_neg] at h2
      exact Or.inr h2
    · have h1 := cong_trans (cong_symm hx) hy
      have h2 := cong_neg h1
      simp only [Int.neg_neg] at h2
      exact Or.inl h2
  · intro h
    have hmod_x := cong_natMod p x
    have hmod_y := cong_natMod p y
    have hrx : x % p < p := Nat.mod_lt x hp_pos
    have hry : y % p < p := Nat.mod_lt y hp_pos
    rcases h with hpos | hneg
    · have h1 := cong_trans hmod_x (cong_trans hpos (cong_symm hmod_y))
      rw [cong_nat_iff hp_pos, Nat.mod_eq_of_lt hrx, Nat.mod_eq_of_lt hry] at h1
      unfold halfBar; simp [h1]
    · have hsum : ((x % p + y % p : Nat) : Int) ≡ 0 [MOD p] := by
        have h1 := cong_add hmod_x hmod_y
        have h2 : (x : Int) + (y : Int) ≡ 0 [MOD p] := by
          have := cong_add hneg (cong_refl p (y : Int))
          have h0 : -(y : Int) + (y : Int) = 0 := by omega
          rw [h0] at this; exact this
        have h3 := cong_trans h1 h2
        simpa [Int.natCast_add] using h3
      rw [cong_zero_iff_dvd, dvd_int_ofNat_iff] at hsum
      rcases hsum with ⟨k, hk⟩
      have hk_cases : k = 0 ∨ k = 1 := by
        by_cases h0 : k = 0
        · exact Or.inl h0
        · by_cases h1 : k = 1
          · exact Or.inr h1
          · have : p * k ≥ p * 2 := Nat.mul_le_mul_left p (by omega)
            omega
      rcases hk_cases with rfl | rfl
      · have hx0 : x % p = 0 := by omega
        have hy0 : y % p = 0 := by omega
        unfold halfBar; simp [hx0, hy0]
      · have hxy : x % p + y % p = p := by omega
        unfold halfBar; dsimp only
        split <;> split <;> omega

theorem halfBar_cong_eq {p x y : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    (h : (x : Int) ≡ (y : Int) [MOD p] ∨ (x : Int) ≡ -(y : Int) [MOD p]) :
    halfBar p x = halfBar p y :=
  (halfBar_eq_iff hp hodd).mpr h

theorem halfBar_mul_assoc {p a b x : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    halfBar p (a * halfBar p (b * x)) = halfBar p (a * b * x) := by
  have hp_pos : p > 0 := by have := hp.1; omega
  apply halfBar_cong_eq hp hodd
  have h := halfBar_cong_pm (x := b * x) hp_pos
  split at h
  · left
    have h1 := cong_mul (cong_refl p (a : Int)) h
    simpa [Int.natCast_mul, Int.mul_assoc] using h1
  · right
    have h1 := cong_mul (cong_refl p (a : Int)) h
    simpa [Int.natCast_mul, Int.mul_neg, Int.mul_assoc] using h1

theorem halfBar_mul_perm {p c : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hnd : ¬ (p ∣ c)) :
    ((halfRange p).map (fun x => halfBar p (c * x))).Perm (halfRange p) := by
  have hp_pos : p > 0 := by have := hp.1; omega
  have hmaps : ∀ x ∈ halfRange p, halfBar p (c * x) ∈ halfRange p := by
    intro x hx
    apply halfBar_mem_halfRange hp hodd
    intro hdvd
    rcases prime_dvd_mul_nat hp hdvd with h1 | h2
    · exact hnd h1
    · rw [mem_halfRange] at hx
      exact prime_not_dvd_of_lt hx.1 (by omega) ((dvd_int_ofNat_iff p x).mpr h2)
  have hinj : ∀ x ∈ halfRange p, ∀ y ∈ halfRange p,
      halfBar p (c * x) = halfBar p (c * y) → x = y := by
    intro x hx y hy hxy
    rw [halfBar_eq_iff hp hodd] at hxy
    have hc_nd : ¬ ((p : Int) ∣ (c : Int)) := fun h => hnd ((dvd_int_ofNat_iff p c).mp h)
    rw [mem_halfRange] at hx hy
    rcases hxy with hpos | hneg
    · have h1 : (c : Int) * (x : Int) ≡ (c : Int) * (y : Int) [MOD p] := by
        simpa [Int.natCast_mul] using hpos
      have h2 := cong_cancel_left hp hc_nd h1
      rw [cong_nat_iff hp_pos, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
      exact h2
    · have h1 : (c : Int) * (x : Int) ≡ (c : Int) * (-(y : Int)) [MOD p] := by
        simpa [Int.natCast_mul, Int.mul_neg] using hneg
      have h2 := cong_cancel_left hp hc_nd h1
      have hsum : ((x + y : Nat) : Int) ≡ 0 [MOD p] := by
        have := cong_add h2 (cong_refl p (y : Int))
        have h0 : -(y : Int) + (y : Int) = 0 := by omega
        rw [h0] at this
        simpa [Int.natCast_add] using this
      rw [cong_zero_iff_dvd, dvd_int_ofNat_iff] at hsum
      have := prime_not_dvd_of_lt (p := p) (x := x + y) (by omega) (by omega)
      exact absurd ((dvd_int_ofNat_iff p (x + y)).mpr hsum) this
  apply perm_of_nodup_subset_length
  · exact nodup_map_of_injOn (nodup_halfRange p) hinj
  · exact nodup_halfRange p
  · intro z hz
    rw [List.mem_map] at hz
    rcases hz with ⟨x, hx, rfl⟩
    exact hmaps x hx
  · simp

theorem halfBar_mul_prod {p c : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hnd : ¬ (p ∣ c)) :
    listProdInt ((halfRange p).map (fun x => (halfBar p (c * x) : Int))) =
      (fact ((p - 1) / 2) : Int) := by
  have h1 : listProdInt ((halfRange p).map (fun x : Nat => (halfBar p (c * x) : Int))) =
            listProdInt ((halfRange p).map (fun x : Nat => (x : Int))) := by
    have hpm := (halfBar_mul_perm hp hodd hnd).map (fun x : Nat => (x : Int))
    rw [List.map_map] at hpm
    exact listProdInt_perm hpm
  rw [h1]
  exact (fact_eq_listProdInt ((p - 1) / 2)).symm

theorem halfBar_mul_sum {p c : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hnd : ¬ (p ∣ c)) :
    listSumNat ((halfRange p).map (fun x => halfBar p (c * x))) = listSumNat (halfRange p) :=
  listSumNat_perm (halfBar_mul_perm hp hodd hnd)

/-! ### Section 3: The Half-Range Difference Lemma (All Odd Primes) -/

/-- Number of `x ∈ halfRange p` with `halfBar p (a * x) < x`. -/
def halfLtCount (p a : Nat) : Nat :=
  ((halfRange p).filter (fun x => decide (halfBar p (a * x) < x))).length

/-- Number of `x ∈ halfRange p` with `x + halfBar p (a * x) > (p - 1) / 2`. -/
def halfSumGtCount (p a : Nat) : Nat :=
  ((halfRange p).filter (fun x => decide (x + halfBar p (a * x) > (p - 1) / 2))).length

/-- Key unordered-pair identity: for `2 ≤ a ≤ p - 2` and `x ∈ halfRange p`,
    writing `y = halfBar p (a * x)`, the unordered pair `{halfBar p (y + x), |y - x|}`
    equals `{halfBar p ((a + 1) * x), halfBar p ((a - 1) * x)}`. -/
theorem halfBar_sum_diff_pair {p a x : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    (ha1 : 2 ≤ a) (ha2 : a ≤ p - 2) (hx : x ∈ halfRange p) :
    let y := halfBar p (a * x)
    let s := halfBar p (y + x)
    let d := if y ≥ x then y - x else x - y
    (s = halfBar p ((a + 1) * x) ∧ d = halfBar p ((a - 1) * x)) ∨
    (s = halfBar p ((a - 1) * x) ∧ d = halfBar p ((a + 1) * x)) := by
  have hp_pos : p > 0 := by have := hp.1; omega
  have hx_b := mem_halfRange.mp hx
  have ha_nd : ¬ (p ∣ a) := fun h =>
    prime_not_dvd_of_lt (by omega) (by omega) ((dvd_int_ofNat_iff p a).mpr h)
  have hx_nd : ¬ (p ∣ x) := fun h =>
    prime_not_dvd_of_lt hx_b.1 (by omega) ((dvd_int_ofNat_iff p x).mpr h)
  have hy_mem : halfBar p (a * x) ∈ halfRange p := by
    apply halfBar_mem_halfRange hp hodd
    intro h; rcases prime_dvd_mul_nat hp h with h1 | h2
    · exact ha_nd h1
    · exact hx_nd h2
  have hy_b := mem_halfRange.mp hy_mem
  have hy_ne : halfBar p (a * x) ≠ x := by
    intro heq
    have h1 := (halfBar_eq_iff hp hodd).mp (heq.trans (halfBar_of_mem_halfRange hx).symm)
    rcases h1 with hpos | hneg
    · have hsub : (((a - 1) * x : Nat) : Int) ≡ 0 [MOD p] := by
        have h' := cong_sub hpos (cong_refl p (x : Int))
        have hcast : ((a * x : Nat) : Int) - (x : Int) = (((a - 1) * x : Nat) : Int) := by
          have : (a - 1) * x + x = a * x := by
            rw [Nat.sub_mul, Nat.one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left x (by omega))
          omega
        rw [hcast] at h'
        have h0 : (x : Int) - (x : Int) = 0 := by omega
        rw [h0] at h'; exact h'
      rw [cong_zero_iff_dvd, dvd_int_ofNat_iff] at hsub
      rcases prime_dvd_mul_nat hp hsub with h' | h'
      · exact prime_not_dvd_of_lt (by omega) (by omega) ((dvd_int_ofNat_iff p (a - 1)).mpr h')
      · exact hx_nd h'
    · have hadd : (((a + 1) * x : Nat) : Int) ≡ 0 [MOD p] := by
        have h' := cong_add hneg (cong_refl p (x : Int))
        have hcast : ((a * x : Nat) : Int) + (x : Int) = (((a + 1) * x : Nat) : Int) := by
          have : (a + 1) * x = a * x + x := by rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [hcast] at h'
        have h0 : -(x : Int) + (x : Int) = 0 := by omega
        rw [h0] at h'; exact h'
      rw [cong_zero_iff_dvd, dvd_int_ofNat_iff] at hadd
      rcases prime_dvd_mul_nat hp hadd with h' | h'
      · exact prime_not_dvd_of_lt (by omega) (by omega) ((dvd_int_ofNat_iff p (a + 1)).mpr h')
      · exact hx_nd h'
  let y := halfBar p (a * x)
  let d := if y ≥ x then y - x else x - y
  have hd_mem : d ∈ halfRange p := by
    rw [mem_halfRange]; dsimp [d]; split <;> omega
  have hd_bar : d = halfBar p d := (halfBar_of_mem_halfRange hd_mem).symm
  have hd_pm : (d : Int) = (y : Int) - (x : Int) ∨ (d : Int) = -((y : Int) - (x : Int)) := by
    dsimp [d]; split
    · left; omega
    · right; omega
  have hpm := halfBar_cong_pm (p := p) (x := a * x) hp_pos
  change (if (a * x) % p ≤ (p - 1) / 2 then (y : Int) ≡ ((a * x : Nat) : Int) [MOD p]
          else (y : Int) ≡ -((a * x : Nat) : Int) [MOD p]) at hpm
  split at hpm
  · left
    constructor
    · apply halfBar_cong_eq hp hodd
      left
      have h1 := cong_add hpm (cong_refl p (x : Int))
      have hcast : ((a * x : Nat) : Int) + (x : Int) = (((a + 1) * x : Nat) : Int) := by
        have : (a + 1) * x = a * x + x := by rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [hcast] at h1
      change ((y + x : Nat) : Int) ≡ (((a + 1) * x : Nat) : Int) [MOD p]
      rw [Int.natCast_add]; exact h1
    · change d = halfBar p ((a - 1) * x)
      rw [hd_bar]
      apply halfBar_cong_eq hp hodd
      have hsub := cong_sub hpm (cong_refl p (x : Int))
      have hcast : ((a * x : Nat) : Int) - (x : Int) = (((a - 1) * x : Nat) : Int) := by
        have : (a - 1) * x + x = a * x := by
          rw [Nat.sub_mul, Nat.one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left x (by omega))
        omega
      rw [hcast] at hsub
      rcases hd_pm with h1 | h1
      · left; rw [h1]; exact hsub
      · right; rw [h1]; exact cong_neg hsub
  · right
    constructor
    · apply halfBar_cong_eq hp hodd
      right
      have h1 := cong_add hpm (cong_refl p (x : Int))
      have hcast : -((a * x : Nat) : Int) + (x : Int) = -(((a - 1) * x : Nat) : Int) := by
        have : (a - 1) * x + x = a * x := by
          rw [Nat.sub_mul, Nat.one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left x (by omega))
        omega
      rw [hcast] at h1
      change ((y + x : Nat) : Int) ≡ -(((a - 1) * x : Nat) : Int) [MOD p]
      rw [Int.natCast_add]; exact h1
    · change d = halfBar p ((a + 1) * x)
      rw [hd_bar]
      apply halfBar_cong_eq hp hodd
      have hsub := cong_sub hpm (cong_refl p (x : Int))
      have hcast : -((a * x : Nat) : Int) - (x : Int) = -(((a + 1) * x : Nat) : Int) := by
        have : (a + 1) * x = a * x + x := by rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [hcast] at hsub
      rcases hd_pm with h1 | h1
      · right; rw [h1]; exact hsub
      · left; rw [h1]; have := cong_neg hsub; simpa using this

/-- `halfSumGtCount p a` is ALWAYS even for `2 ≤ a ≤ p - 2`! -/
theorem halfSumGtCount_even {p a : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    (ha1 : 2 ≤ a) (ha2 : a ≤ p - 2) :
    halfSumGtCount p a % 2 = 0 := by
  have hnd_p : ¬ (p ∣ (a + 1)) := fun h =>
    prime_not_dvd_of_lt (by omega) (by omega) ((dvd_int_ofNat_iff p (a + 1)).mpr h)
  have hnd_m : ¬ (p ∣ (a - 1)) := fun h =>
    prime_not_dvd_of_lt (by omega) (by omega) ((dvd_int_ofNat_iff p (a - 1)).mpr h)
  have ha_nd : ¬ (p ∣ a) := fun h =>
    prime_not_dvd_of_lt (by omega) (by omega) ((dvd_int_ofNat_iff p a).mpr h)
  let f := fun x => halfBar p (halfBar p (a * x) + x) +
                    (if halfBar p (a * x) ≥ x then halfBar p (a * x) - x else x - halfBar p (a * x))
  have hpar : ∀ x ∈ halfRange p,
      f x % 2 = if decide (x + halfBar p (a * x) > (p - 1) / 2) = true then 1 else 0 := by
    intro x hx
    have hx_b := mem_halfRange.mp hx
    have hy_mem : halfBar p (a * x) ∈ halfRange p := by
      apply halfBar_mem_halfRange hp hodd
      intro h; rcases prime_dvd_mul_nat hp h with h1 | h2
      · exact ha_nd h1
      · exact prime_not_dvd_of_lt hx_b.1 (by omega) ((dvd_int_ofNat_iff p x).mpr h2)
    have hy_b := mem_halfRange.mp hy_mem
    let y := halfBar p (a * x)
    have hsum_lt : y + x < p := by omega
    have hs_eq : halfBar p (y + x) = if y + x ≤ (p - 1) / 2 then y + x else p - (y + x) := by
      unfold halfBar; rw [Nat.mod_eq_of_lt hsum_lt]
    by_cases hgt : x + y > (p - 1) / 2
    · have h1 : decide (x + y > (p - 1) / 2) = true := decide_eq_true hgt
      change (halfBar p (y + x) + (if y ≥ x then y - x else x - y)) % 2 =
        if decide (x + y > (p - 1) / 2) = true then 1 else 0
      rw [hs_eq, h1]
      simp only [↓reduceIte]
      split <;> split <;> omega
    · have h1 : decide (x + y > (p - 1) / 2) = false := decide_eq_false hgt
      change (halfBar p (y + x) + (if y ≥ x then y - x else x - y)) % 2 =
        if decide (x + y > (p - 1) / 2) = true then 1 else 0
      rw [hs_eq, h1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split <;> split <;> omega
  have h1 := listSumNat_mod2_eq_filter_length (halfRange p) f
    (fun x => decide (x + halfBar p (a * x) > (p - 1) / 2)) hpar
  unfold halfSumGtCount
  rw [← h1]
  have hfeq : (halfRange p).map f =
      (halfRange p).map (fun x => halfBar p ((a + 1) * x) + halfBar p ((a - 1) * x)) := by
    apply List.map_congr_left
    intro x hx
    rcases halfBar_sum_diff_pair hp hodd ha1 ha2 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp [f]; rw [h1, h2]
    · dsimp [f]; rw [h1, h2, Nat.add_comm]
  rw [hfeq, listSumNat_map_add, halfBar_mul_sum hp hodd hnd_p, halfBar_mul_sum hp hodd hnd_m]
  omega

/-- Half-Range Difference Lemma: for every odd prime `p` and `2 ≤ a ≤ p - 2`,
    `(a^2 - 1)^((p-1)/2) ≡ (-1)^(halfLtCount p a) [MOD p]`. -/
theorem halfRange_lt_parity {p a : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    (ha1 : 2 ≤ a) (ha2 : a ≤ p - 2) :
    ((a : Int) ^ 2 - 1) ^ ((p - 1) / 2) ≡ (-1 : Int) ^ (halfLtCount p a) [MOD p] := by
  have hp_pos : p > 0 := by have := hp.1; omega
  have hnd_p : ¬ (p ∣ (a + 1)) := fun h =>
    prime_not_dvd_of_lt (by omega) (by omega) ((dvd_int_ofNat_iff p (a + 1)).mpr h)
  have hnd_m : ¬ (p ∣ (a - 1)) := fun h =>
    prime_not_dvd_of_lt (by omega) (by omega) ((dvd_int_ofNat_iff p (a - 1)).mpr h)
  have ha_nd : ¬ (p ∣ a) := fun h =>
    prime_not_dvd_of_lt (by omega) (by omega) ((dvd_int_ofNat_iff p a).mpr h)
  -- Per-element congruence: (a^2 - 1) * x^2 ≡ (-1)^[y < x] * (-1)^[x+y > m] * bar((a+1)x) * bar((a-1)x)
  have hterm : ∀ x ∈ halfRange p,
      (((a : Int) ^ 2 - 1) * ((x : Int) ^ 2)) ≡
        ((if decide (halfBar p (a * x) < x) = true then (-1 : Int) else 1) *
         (if decide (x + halfBar p (a * x) > (p - 1) / 2) = true then (-1 : Int) else 1)) *
        ((halfBar p ((a + 1) * x) : Int) * (halfBar p ((a - 1) * x) : Int)) [MOD p] := by
    intro x hx
    have hx_b := mem_halfRange.mp hx
    have hy_mem : halfBar p (a * x) ∈ halfRange p := by
      apply halfBar_mem_halfRange hp hodd
      intro h; rcases prime_dvd_mul_nat hp h with h1 | h2
      · exact ha_nd h1
      · exact prime_not_dvd_of_lt hx_b.1 (by omega) ((dvd_int_ofNat_iff p x).mpr h2)
    have hy_b := mem_halfRange.mp hy_mem
    let y := halfBar p (a * x)
    let s := halfBar p (y + x)
    let d := if y ≥ x then y - x else x - y
    have hsd_mul : (s : Int) * (d : Int) =
        (halfBar p ((a + 1) * x) : Int) * (halfBar p ((a - 1) * x) : Int) := by
      rcases halfBar_sum_diff_pair hp hodd ha1 ha2 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp [s, d, y]; rw [h1, h2]
      · dsimp [s, d, y]; rw [h1, h2, Int.mul_comm]
    have hdiff_eq : (y : Int) - (x : Int) =
        (if decide (y < x) = true then (-1 : Int) else 1) * (d : Int) := by
      dsimp [d]
      by_cases hlt : y < x
      · have hge : ¬ (y ≥ x) := by omega
        simp [hlt, hge]; omega
      · have hge : y ≥ x := by omega
        simp [hlt, hge]; omega
    have hsum_cong : (y : Int) + (x : Int) ≡
        (if decide (x + y > (p - 1) / 2) = true then (-1 : Int) else 1) * (s : Int) [MOD p] := by
      have hlt : y + x < p := by omega
      have hs_eq : s = if y + x ≤ (p - 1) / 2 then y + x else p - (y + x) := by
        dsimp [s]; unfold halfBar; rw [Nat.mod_eq_of_lt hlt]
      rw [hs_eq]
      by_cases hgt : x + y > (p - 1) / 2
      · have hle : ¬ (y + x ≤ (p - 1) / 2) := by omega
        simp only [decide_eq_true hgt, ↓reduceIte, hle]
        exact ⟨1, by omega⟩
      · have hle : y + x ≤ (p - 1) / 2 := by omega
        simp only [decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte, hle, Int.one_mul]
        exact ⟨0, by omega⟩
    have hsq : ((a : Int) ^ 2 - 1) * (x : Int) ^ 2 ≡ (y : Int) ^ 2 - (x : Int) ^ 2 [MOD p] := by
      have hy2 := halfBar_sq_cong (p := p) (x := a * x) hp_pos
      have hmul : ((a * x : Nat) : Int) ^ 2 = (a : Int) ^ 2 * (x : Int) ^ 2 := by
        rw [Int.natCast_mul, Int.mul_pow]
      rw [hmul] at hy2
      have h1 := cong_sub (cong_symm hy2) (cong_refl p ((x : Int) ^ 2))
      have hring : (a : Int) ^ 2 * (x : Int) ^ 2 - (x : Int) ^ 2 = ((a : Int) ^ 2 - 1) * (x : Int) ^ 2 := by
        rw [Int.sub_mul, Int.one_mul]
      rw [hring] at h1
      exact h1
    have hfac : (y : Int) ^ 2 - (x : Int) ^ 2 = ((y : Int) - (x : Int)) * ((y : Int) + (x : Int)) := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.sub_mul, Int.mul_add]
      rw [Int.mul_comm (x : Int) (y : Int)]
      omega
    have h2 : ((y : Int) - (x : Int)) * ((y : Int) + (x : Int)) ≡
        ((if decide (y < x) = true then (-1 : Int) else 1) * (d : Int)) *
        ((if decide (x + y > (p - 1) / 2) = true then (-1 : Int) else 1) * (s : Int)) [MOD p] := by
      rw [← hdiff_eq]
      exact cong_mul (cong_refl p _) hsum_cong
    have h3 := cong_trans hsq (by rw [hfac]; exact h2)
    have hrearr :
        ((if decide (y < x) = true then (-1 : Int) else 1) * (d : Int)) *
        ((if decide (x + y > (p - 1) / 2) = true then (-1 : Int) else 1) * (s : Int)) =
        ((if decide (y < x) = true then (-1 : Int) else 1) *
         (if decide (x + y > (p - 1) / 2) = true then (-1 : Int) else 1)) *
        ((s : Int) * (d : Int)) := by
      let u1 := (if decide (y < x) = true then (-1 : Int) else 1)
      let u2 := (if decide (x + y > (p - 1) / 2) = true then (-1 : Int) else 1)
      calc (u1 * (d : Int)) * (u2 * (s : Int))
          = u1 * ((d : Int) * (u2 * (s : Int))) := Int.mul_assoc _ _ _
        _ = u1 * (u2 * ((d : Int) * (s : Int))) := by
            rw [← Int.mul_assoc (d : Int) u2 (s : Int), Int.mul_comm (d : Int) u2, Int.mul_assoc]
        _ = (u1 * u2) * ((s : Int) * (d : Int)) := by
            rw [← Int.mul_assoc, Int.mul_comm (d : Int) (s : Int)]
    rw [hrearr, hsd_mul] at h3
    exact h3
  have hprod := cong_listProdInt (halfRange p) _ _ hterm
  -- Simplify LHS
  rw [listProdInt_map_mul, listProdInt_map_const, length_halfRange] at hprod
  have hlhs_sq : listProdInt ((halfRange p).map (fun x : Nat => (x : Int) ^ 2)) =
      (fact ((p - 1) / 2) : Int) * (fact ((p - 1) / 2) : Int) := by
    have : (fun x : Nat => (x : Int) ^ 2) = (fun x : Nat => (x : Int) * (x : Int)) := by
      funext x; simp [Int.pow_succ]
    rw [this, listProdInt_map_mul]
    unfold halfRange
    rw [← fact_eq_listProdInt]
  rw [hlhs_sq] at hprod
  -- Simplify RHS
  rw [listProdInt_map_mul, listProdInt_map_mul, listProdInt_map_mul] at hprod
  rw [listProdInt_map_neg_one_pow, listProdInt_map_neg_one_pow] at hprod
  rw [halfBar_mul_prod hp hodd hnd_p, halfBar_mul_prod hp hodd hnd_m] at hprod
  -- Cancel (m!)^2
  have hmf_nd : ¬ ((p : Int) ∣ ((fact ((p - 1) / 2) : Int) * (fact ((p - 1) / 2) : Int))) := by
    intro h
    rcases prime_dvd_mul_int hp h with h1 | h1 <;>
      exact prime_not_dvd_fact hp (by omega) h1
  have hcancel := cong_cancel_right hp hmf_nd hprod
  -- Eliminate (-1)^(halfSumGtCount p a) = 1
  have hK : (-1 : Int) ^ (halfSumGtCount p a) = 1 := by
    rw [neg_one_pow_eq_ite, halfSumGtCount_even hp hodd ha1 ha2]; rfl
  change (((a : Int) ^ 2 - 1) ^ ((p - 1) / 2)) ≡
    (-1 : Int) ^ (halfLtCount p a) * (-1 : Int) ^ (halfSumGtCount p a) [MOD p] at hcancel
  rw [hK, Int.mul_one] at hcancel
  exact hcancel

/-- Product of `max(x, y)^2 - min(x, y)^2` over `x ∈ halfRange p` with `y = halfBar p (a * x)`. -/
theorem non_invol_ratio_class_prod {p a : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    (ha1 : 2 ≤ a) (ha2 : a ≤ p - 2) :
    listProdInt ((halfRange p).map (fun x =>
      let y := halfBar p (a * x)
      ((max x y : Nat) : Int) ^ 2 - ((min x y : Nat) : Int) ^ 2)) ≡
      (fact ((p - 1) / 2) : Int) ^ 2 [MOD p] := by
  have hp_pos : p > 0 := by have := hp.1; omega
  have hterm : ∀ x ∈ halfRange p,
      (((max x (halfBar p (a * x)) : Nat) : Int) ^ 2 -
       ((min x (halfBar p (a * x)) : Nat) : Int) ^ 2) ≡
      (if decide (halfBar p (a * x) < x) = true then (-1 : Int) else 1) *
        (((a : Int) ^ 2 - 1) * (x : Int) ^ 2) [MOD p] := by
    intro x _
    let y := halfBar p (a * x)
    have hsign : ((max x y : Nat) : Int) ^ 2 - ((min x y : Nat) : Int) ^ 2 =
        (if decide (y < x) = true then (-1 : Int) else 1) * ((y : Int) ^ 2 - (x : Int) ^ 2) := by
      by_cases hlt : y < x
      · have hmax : max x y = x := Nat.max_eq_left (by omega)
        have hmin : min x y = y := Nat.min_eq_right (by omega)
        rw [hmax, hmin, decide_eq_true hlt]; simp; omega
      · have hmax : max x y = y := Nat.max_eq_right (by omega)
        have hmin : min x y = x := Nat.min_eq_left (by omega)
        rw [hmax, hmin, decide_eq_false hlt]; simp
    rw [hsign]
    have hsq : (y : Int) ^ 2 - (x : Int) ^ 2 ≡ ((a : Int) ^ 2 - 1) * (x : Int) ^ 2 [MOD p] := by
      have hy2 := halfBar_sq_cong (p := p) (x := a * x) hp_pos
      have hmul : ((a * x : Nat) : Int) ^ 2 = (a : Int) ^ 2 * (x : Int) ^ 2 := by
        rw [Int.natCast_mul, Int.mul_pow]
      rw [hmul] at hy2
      have h1 := cong_sub hy2 (cong_refl p ((x : Int) ^ 2))
      have hring : (a : Int) ^ 2 * (x : Int) ^ 2 - (x : Int) ^ 2 = ((a : Int) ^ 2 - 1) * (x : Int) ^ 2 := by
        rw [Int.sub_mul, Int.one_mul]
      rw [hring] at h1
      exact h1
    exact cong_mul (cong_refl p _) hsq
  have hprod := cong_listProdInt (halfRange p) _ _ hterm
  rw [listProdInt_map_mul, listProdInt_map_neg_one_pow, listProdInt_map_mul,
      listProdInt_map_const, length_halfRange] at hprod
  have hsq : listProdInt ((halfRange p).map (fun x : Nat => (x : Int) ^ 2)) =
      (fact ((p - 1) / 2) : Int) ^ 2 := by
    have : (fun x : Nat => (x : Int) ^ 2) = (fun x : Nat => (x : Int) * (x : Int)) := by
      funext x; simp [Int.pow_succ]
    rw [this, listProdInt_map_mul]
    unfold halfRange
    rw [← fact_eq_listProdInt]
    simp [Int.pow_succ]
  rw [hsq] at hprod
  have hlt := halfRange_lt_parity hp hodd ha1 ha2
  have h1 : (-1 : Int) ^ (halfLtCount p a) *
      (((a : Int) ^ 2 - 1) ^ ((p - 1) / 2) * (fact ((p - 1) / 2) : Int) ^ 2) ≡
      (-1 : Int) ^ (halfLtCount p a) *
      ((-1 : Int) ^ (halfLtCount p a) * (fact ((p - 1) / 2) : Int) ^ 2) [MOD p] :=
    cong_mul (cong_refl p _) (cong_mul hlt (cong_refl p _))
  have hsq_neg1 : (-1 : Int) ^ (halfLtCount p a) * (-1 : Int) ^ (halfLtCount p a) = 1 := by
    rw [← Int.pow_add, show halfLtCount p a + halfLtCount p a = 2 * halfLtCount p a by omega,
        neg_one_pow_two_mul]
  have h1' : (-1 : Int) ^ (halfLtCount p a) *
      ((-1 : Int) ^ (halfLtCount p a) * (fact ((p - 1) / 2) : Int) ^ 2) =
      (fact ((p - 1) / 2) : Int) ^ 2 := by
    rw [← Int.mul_assoc, hsq_neg1, Int.one_mul]
  rw [h1'] at h1
  exact cong_trans hprod h1

/-! ### Section 4: The Involution Ratio Class Lemma (`p ≡ 1 (mod 4)`) -/

/-- For `p ≡ 1 (mod 4)` and `a^2 ≡ -1 [MOD p]` (`1 ≤ a < p`),
    the product over the `(p-1)/4` involution pairs `{x, y}` (`x < y = halfBar p (a * x)`)
    of `y^2 - x^2` is congruent to `(-1)^((p-1)/4) * ((p-1)/2)! [MOD p]`. -/
theorem invol_ratio_class_prod {p a : Nat} (hp : IsPrime p) (hp4 : p % 4 = 1)
    (ha1 : 1 ≤ a) (ha2 : a < p) (ha_sq : (a : Int) ^ 2 ≡ -1 [MOD p]) :
    let S := (halfRange p).filter (fun x => decide (x < halfBar p (a * x)))
    listProdInt (S.map (fun x => (halfBar p (a * x) : Int) ^ 2 - (x : Int) ^ 2)) ≡
      (-1 : Int) ^ ((p - 1) / 4) * (fact ((p - 1) / 2) : Int) [MOD p] := by
  have hp_pos : p > 0 := by have := hp.1; omega
  have hodd : p % 2 = 1 := by omega
  have ha_ge2 : 2 ≤ a := by
    by_cases h : 2 ≤ a
    · exact h
    · exfalso
      have ha_eq : a = 1 := by omega
      subst ha_eq
      have h1 : (1 : Int) ≡ -1 [MOD p] := by simpa [Int.pow_succ] using ha_sq
      exact not_cong_one_neg_one hp hodd h1
  have ha_le : a ≤ p - 2 := by
    by_cases h : a ≤ p - 2
    · exact h
    · exfalso
      have ha_eq : a = p - 1 := by omega
      subst ha_eq
      have h1 : ((p - 1 : Nat) : Int) ^ 2 ≡ 1 [MOD p] :=
        (sq_cong_one_iff hp (by omega) (by omega)).mpr (Or.inr rfl)
      exact not_cong_one_neg_one hp hodd (cong_trans (cong_symm h1) ha_sq)
  have ha_nd : ¬ (p ∣ a) := fun h =>
    prime_not_dvd_of_lt (by omega) (by omega) ((dvd_int_ofNat_iff p a).mpr h)
  have ham1_nd : ¬ (p ∣ (a - 1)) := fun h =>
    prime_not_dvd_of_lt (by omega) (by omega) ((dvd_int_ofNat_iff p (a - 1)).mpr h)
  -- Involution properties of f(x) = halfBar p (a * x) on halfRange p
  let f := fun x => halfBar p (a * x)
  have hf_mem : ∀ x ∈ halfRange p, f x ∈ halfRange p := by
    intro x hx
    apply halfBar_mem_halfRange hp hodd
    intro h; rcases prime_dvd_mul_nat hp h with h1 | h2
    · exact ha_nd h1
    · rw [mem_halfRange] at hx
      exact prime_not_dvd_of_lt hx.1 (by omega) ((dvd_int_ofNat_iff p x).mpr h2)
  have hf_invol : ∀ x ∈ halfRange p, f (f x) = x := by
    intro x hx
    dsimp [f]
    rw [halfBar_mul_assoc hp hodd]
    have h1 : halfBar p (a * a * x) = halfBar p x := by
      apply halfBar_cong_eq hp hodd
      right
      have hm := cong_mul ha_sq (cong_refl p (x : Int))
      simpa [Int.natCast_mul, Int.pow_succ] using hm
    rw [h1, halfBar_of_mem_halfRange hx]
  have hf_nofix : ∀ x ∈ halfRange p, f x ≠ x := by
    intro x hx heq
    have h1 := halfBar_sq_cong (p := p) (x := a * x) hp_pos
    change (f x : Int) ^ 2 ≡ ((a * x : Nat) : Int) ^ 2 [MOD p] at h1
    rw [heq, Int.natCast_mul, Int.mul_pow] at h1
    have h2 := cong_trans h1 (cong_mul ha_sq (cong_refl p ((x : Int) ^ 2)))
    have h3 : (2 : Int) * (x : Int) ^ 2 ≡ 0 [MOD p] := by
      have ha := cong_add h2 (cong_refl p ((x : Int) ^ 2))
      have hl : (x : Int) ^ 2 + (x : Int) ^ 2 = 2 * (x : Int) ^ 2 := by omega
      have hr : (-1 : Int) * (x : Int) ^ 2 + (x : Int) ^ 2 = 0 := by omega
      rw [hl, hr] at ha; exact ha
    rw [cong_zero_iff_dvd] at h3
    rcases prime_dvd_mul_int hp h3 with h2p | hxp
    · have := (dvd_int_ofNat_iff p 2).mp h2p
      rcases this with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' => have : p * (k' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos _); omega
    · rw [mem_halfRange] at hx
      exact prime_not_dvd_pow hp (prime_not_dvd_of_lt hx.1 (by omega)) 2 hxp
  -- S and S.map f partition halfRange p
  let S := (halfRange p).filter (fun x => decide (x < f x))
  have hS_nodup : S.Nodup := (nodup_halfRange p).filter _
  have hpart_perm : (S ++ S.map f).Perm (halfRange p) := by
    apply perm_of_nodup_mem_iff
    · rw [List.nodup_append]
      refine ⟨hS_nodup, ?_, ?_⟩
      · exact nodup_map_of_injOn hS_nodup (fun x hx y hy hxy => by
          have hx' := (List.mem_filter.mp hx).1
          have hy' := (List.mem_filter.mp hy).1
          rw [← hf_invol x hx', ← hf_invol y hy', hxy])
      · intro z hz1 z' hz2 heq
        subst heq
        rw [List.mem_filter] at hz1
        rw [List.mem_map] at hz2
        rcases hz2 with ⟨x, hx, rfl⟩
        rw [List.mem_filter] at hx
        have hlt1 : f x < f (f x) := by simpa using hz1.2
        have hlt2 : x < f x := by simpa using hx.2
        rw [hf_invol x hx.1] at hlt1
        omega
    · exact nodup_halfRange p
    · intro z
      rw [List.mem_append, List.mem_filter, List.mem_map]
      constructor
      · rintro (⟨hz, _⟩ | ⟨x, hx, rfl⟩)
        · exact hz
        · exact hf_mem x (List.mem_filter.mp hx).1
      · intro hz
        by_cases hlt : z < f z
        · exact Or.inl ⟨hz, decide_eq_true hlt⟩
        · right
          have hne := hf_nofix z hz
          have hgt : f z < z := by omega
          refine ⟨f z, ?_, hf_invol z hz⟩
          rw [List.mem_filter]
          refine ⟨hf_mem z hz, decide_eq_true ?_⟩
          rw [hf_invol z hz]; exact hgt
  -- For each x ∈ S, {y - x, halfBar p (y + x)} = {halfBar p ((a - 1) * x), halfBar p ((a - 1) * y)}
  have hpair : ∀ x ∈ S,
      let y := f x
      (y - x = halfBar p ((a - 1) * x) ∧ halfBar p (y + x) = halfBar p ((a - 1) * y)) ∨
      (halfBar p (y + x) = halfBar p ((a - 1) * x) ∧ y - x = halfBar p ((a - 1) * y)) := by
    intro x hx
    rw [List.mem_filter] at hx
    have hx_mem := hx.1
    have hlt : x < f x := by simpa using hx.2
    have hx_b := mem_halfRange.mp hx_mem
    have hy_b := mem_halfRange.mp (hf_mem x hx_mem)
    let y := f x
    have hdiff_bar : y - x = halfBar p (y - x) :=
      (halfBar_of_mem_halfRange (mem_halfRange.mpr ⟨by omega, by omega⟩)).symm
    have hpm := halfBar_cong_pm (p := p) (x := a * x) hp_pos
    change (if (a * x) % p ≤ (p - 1) / 2 then (y : Int) ≡ ((a * x : Nat) : Int) [MOD p]
            else (y : Int) ≡ -((a * x : Nat) : Int) [MOD p]) at hpm
    split at hpm
    · left
      constructor
      · rw [hdiff_bar]; apply halfBar_cong_eq hp hodd; left
        have h1 := cong_sub hpm (cong_refl p (x : Int))
        have hc1 : ((y - x : Nat) : Int) = (y : Int) - (x : Int) := by omega
        have hc2 : ((a * x : Nat) : Int) - (x : Int) = (((a - 1) * x : Nat) : Int) := by
          have : (a - 1) * x + x = a * x := by
            rw [Nat.sub_mul, Nat.one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left x (by omega))
          omega
        rw [hc1]; rw [hc2] at h1; exact h1
      · apply halfBar_cong_eq hp hodd; right
        -- (a - 1) * y ≡ (a - 1) * a * x = (a^2 - a) * x ≡ (-1 - a) * x ≡ -(x + y)
        have h1 : (((a - 1) * y : Nat) : Int) ≡ ((a : Int) - 1) * ((a : Int) * (x : Int)) [MOD p] := by
          have hc : (((a - 1) * y : Nat) : Int) = ((a : Int) - 1) * (y : Int) := by
            rw [Int.natCast_mul]; have : ((a - 1 : Nat) : Int) = (a : Int) - 1 := by omega
            rw [this]
          rw [hc]
          have := cong_mul (cong_refl p ((a : Int) - 1)) hpm
          simpa [Int.natCast_mul] using this
        have h2 : ((a : Int) - 1) * ((a : Int) * (x : Int)) ≡ -((x : Int) + (y : Int)) [MOD p] := by
          have hr : ((a : Int) - 1) * ((a : Int) * (x : Int)) = ((a : Int) ^ 2) * (x : Int) - ((a * x : Nat) : Int) := by
            rw [Int.sub_mul, Int.one_mul, ← Int.mul_assoc, Int.natCast_mul]
            simp [Int.pow_succ]
          rw [hr]
          have h2a := cong_mul ha_sq (cong_refl p (x : Int))
          have h2b := cong_sub h2a (cong_symm hpm)
          have hr2 : (-1 : Int) * (x : Int) - (y : Int) = -((x : Int) + (y : Int)) := by omega
          rw [hr2] at h2b; exact h2b
        have h3 := cong_symm (cong_trans h1 h2)
        have h4 := cong_neg h3
        simp only [Int.neg_neg] at h4
        simpa [Int.natCast_add, Int.add_comm] using h4
    · right
      constructor
      · apply halfBar_cong_eq hp hodd; right
        have h1 := cong_add hpm (cong_refl p (x : Int))
        have hc : -((a * x : Nat) : Int) + (x : Int) = -(((a - 1) * x : Nat) : Int) := by
          have : (a - 1) * x + x = a * x := by
            rw [Nat.sub_mul, Nat.one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left x (by omega))
          omega
        rw [hc] at h1
        change ((y + x : Nat) : Int) ≡ -(((a - 1) * x : Nat) : Int) [MOD p]
        rw [Int.natCast_add]; exact h1
      · rw [hdiff_bar]; apply halfBar_cong_eq hp hodd; right
        have h1 : (((a - 1) * y : Nat) : Int) ≡ ((a : Int) - 1) * (-((a : Int) * (x : Int))) [MOD p] := by
          have hc : (((a - 1) * y : Nat) : Int) = ((a : Int) - 1) * (y : Int) := by
            rw [Int.natCast_mul]; have : ((a - 1 : Nat) : Int) = (a : Int) - 1 := by omega
            rw [this]
          rw [hc]
          have := cong_mul (cong_refl p ((a : Int) - 1)) hpm
          simpa [Int.natCast_mul] using this
        have h2 : ((a : Int) - 1) * (-((a : Int) * (x : Int))) ≡ -((y : Int) - (x : Int)) [MOD p] := by
          have hr : ((a : Int) - 1) * (-((a : Int) * (x : Int))) = -((a : Int) ^ 2 * (x : Int)) + ((a * x : Nat) : Int) := by
            rw [Int.mul_neg, Int.sub_mul, Int.one_mul, ← Int.mul_assoc, Int.natCast_mul]
            simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
            omega
          rw [hr]
          have h2a := cong_neg (cong_mul ha_sq (cong_refl p (x : Int)))
          have h2b := cong_add h2a (cong_neg (cong_symm hpm))
          have hr2 : -((-1 : Int) * (x : Int)) + -(y : Int) = -((y : Int) - (x : Int)) := by omega
          rw [hr2] at h2b
          simpa [Int.neg_neg] using h2b
        have h3 := cong_symm (cong_trans h1 h2)
        have h4 := cong_neg h3
        simp only [Int.neg_neg] at h4
        have hc1 : ((y - x : Nat) : Int) = (y : Int) - (x : Int) := by omega
        rw [hc1]; exact h4
  -- Parity of K2 = #{x ∈ S : x + f x > (p - 1) / 2}
  let K2 := (S.filter (fun x => decide (x + f x > (p - 1) / 2))).length
  have hK2_par : K2 % 2 = ((p - 1) / 4) % 2 := by
    let g := fun x => (f x - x) + halfBar p (f x + x)
    have hg_par : ∀ x ∈ S, g x % 2 = if decide (x + f x > (p - 1) / 2) = true then 1 else 0 := by
      intro x hx
      rw [List.mem_filter] at hx
      have hx_b := mem_halfRange.mp hx.1
      have hy_b := mem_halfRange.mp (hf_mem x hx.1)
      have hlt : x < f x := by simpa using hx.2
      have hs_eq : halfBar p (f x + x) = if f x + x ≤ (p - 1) / 2 then f x + x else p - (f x + x) := by
        unfold halfBar; rw [Nat.mod_eq_of_lt (by omega)]
      dsimp [g]; rw [hs_eq]
      by_cases hgt : x + f x > (p - 1) / 2
      · rw [decide_eq_true hgt]; simp only [↓reduceIte]; split <;> omega
      · rw [decide_eq_false hgt]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> omega
    have h1 := listSumNat_mod2_eq_filter_length S g (fun x => decide (x + f x > (p - 1) / 2)) hg_par
    dsimp [K2]; rw [← h1]
    have hg_eq : S.map g = S.map (fun x => halfBar p ((a - 1) * x) + halfBar p ((a - 1) * f x)) := by
      apply List.map_congr_left
      intro x hx
      rcases hpair x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp [g]; rw [h1, h2]
      · dsimp [g]; rw [h1, h2, Nat.add_comm]
    rw [hg_eq, listSumNat_map_add]
    have hsum_eq : listSumNat (S.map (fun x => halfBar p ((a - 1) * x))) +
                   listSumNat (S.map (fun x => halfBar p ((a - 1) * f x))) =
                   listSumNat (halfRange p) := by
      have h2 : listSumNat ((S ++ S.map f).map (fun z => halfBar p ((a - 1) * z))) =
                listSumNat ((halfRange p).map (fun z => halfBar p ((a - 1) * z))) :=
        listSumNat_perm (hpart_perm.map _)
      rw [List.map_append, listSumNat_append, List.map_map] at h2
      rw [halfBar_mul_sum hp hodd ham1_nd] at h2
      exact h2
    rw [hsum_eq]
    have htot := listSumNat_range_map_succ ((p - 1) / 2)
    change 2 * listSumNat (halfRange p) = ((p - 1) / 2) * ((p - 1) / 2 + 1) at htot
    let q := (p - 1) / 4
    have hm_eq : (p - 1) / 2 = 2 * q := by omega
    rw [hm_eq] at htot
    have htot2 : listSumNat (halfRange p) = q * (2 * q + 1) := by
      have : 2 * (q * (2 * q + 1)) = (2 * q) * (2 * q + 1) := by rw [Nat.mul_assoc]
      omega
    rw [htot2]
    have : q * (2 * q + 1) = 2 * (q * q) + q := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
    omega
  -- Product over S
  have hterm : ∀ x ∈ S,
      ((f x : Int) ^ 2 - (x : Int) ^ 2) ≡
        (if decide (x + f x > (p - 1) / 2) = true then (-1 : Int) else 1) *
        ((halfBar p ((a - 1) * x) : Int) * (halfBar p ((a - 1) * f x) : Int)) [MOD p] := by
    intro x hx
    have hx_f := List.mem_filter.mp hx
    have hx_b := mem_halfRange.mp hx_f.1
    have hy_b := mem_halfRange.mp (hf_mem x hx_f.1)
    have hlt : x < f x := by simpa using hx_f.2
    let y := f x
    have hfac : (y : Int) ^ 2 - (x : Int) ^ 2 = ((y - x : Nat) : Int) * ((y : Int) + (x : Int)) := by
      have hc : ((y - x : Nat) : Int) = (y : Int) - (x : Int) := by omega
      rw [hc]
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.sub_mul, Int.mul_add]
      rw [Int.mul_comm (x : Int) (y : Int)]; omega
    have hsum_cong : (y : Int) + (x : Int) ≡
        (if decide (x + y > (p - 1) / 2) = true then (-1 : Int) else 1) * (halfBar p (y + x) : Int) [MOD p] := by
      have hs_eq : halfBar p (y + x) = if y + x ≤ (p - 1) / 2 then y + x else p - (y + x) := by
        unfold halfBar; rw [Nat.mod_eq_of_lt (by omega)]
      rw [hs_eq]
      by_cases hgt : x + y > (p - 1) / 2
      · have hle : ¬ (y + x ≤ (p - 1) / 2) := by omega
        simp only [decide_eq_true hgt, ↓reduceIte, hle]
        exact ⟨1, by omega⟩
      · have hle : y + x ≤ (p - 1) / 2 := by omega
        simp only [decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte, hle, Int.one_mul]
        exact ⟨0, by omega⟩
    have hmul_eq : ((y - x : Nat) : Int) * (halfBar p (y + x) : Int) =
        (halfBar p ((a - 1) * x) : Int) * (halfBar p ((a - 1) * y) : Int) := by
      rcases hpair x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Int.mul_comm]
    rw [hfac]
    have h1 := cong_mul (cong_refl p ((y - x : Nat) : Int)) hsum_cong
    have hrearr : ((y - x : Nat) : Int) *
        ((if decide (x + y > (p - 1) / 2) = true then (-1 : Int) else 1) * (halfBar p (y + x) : Int)) =
        (if decide (x + y > (p - 1) / 2) = true then (-1 : Int) else 1) *
        (((y - x : Nat) : Int) * (halfBar p (y + x) : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm ((y - x : Nat) : Int), Int.mul_assoc]
    rw [hrearr, hmul_eq] at h1
    exact h1
  have hprod := cong_listProdInt S _ _ hterm
  rw [listProdInt_map_mul, listProdInt_map_neg_one_pow, listProdInt_map_mul] at hprod
  have hmf : listProdInt (S.map (fun x => (halfBar p ((a - 1) * x) : Int))) *
             listProdInt (S.map (fun x => (halfBar p ((a - 1) * f x) : Int))) =
             (fact ((p - 1) / 2) : Int) := by
    have h2 : listProdInt ((S ++ S.map f).map (fun z => (halfBar p ((a - 1) * z) : Int))) =
              listProdInt ((halfRange p).map (fun z => (halfBar p ((a - 1) * z) : Int))) :=
      listProdInt_perm (hpart_perm.map _)
    rw [List.map_append, listProdInt_append, List.map_map] at h2
    rw [halfBar_mul_prod hp hodd ham1_nd] at h2
    exact h2
  rw [hmf] at hprod
  have hneg_eq : (-1 : Int) ^ K2 = (-1 : Int) ^ ((p - 1) / 4) := by
    rw [neg_one_pow_eq_ite K2, neg_one_pow_eq_ite ((p - 1) / 4), hK2_par]
  change listProdInt (S.map (fun x => (f x : Int) ^ 2 - (x : Int) ^ 2)) ≡
    (-1 : Int) ^ K2 * (fact ((p - 1) / 2) : Int) [MOD p] at hprod
  rw [hneg_eq] at hprod
  exact hprod

/-! ### Section 5: Intra-Fiber and Full Difference-of-Squares Products -/

/-- All ordered pairs `(i, j)` in `halfRange p` lying in the same `2d`-th power fiber. -/
def sameFiberPairs (p d : Nat) : List (Nat × Nat) :=
  (orderedPairs (halfRange p)).filter (fun ij => decide (ij.1 ^ (2 * d) % p = ij.2 ^ (2 * d) % p))

/-- Helper: every `d`-th root of unity in `nzRange p` is a power of an element `z` of order `2d` squared. -/
theorem pow_eq_one_exists_exp {p d : Nat} {z x : Nat} (hp : IsPrime p) (hd : d ≥ 1)
    (hz_ord : HasOrder p (z : Int) (2 * d))
    (hx_mem : x ∈ nzRange p) (hx_pow : (x : Int) ^ d ≡ 1 [MOD p]) :
    ∃ k < d, (x : Int) ≡ ((z : Int) ^ (2 * k)) [MOD p] := by
  have hp_pos : p > 0 := by have := hp.1; omega
  let roots := (List.range d).map (fun k => ((z ^ (2 * k)) % p))
  have hroots_nodup : roots.Nodup := by
    apply nodup_map_of_injOn List.nodup_range
    intro k1 hk1 k2 hk2 heq
    rw [List.mem_range] at hk1 hk2
    have hc : ((z : Int) ^ (2 * k1)) ≡ ((z : Int) ^ (2 * k2)) [MOD p] := by
      have h1 := cong_natMod p (z ^ (2 * k1))
      have h2 := cong_natMod p (z ^ (2 * k2))
      rw [heq] at h1
      have := cong_trans (cong_symm h1) h2
      simpa [Int.natCast_pow] using this
    by_cases hle : k1 ≤ k2
    · have hpow : (z : Int) ^ (2 * k2) = (z : Int) ^ (2 * k1) * (z : Int) ^ (2 * (k2 - k1)) := by
        rw [← Int.pow_add]; congr 1; omega
      rw [hpow] at hc
      have hnd_z : ¬ ((p : Int) ∣ (z : Int)) := by
        intro hdz
        have h0 := cong_pow ((cong_zero_iff_dvd _).mpr hdz) (2 * d)
        have hzero : (0 : Int) ^ (2 * d) = 0 := by
          have : 2 * d = (2 * d - 1) + 1 := by omega
          rw [this, Int.pow_succ]; simp
        rw [hzero] at h0
        have h10 := cong_trans (cong_symm hz_ord.2.1) h0
        rw [cong_zero_iff_dvd] at h10
        have := (dvd_int_ofNat_iff p 1).mp h10
        rcases this with ⟨q, hq⟩
        have := hp.1
        cases q with
        | zero => omega
        | succ q' => have : p * (q' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos _); omega
      have h1 := cong_cancel_left hp (prime_not_dvd_pow hp hnd_z (2 * k1))
        (show (z : Int) ^ (2 * k1) * (z : Int) ^ (2 * (k2 - k1)) ≡ (z : Int) ^ (2 * k1) * 1 [MOD p] by
          rw [Int.mul_one]; exact cong_symm hc)
      have hdvd := order_dvd_of_pow_cong_one hz_ord h1
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ q' =>
        have : 2 * d * (q' + 1) ≥ 2 * d := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        omega
    · have hpow : (z : Int) ^ (2 * k1) = (z : Int) ^ (2 * k2) * (z : Int) ^ (2 * (k1 - k2)) := by
        rw [← Int.pow_add]; congr 1; omega
      rw [hpow] at hc
      have hnd_z : ¬ ((p : Int) ∣ (z : Int)) := by
        intro hdz
        have h0 := cong_pow ((cong_zero_iff_dvd _).mpr hdz) (2 * d)
        have hzero : (0 : Int) ^ (2 * d) = 0 := by
          have : 2 * d = (2 * d - 1) + 1 := by omega
          rw [this, Int.pow_succ]; simp
        rw [hzero] at h0
        have h10 := cong_trans (cong_symm hz_ord.2.1) h0
        rw [cong_zero_iff_dvd] at h10
        have := (dvd_int_ofNat_iff p 1).mp h10
        rcases this with ⟨q, hq⟩
        have := hp.1
        cases q with
        | zero => omega
        | succ q' => have : p * (q' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos _); omega
      have h1 := cong_cancel_left hp (prime_not_dvd_pow hp hnd_z (2 * k2))
        (show (z : Int) ^ (2 * k2) * (z : Int) ^ (2 * (k1 - k2)) ≡ (z : Int) ^ (2 * k2) * 1 [MOD p] by
          rw [Int.mul_one]; exact hc)
      have hdvd := order_dvd_of_pow_cong_one hz_ord h1
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ q' =>
        have : 2 * d * (q' + 1) ≥ 2 * d := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        omega
  have hroots_sub : ∀ y ∈ roots, y ∈ (nzRange p).filter (fun w => decide (w ^ d % p = 1)) := by
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨k, _, rfl⟩
    rw [List.mem_filter]
    have hpow : ((z ^ (2 * k) % p : Nat) : Int) ^ d ≡ 1 [MOD p] := by
      have h1 := cong_pow (cong_natMod p (z ^ (2 * k))) d
      rw [Int.natCast_pow, ← Int.pow_mul, show 2 * k * d = (2 * d) * k by
        rw [Nat.mul_comm (2 * k) d, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc]] at h1
      rw [Int.pow_mul] at h1
      have h2 := cong_pow hz_ord.2.1 k
      simp only [Int.one_pow] at h2
      exact cong_trans h1 h2
    have hmod1 : (z ^ (2 * k) % p) ^ d % p = 1 := by
      rw [← Int.natCast_pow, cong_nat_one_iff hp.1] at hpow
      exact hpow
    have hne0 : z ^ (2 * k) % p ≠ 0 := by
      intro h0; rw [h0] at hmod1
      have : 0 ^ d = 0 := by
        have : d = (d - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; simp
      rw [this, Nat.zero_mod] at hmod1; omega
    have hlt : z ^ (2 * k) % p < p := Nat.mod_lt _ hp_pos
    exact ⟨mem_nzRange.mpr ⟨by omega, by omega⟩, decide_eq_true hmod1⟩
  have hle := card_pow_eq_one_le hp hd
  have hlen_ge : roots.length ≤ ((nzRange p).filter (fun w => decide (w ^ d % p = 1))).length :=
    sublist_length_le_of_nodup hroots_nodup hroots_sub
  have hlen_eq : roots.length = ((nzRange p).filter (fun w => decide (w ^ d % p = 1))).length := by
    have hrl : roots.length = d := by simp [roots]
    omega
  have hperm := perm_of_nodup_subset_length hroots_nodup
    ((nodup_nzRange p).filter _) hroots_sub hlen_eq
  have hx_in : x ∈ (nzRange p).filter (fun w => decide (w ^ d % p = 1)) := by
    rw [List.mem_filter]
    refine ⟨hx_mem, decide_eq_true ?_⟩
    rw [← Int.natCast_pow, cong_nat_one_iff hp.1] at hx_pow
    exact hx_pow
  have hx_roots : x ∈ roots := hperm.mem_iff.mpr hx_in
  rw [List.mem_map] at hx_roots
  rcases hx_roots with ⟨k, hk, hkx⟩
  refine ⟨k, List.mem_range.mp hk, ?_⟩
  rw [← hkx]
  simpa [Int.natCast_pow] using cong_natMod p (z ^ (2 * k))

/-- For any odd prime `p`, any divisor `d ∣ (p - 1) / 2` with `d ≥ 1`, and an element
    `z` of order `2 * d` mod `p`:
    - If `d` is even (so `p ≡ 1 (mod 4)`):
      `prod_{(i,j) ∈ sameFiberPairs p d} (j^2 - i^2) ≡ (-1)^(d/2 - 1 + (p-1)/4) * ((p-1)/2)! [MOD p]`.
    - If `d` is odd:
      `prod_{(i,j) ∈ sameFiberPairs p d} (j^2 - i^2) ≡ ((p-1)/2)!^(d - 1) [MOD p]`. -/
theorem sameFiberPairs_prod_general {p d : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    (hd1 : d ≥ 1) (hd_dvd : d ∣ (p - 1) / 2) :
    (d % 2 = 0 →
      listProdInt ((sameFiberPairs p d).map (fun ij => (ij.2 : Int) ^ 2 - (ij.1 : Int) ^ 2)) ≡
        (-1 : Int) ^ (d / 2 - 1 + (p - 1) / 4) * (fact ((p - 1) / 2) : Int) [MOD p]) ∧
    (d % 2 = 1 →
      listProdInt ((sameFiberPairs p d).map (fun ij => (ij.2 : Int) ^ 2 - (ij.1 : Int) ^ 2)) ≡
        ((fact ((p - 1) / 2) : Int) ^ 2) ^ ((d - 1) / 2) [MOD p]) := by
  have hp_pos : p > 0 := by have := hp.1; omega
  have h2d_dvd : 2 * d ∣ p - 1 := by
    rcases hd_dvd with ⟨q, hq⟩
    have h2m : 2 * ((p - 1) / 2) = p - 1 := by omega
    exact ⟨q, by rw [← h2m, hq, ← Nat.mul_assoc]⟩
  rcases exists_order_of_dvd hp (2 * d) (by omega) h2d_dvd with ⟨zInt, hzInt_nd, hzInt_ord⟩
  -- Normalize z to Nat in [1, p - 1]
  let z : Nat := (zInt % (p : Int)).toNat
  have hz_cong : (z : Int) ≡ zInt [MOD p] := by
    have hnn : 0 ≤ zInt % (p : Int) := Int.emod_nonneg zInt (by omega)
    have hcast : (z : Int) = zInt % (p : Int) := Int.toNat_of_nonneg hnn
    rw [hcast]
    exact (cong_iff_emod_eq hp_pos _ _).mpr (by rw [Int.emod_emod])
  have hz_ord : HasOrder p (z : Int) (2 * d) := by
    refine ⟨hzInt_ord.1, cong_trans (cong_pow hz_cong (2 * d)) hzInt_ord.2.1, ?_⟩
    intro k hk1 hk2 hpow
    exact hzInt_ord.2.2 k hk1 hk2 (cong_trans (cong_pow (cong_symm hz_cong) k) hpow)
  have hz_nd : ¬ ((p : Int) ∣ (z : Int)) := by
    intro hdz
    rcases hz_cong with ⟨q, hq⟩
    rcases hdz with ⟨r, hr⟩
    exact hzInt_nd ⟨r - q, by rw [Int.mul_sub]; omega⟩
  -- z^d ≡ -1 [MOD p]
  have hzd : (z : Int) ^ d ≡ -1 [MOD p] := by
    have hsq : ((z : Int) ^ d) ^ 2 ≡ 1 [MOD p] := by
      rw [← Int.pow_mul, Nat.mul_comm]; exact hz_ord.2.1
    have hne1 : ¬ ((z : Int) ^ d ≡ 1 [MOD p]) := hz_ord.2.2 d (by omega) (by omega)
    let zd := (z ^ d) % p
    have hzd_cong : (zd : Int) ≡ (z : Int) ^ d [MOD p] := by
      have h := cong_natMod p (z ^ d); rw [Int.natCast_pow] at h; exact h
    have hzd_ne0 : zd ≠ 0 := by
      intro h0
      have : (0 : Int) ≡ (z : Int) ^ d [MOD p] := by simpa [h0] using hzd_cong
      have hdvd : (p : Int) ∣ (z : Int) ^ d := (cong_zero_iff_dvd _).mp (cong_symm this)
      exact prime_not_dvd_pow hp hz_nd d hdvd
    have hzd_lt : zd < p := Nat.mod_lt _ hp_pos
    have hsq' : (zd : Int) ^ 2 ≡ 1 [MOD p] := cong_trans (cong_pow hzd_cong 2) hsq
    rcases (sq_cong_one_iff hp (by omega) (by omega)).mp hsq' with h1 | hpm1
    · exfalso; rw [h1] at hzd_cong; exact hne1 (cong_symm hzd_cong)
    · have hneg : ((p - 1 : Nat) : Int) ≡ -1 [MOD p] := ⟨1, by omega⟩
      rw [hpm1] at hzd_cong
      exact cong_trans (cong_symm hzd_cong) hneg
  -- Define a_k = z^k % p for 1 ≤ k ≤ d - 1
  let ak := fun k => (z ^ k) % p
  have hak_bounds : ∀ k, 1 ≤ k → k < d → 2 ≤ ak k ∧ ak k ≤ p - 2 := by
    intro k hk1 hk2
    have hlt : ak k < p := Nat.mod_lt _ hp_pos
    have hcong : (ak k : Int) ≡ (z : Int) ^ k [MOD p] := by
      have h := cong_natMod p (z ^ k); rw [Int.natCast_pow] at h; exact h
    have hne0 : ak k ≠ 0 := by
      intro h0; rw [h0] at hcong
      exact prime_not_dvd_pow hp hz_nd k ((cong_zero_iff_dvd _).mp (cong_symm hcong))
    have hne1 : ak k ≠ 1 := by
      intro h1; rw [h1] at hcong
      exact hz_ord.2.2 k (by omega) (by omega) (cong_symm hcong)
    have hnepm1 : ak k ≠ p - 1 := by
      intro hpm1; rw [hpm1] at hcong
      have hneg : (z : Int) ^ k ≡ -1 [MOD p] := cong_trans (cong_symm hcong) ⟨1, by omega⟩
      have hsq : (z : Int) ^ (2 * k) ≡ 1 [MOD p] := by
        rw [Nat.mul_comm, Int.pow_mul]
        have := cong_pow hneg 2
        simpa [Int.pow_succ] using this
      by_cases h2k : 2 * k < 2 * d
      · exact hz_ord.2.2 (2 * k) (by omega) h2k hsq
      · omega
    omega
  -- Map for non-involution class k (1 ≤ k, 2*k < d): x ↦ (min x (bar(a_k x)), max x (bar(a_k x)))
  let classPairs := fun k => (halfRange p).map (fun x =>
    let y := halfBar p (ak k * x)
    (min x y, max x y))
  -- Map for involution class (when d is even, k = d/2):
  let involPairs := ((halfRange p).filter (fun x => decide (x < halfBar p (ak (d / 2) * x)))).map
    (fun x => (x, halfBar p (ak (d / 2) * x)))
  let nonInvolRange := (List.range ((d - 1) / 2)).map (· + 1)
  let allClassPairs := (nonInvolRange.map classPairs).flatten ++ (if d % 2 = 0 then involPairs else [])
  -- Helper: any pair (i, j) in classPairs k satisfies j^2 ≡ z^(±2k) * i^2 [MOD p]
  have hclass_mem_fiber : ∀ k, 1 ≤ k → 2 * k < d → ∀ ij ∈ classPairs k,
      ij ∈ sameFiberPairs p d ∧
      ((ij.2 : Int) ^ 2 ≡ (z : Int) ^ (2 * k) * (ij.1 : Int) ^ 2 [MOD p] ∨
       (ij.2 : Int) ^ 2 ≡ (z : Int) ^ (2 * (d - k)) * (ij.1 : Int) ^ 2 [MOD p]) := by
    intro k hk1 hk2 ij hij
    rw [List.mem_map] at hij
    rcases hij with ⟨x, hx, rfl⟩
    have hx_b := mem_halfRange.mp hx
    have hak_b := hak_bounds k hk1 (by omega)
    have hy_mem : halfBar p (ak k * x) ∈ halfRange p := by
      apply halfBar_mem_halfRange hp hodd
      intro h; rcases prime_dvd_mul_nat hp h with h1 | h2
      · exact prime_not_dvd_of_lt (by omega) (by omega) ((dvd_int_ofNat_iff p (ak k)).mpr h1)
      · exact prime_not_dvd_of_lt hx_b.1 (by omega) ((dvd_int_ofNat_iff p x).mpr h2)
    have hy_b := mem_halfRange.mp hy_mem
    let y := halfBar p (ak k * x)
    have hzk : (ak k : Int) ≡ (z : Int) ^ k [MOD p] := by
      have h := cong_natMod p (z ^ k); rw [Int.natCast_pow] at h; exact h
    have hy2 : (y : Int) ^ 2 ≡ (z : Int) ^ (2 * k) * (x : Int) ^ 2 [MOD p] := by
      have h1 := halfBar_sq_cong (p := p) (x := ak k * x) hp_pos
      rw [Int.natCast_mul, Int.mul_pow] at h1
      have h2 := cong_mul (cong_pow hzk 2) (cong_refl p ((x : Int) ^ 2))
      rw [← Int.pow_mul, Nat.mul_comm k 2] at h2
      exact cong_trans h1 h2
    have hy_ne : y ≠ x := by
      intro heq; rw [heq] at hy2
      have h1 : (1 : Int) * (x : Int) ^ 2 ≡ (z : Int) ^ (2 * k) * (x : Int) ^ 2 [MOD p] := by
        simpa using hy2
      have hx2_nd : ¬ ((p : Int) ∣ (x : Int) ^ 2) :=
        prime_not_dvd_pow hp (prime_not_dvd_of_lt hx_b.1 (by omega)) 2
      have h2 := cong_cancel_right hp hx2_nd h1
      exact hz_ord.2.2 (2 * k) (by omega) (by omega) (cong_symm h2)
    have hfib : x ^ (2 * d) % p = y ^ (2 * d) % p := by
      have h1 : (y : Int) ^ (2 * d) ≡ (x : Int) ^ (2 * d) [MOD p] := by
        have hp1 := cong_pow hy2 d
        rw [← Int.pow_mul, Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul] at hp1
        have hzk2d : (z : Int) ^ (2 * k * d) ≡ 1 [MOD p] := by
          rw [show 2 * k * d = (2 * d) * k by
            rw [Nat.mul_comm (2 * k) d, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc],
            Int.pow_mul]
          simpa [Int.one_pow] using cong_pow hz_ord.2.1 k
        have h2 := cong_trans hp1 (cong_mul hzk2d (cong_refl p _))
        simpa [Int.one_mul] using h2
      rw [← Int.natCast_pow, ← Int.natCast_pow, cong_nat_iff hp_pos] at h1
      exact h1.symm
    have hmem_sf : (min x y, max x y) ∈ sameFiberPairs p d := by
      unfold sameFiberPairs; rw [List.mem_filter, mem_orderedPairs_halfRange]
      by_cases hlt : x < y
      · rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
        exact ⟨⟨hx_b.1, hlt, hy_b.2⟩, decide_eq_true hfib⟩
      · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
        exact ⟨⟨hy_b.1, by omega, hx_b.2⟩, decide_eq_true hfib.symm⟩
    refine ⟨hmem_sf, ?_⟩
    dsimp only
    by_cases hlt : x < y
    · rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
      exact Or.inl hy2
    · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
      right
      -- y^2 ≡ z^(2k) * x^2 → x^2 ≡ z^(2(d-k)) * y^2
      have hmul := cong_mul (cong_refl p ((z : Int) ^ (2 * (d - k)))) hy2
      rw [← Int.mul_assoc, ← Int.pow_add,
          show 2 * (d - k) + 2 * k = 2 * d by omega] at hmul
      have h1 := cong_trans hmul (cong_mul hz_ord.2.1 (cong_refl p _))
      simpa [Int.one_mul] using cong_symm h1
  -- Same for involution pairs (when d % 2 = 0)
  have hinvol_mem_fiber : d % 2 = 0 → ∀ ij ∈ involPairs,
      ij ∈ sameFiberPairs p d ∧
      (ij.2 : Int) ^ 2 ≡ (z : Int) ^ (2 * (d / 2)) * (ij.1 : Int) ^ 2 [MOD p] := by
    intro hdeven ij hij
    rw [List.mem_map] at hij
    rcases hij with ⟨x, hx, rfl⟩
    rw [List.mem_filter] at hx
    have hx_b := mem_halfRange.mp hx.1
    have hlt : x < halfBar p (ak (d / 2) * x) := by simpa using hx.2
    have hak_b := hak_bounds (d / 2) (by omega) (by omega)
    have hy_mem : halfBar p (ak (d / 2) * x) ∈ halfRange p := by
      apply halfBar_mem_halfRange hp hodd
      intro h; rcases prime_dvd_mul_nat hp h with h1 | h2
      · exact prime_not_dvd_of_lt (by omega) (by omega) ((dvd_int_ofNat_iff p (ak (d / 2))).mpr h1)
      · exact prime_not_dvd_of_lt hx_b.1 (by omega) ((dvd_int_ofNat_iff p x).mpr h2)
    have hy_b := mem_halfRange.mp hy_mem
    let y := halfBar p (ak (d / 2) * x)
    have hzk : (ak (d / 2) : Int) ≡ (z : Int) ^ (d / 2) [MOD p] := by
      have h := cong_natMod p (z ^ (d / 2)); rw [Int.natCast_pow] at h; exact h
    have hy2 : (y : Int) ^ 2 ≡ (z : Int) ^ (2 * (d / 2)) * (x : Int) ^ 2 [MOD p] := by
      have h1 := halfBar_sq_cong (p := p) (x := ak (d / 2) * x) hp_pos
      rw [Int.natCast_mul, Int.mul_pow] at h1
      have h2 := cong_mul (cong_pow hzk 2) (cong_refl p ((x : Int) ^ 2))
      rw [← Int.pow_mul, Nat.mul_comm (d / 2) 2] at h2
      exact cong_trans h1 h2
    have hfib : x ^ (2 * d) % p = y ^ (2 * d) % p := by
      have h1 : (y : Int) ^ (2 * d) ≡ (x : Int) ^ (2 * d) [MOD p] := by
        have hp1 := cong_pow hy2 d
        rw [← Int.pow_mul, Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul] at hp1
        have hzk2d : (z : Int) ^ (2 * (d / 2) * d) ≡ 1 [MOD p] := by
          rw [show 2 * (d / 2) * d = (2 * d) * (d / 2) by
            rw [Nat.mul_comm (2 * (d / 2)) d, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc],
            Int.pow_mul]
          simpa [Int.one_pow] using cong_pow hz_ord.2.1 (d / 2)
        have h2 := cong_trans hp1 (cong_mul hzk2d (cong_refl p _))
        simpa [Int.one_mul] using h2
      rw [← Int.natCast_pow, ← Int.natCast_pow, cong_nat_iff hp_pos] at h1
      exact h1.symm
    refine ⟨?_, hy2⟩
    unfold sameFiberPairs; rw [List.mem_filter, mem_orderedPairs_halfRange]
    exact ⟨⟨hx_b.1, hlt, hy_b.2⟩, decide_eq_true hfib⟩
  -- Uniqueness of ratio exponent mod d
  have hratio_uniq : ∀ (i j : Nat) (e1 e2 : Nat),
      i ∈ halfRange p → e1 < d → e2 < d →
      (j : Int) ^ 2 ≡ (z : Int) ^ (2 * e1) * (i : Int) ^ 2 [MOD p] →
      (j : Int) ^ 2 ≡ (z : Int) ^ (2 * e2) * (i : Int) ^ 2 [MOD p] →
      e1 = e2 := by
    intro i j e1 e2 hi he1 he2 h1 h2
    have hi_b := mem_halfRange.mp hi
    have hi2_nd : ¬ ((p : Int) ∣ (i : Int) ^ 2) :=
      prime_not_dvd_pow hp (prime_not_dvd_of_lt hi_b.1 (by omega)) 2
    have hc := cong_cancel_right hp hi2_nd (cong_trans (cong_symm h1) h2)
    by_cases hle : e1 ≤ e2
    · have hpow : (z : Int) ^ (2 * e2) = (z : Int) ^ (2 * e1) * (z : Int) ^ (2 * (e2 - e1)) := by
        rw [← Int.pow_add]; congr 1; omega
      rw [hpow] at hc
      have h3 := cong_cancel_left hp (prime_not_dvd_pow hp hz_nd (2 * e1))
        (show (z : Int) ^ (2 * e1) * (z : Int) ^ (2 * (e2 - e1)) ≡ (z : Int) ^ (2 * e1) * 1 [MOD p] by
          rw [Int.mul_one]; exact cong_symm hc)
      have hdvd := order_dvd_of_pow_cong_one hz_ord h3
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ q' => have : 2 * d * (q' + 1) ≥ 2 * d := Nat.le_mul_of_pos_right _ (Nat.succ_pos _); omega
    · have hpow : (z : Int) ^ (2 * e1) = (z : Int) ^ (2 * e2) * (z : Int) ^ (2 * (e1 - e2)) := by
        rw [← Int.pow_add]; congr 1; omega
      rw [hpow] at hc
      have h3 := cong_cancel_left hp (prime_not_dvd_pow hp hz_nd (2 * e2))
        (show (z : Int) ^ (2 * e2) * (z : Int) ^ (2 * (e1 - e2)) ≡ (z : Int) ^ (2 * e2) * 1 [MOD p] by
          rw [Int.mul_one]; exact hc)
      have hdvd := order_dvd_of_pow_cong_one hz_ord h3
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ q' => have : 2 * d * (q' + 1) ≥ 2 * d := Nat.le_mul_of_pos_right _ (Nat.succ_pos _); omega
  -- Nodup of classPairs k
  have hclass_nodup : ∀ k, 1 ≤ k → 2 * k < d → (classPairs k).Nodup := by
    intro k hk1 hk2
    apply nodup_map_of_injOn (nodup_halfRange p)
    intro x1 hx1 x2 hx2 heq
    let y1 := halfBar p (ak k * x1)
    let y2 := halfBar p (ak k * x2)
    have hmin : min x1 y1 = min x2 y2 := (Prod.mk.inj heq).1
    have hmax : max x1 y1 = max x2 y2 := (Prod.mk.inj heq).2
    by_cases h12 : x1 = x2
    · exact h12
    · exfalso
      -- Then x2 = y1 and x1 = y2!
      have hx2_eq : x2 = y1 ∧ x1 = y2 := by omega
      have h2 := halfBar_mul_assoc (p := p) (a := ak k) (b := ak k) (x := x1) hp hodd
      have hy2_eq : halfBar p (ak k * y1) = x1 := by rw [← hx2_eq.1]; exact hx2_eq.2.symm
      rw [hy2_eq] at h2
      have hsq : (x1 : Int) ^ 2 ≡ (z : Int) ^ (4 * k) * (x1 : Int) ^ 2 [MOD p] := by
        have hb := halfBar_sq_cong (p := p) (x := ak k * ak k * x1) hp_pos
        rw [h2.symm] at hb
        have hzk : (ak k : Int) ≡ (z : Int) ^ k [MOD p] := by
          have h := cong_natMod p (z ^ k); rw [Int.natCast_pow] at h; exact h
        have hpow : ((ak k * ak k * x1 : Nat) : Int) ^ 2 ≡ (z : Int) ^ (4 * k) * (x1 : Int) ^ 2 [MOD p] := by
          rw [Int.natCast_mul, Int.natCast_mul, Int.mul_pow, Int.mul_pow]
          have h4 := cong_pow hzk 4
          rw [← Int.pow_mul, Nat.mul_comm k 4] at h4
          have h4' : ((ak k : Int) ^ 2 * (ak k : Int) ^ 2) = (ak k : Int) ^ 4 := by
            rw [← Int.pow_add]
          rw [h4']
          exact cong_mul h4 (cong_refl p _)
        exact cong_trans hb hpow
      have hx1_b := mem_halfRange.mp hx1
      have hx1_nd : ¬ ((p : Int) ∣ (x1 : Int) ^ 2) :=
        prime_not_dvd_pow hp (prime_not_dvd_of_lt hx1_b.1 (by omega)) 2
      have h1 := cong_cancel_right hp hx1_nd
        (show 1 * (x1 : Int) ^ 2 ≡ (z : Int) ^ (4 * k) * (x1 : Int) ^ 2 [MOD p] by
          rw [Int.one_mul]; exact hsq)
      have hdvd := order_dvd_of_pow_cong_one hz_ord (cong_symm h1)
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ q' => have : 2 * d * (q' + 1) ≥ 2 * d := Nat.le_mul_of_pos_right _ (Nat.succ_pos _); omega
  -- Prove allClassPairs.Perm (sameFiberPairs p d)
  have hperm_all : allClassPairs.Perm (sameFiberPairs p d) := by
    apply perm_of_nodup_mem_iff
    · -- Nodup of allClassPairs
      have hflat_nodup : ∀ (ks : List Nat), ks.Nodup → (∀ k ∈ ks, 1 ≤ k ∧ 2 * k < d) →
          (ks.map classPairs).flatten.Nodup := by
        intro ks hks_nd hks_b
        induction ks with
        | nil => simp
        | cons k rest ih =>
          rw [List.nodup_cons] at hks_nd
          simp only [List.map_cons, List.flatten_cons, List.nodup_append]
          refine ⟨hclass_nodup k (hks_b k (by simp)).1 (hks_b k (by simp)).2,
                  ih hks_nd.2 (fun r hr => hks_b r (by simp [hr])), ?_⟩
          intro ij hij1 ij' hij2 heq
          subst heq
          rw [List.mem_flatten] at hij2
          rcases hij2 with ⟨L, hL, hijL⟩
          rw [List.mem_map] at hL
          rcases hL with ⟨k', hk', rfl⟩
          have hk_b := hks_b k (by simp)
          have hk'_b := hks_b k' (by simp [hk'])
          have h1 := hclass_mem_fiber k hk_b.1 hk_b.2 ij hij1
          have h2 := hclass_mem_fiber k' hk'_b.1 hk'_b.2 ij hijL
          have hi_mem : ij.1 ∈ halfRange p := by
            have := (List.mem_filter.mp h1.1).1
            exact (mem_orderedPairs_of_mem this).1
          rcases h1.2 with ha | ha <;> rcases h2.2 with hb | hb
          · have := hratio_uniq ij.1 ij.2 k k' hi_mem (by omega) (by omega) ha hb
            subst this; exact hks_nd.1 hk'
          · have := hratio_uniq ij.1 ij.2 k (d - k') hi_mem (by omega) (by omega) ha hb
            omega
          · have := hratio_uniq ij.1 ij.2 (d - k) k' hi_mem (by omega) (by omega) ha hb
            omega
          · have := hratio_uniq ij.1 ij.2 (d - k) (d - k') hi_mem (by omega) (by omega) ha hb
            have : k = k' := by omega
            subst this; exact hks_nd.1 hk'
      dsimp [allClassPairs]
      rw [List.nodup_append]
      refine ⟨hflat_nodup nonInvolRange (nodup_range_map_succ _) (fun k hk => by
        rw [mem_range_map_succ] at hk; omega), ?_, ?_⟩
      · split
        · apply nodup_map_of_injOn ((nodup_halfRange p).filter _)
          intro x1 _ x2 _ heq; exact (Prod.mk.inj heq).1
        · exact List.nodup_nil
      · intro ij hij1 ij' hij2 heq
        subst heq
        split at hij2
        · rename_i hdeven
          rw [List.mem_flatten] at hij1
          rcases hij1 with ⟨L, hL, hijL⟩
          rw [List.mem_map] at hL
          rcases hL with ⟨k, hk, rfl⟩
          rw [mem_range_map_succ] at hk
          have h1 := hclass_mem_fiber k (by omega) (by omega) ij hijL
          have h2 := hinvol_mem_fiber hdeven ij hij2
          have hi_mem : ij.1 ∈ halfRange p := (mem_orderedPairs_of_mem (List.mem_filter.mp h1.1).1).1
          rcases h1.2 with ha | ha
          · have := hratio_uniq ij.1 ij.2 k (d / 2) hi_mem (by omega) (by omega) ha h2.2
            omega
          · have := hratio_uniq ij.1 ij.2 (d - k) (d / 2) hi_mem (by omega) (by omega) ha h2.2
            omega
        · simp at hij2
    · exact (nodup_orderedPairs (nodup_halfRange p)).filter _
    · -- Membership equivalence
      intro ij
      constructor
      · intro hij
        dsimp [allClassPairs] at hij
        rw [List.mem_append] at hij
        rcases hij with h1 | h2
        · rw [List.mem_flatten] at h1
          rcases h1 with ⟨L, hL, hijL⟩
          rw [List.mem_map] at hL
          rcases hL with ⟨k, hk, rfl⟩
          rw [mem_range_map_succ] at hk
          exact (hclass_mem_fiber k (by omega) (by omega) ij hijL).1
        · split at h2
          · rename_i hdeven; exact (hinvol_mem_fiber hdeven ij h2).1
          · simp at h2
      · intro hij
        rcases ij with ⟨i, j⟩
        unfold sameFiberPairs at hij
        rw [List.mem_filter, mem_orderedPairs_halfRange] at hij
        rcases hij with ⟨⟨hi1, hij_lt, hj2⟩, hfib⟩
        have hfib' : i ^ (2 * d) % p = j ^ (2 * d) % p := by simpa using hfib
        have hi_nz : i ∈ nzRange p := mem_nzRange.mpr ⟨hi1, by omega⟩
        have hj_nz : j ∈ nzRange p := mem_nzRange.mpr ⟨by omega, by omega⟩
        -- Let w = (j * invMod p i)^2 % p ∈ nzRange p; then w^d ≡ 1 [MOD p]
        let inv_i := invMod p i
        let w := (j * inv_i * (j * inv_i)) % p
        have hinv_cong := invMod_mul_cong_one hp hi_nz
        have hinv_mem := invMod_mem_nzRange hp hi_nz
        have hinv_b := mem_nzRange.mp hinv_mem
        have hw_cong : (w : Int) * (i : Int) ^ 2 ≡ (j : Int) ^ 2 [MOD p] := by
          have h1 : (w : Int) ≡ ((j * inv_i * (j * inv_i) : Nat) : Int) [MOD p] :=
            cong_natMod p (j * inv_i * (j * inv_i))
          have h2 : (w : Int) * (i : Int) ^ 2 ≡ ((j : Int) * (inv_i : Int)) ^ 2 * (i : Int) ^ 2 [MOD p] := by
            have := cong_mul h1 (cong_refl p ((i : Int) ^ 2))
            simpa [Int.natCast_mul, Int.pow_succ] using this
          have h3 : ((j : Int) * (inv_i : Int)) ^ 2 * (i : Int) ^ 2 =
                    (j : Int) ^ 2 * ((i : Int) * (inv_i : Int)) ^ 2 := by
            rw [Int.mul_pow, Int.mul_assoc, ← Int.mul_pow, Int.mul_comm (inv_i : Int) (i : Int)]
          rw [h3] at h2
          have h4 := cong_mul (cong_refl p ((j : Int) ^ 2)) (cong_pow hinv_cong 2)
          simpa [Int.one_pow, Int.mul_one] using cong_trans h2 h4
        have hw_pow : (w : Int) ^ d ≡ 1 [MOD p] := by
          have h1 := cong_pow hw_cong d
          rw [Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul] at h1
          have h2 : (j : Int) ^ (2 * d) ≡ (i : Int) ^ (2 * d) [MOD p] := by
            rw [← Int.natCast_pow, ← Int.natCast_pow, cong_nat_iff hp_pos]; exact hfib'.symm
          have h3 := cong_trans h1 h2
          have hi2d_nd : ¬ ((p : Int) ∣ (i : Int) ^ (2 * d)) :=
            prime_not_dvd_pow hp (prime_not_dvd_of_lt hi1 (by omega)) (2 * d)
          exact cong_cancel_right hp hi2d_nd
            (show (w : Int) ^ d * (i : Int) ^ (2 * d) ≡ 1 * (i : Int) ^ (2 * d) [MOD p] by
              rw [Int.one_mul]; exact h3)
        have hw_ne0 : w ≠ 0 := by
          intro h0; rw [h0] at hw_cong
          have : (j : Int) ^ 2 ≡ 0 [MOD p] := by simpa using cong_symm hw_cong
          exact prime_not_dvd_pow hp (prime_not_dvd_of_lt (by omega) (by omega)) 2
            ((cong_zero_iff_dvd _).mp this)
        have hw_nz : w ∈ nzRange p := mem_nzRange.mpr ⟨by omega, by have := Nat.mod_lt (j * inv_i * (j * inv_i)) hp_pos; omega⟩
        rcases pow_eq_one_exists_exp hp hd1 hz_ord hw_nz hw_pow with ⟨k, hk_lt, hwk⟩
        have hj2_cong : (j : Int) ^ 2 ≡ (z : Int) ^ (2 * k) * (i : Int) ^ 2 [MOD p] :=
          cong_trans (cong_symm hw_cong) (cong_mul hwk (cong_refl p _))
        have hk_pos : k ≥ 1 := by
          by_cases hk0 : k ≥ 1
          · exact hk0
          · exfalso
            have hkeq : k = 0 := by omega
            subst hkeq
            have hj2' : (j : Int) ^ 2 ≡ (i : Int) ^ 2 [MOD p] := by simpa using hj2_cong
            have hbar := (halfBar_eq_iff hp hodd).mpr (by
              have hdiff : ((j : Int) - (i : Int)) * ((j : Int) + (i : Int)) ≡ 0 [MOD p] := by
                have hfac : ((j : Int) - (i : Int)) * ((j : Int) + (i : Int)) = (j : Int) ^ 2 - (i : Int) ^ 2 := by
                  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.sub_mul, Int.mul_add]
                  rw [Int.mul_comm (i : Int) (j : Int)]; omega
                rw [hfac]; have hsub := cong_sub hj2' (cong_refl p ((i : Int) ^ 2))
                have h0 : (i : Int) ^ 2 - (i : Int) ^ 2 = 0 := by omega
                rw [h0] at hsub; exact hsub
              rw [cong_zero_iff_dvd] at hdiff
              rcases prime_dvd_mul_int hp hdiff with h1 | h2
              · left; exact h1
              · right; unfold Cong; have h0 : (j : Int) - -(i : Int) = (j : Int) + (i : Int) := by omega
                rw [h0]; exact h2)
            rw [halfBar_of_mem_halfRange (mem_halfRange.mpr ⟨by omega, hj2⟩),
                halfBar_of_mem_halfRange (mem_halfRange.mpr ⟨hi1, by omega⟩)] at hbar
            omega
        -- Thus j = halfBar p (ak k * i)
        have hj_eq : j = halfBar p (ak k * i) := by
          have hj_bar : j = halfBar p j := (halfBar_of_mem_halfRange (mem_halfRange.mpr ⟨by omega, hj2⟩)).symm
          rw [hj_bar]
          apply halfBar_cong_eq hp hodd
          have hzk : (ak k : Int) ≡ (z : Int) ^ k [MOD p] := by
            have h := cong_natMod p (z ^ k); rw [Int.natCast_pow] at h; exact h
          have hsq_eq : (j : Int) ^ 2 ≡ ((ak k * i : Nat) : Int) ^ 2 [MOD p] := by
            rw [Int.natCast_mul, Int.mul_pow]
            have h1 := cong_mul (cong_pow hzk 2) (cong_refl p ((i : Int) ^ 2))
            rw [← Int.pow_mul, Nat.mul_comm k 2] at h1
            exact cong_trans hj2_cong (cong_symm h1)
          have hdiff : ((j : Int) - ((ak k * i : Nat) : Int)) * ((j : Int) + ((ak k * i : Nat) : Int)) ≡ 0 [MOD p] := by
            have hfac : ((j : Int) - ((ak k * i : Nat) : Int)) * ((j : Int) + ((ak k * i : Nat) : Int)) =
                (j : Int) ^ 2 - ((ak k * i : Nat) : Int) ^ 2 := by
              simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.sub_mul, Int.mul_add]
              rw [Int.mul_comm ((ak k * i : Nat) : Int) (j : Int)]; omega
            rw [hfac]; have hsub := cong_sub hsq_eq (cong_refl p (((ak k * i : Nat) : Int) ^ 2))
            have h0 : ((ak k * i : Nat) : Int) ^ 2 - ((ak k * i : Nat) : Int) ^ 2 = 0 := by omega
            rw [h0] at hsub; exact hsub
          rw [cong_zero_iff_dvd] at hdiff
          rcases prime_dvd_mul_int hp hdiff with h1 | h2
          · left; exact h1
          · right; unfold Cong; have h0 : (j : Int) - -((ak k * i : Nat) : Int) = (j : Int) + ((ak k * i : Nat) : Int) := by omega
            rw [h0]; exact h2
        dsimp [allClassPairs]
        rw [List.mem_append]
        by_cases h2k_lt : 2 * k < d
        · left
          rw [List.mem_flatten]
          refine ⟨classPairs k, List.mem_map.mpr ⟨k, (mem_range_map_succ _ _).mpr ⟨hk_pos, by omega⟩, rfl⟩, ?_⟩
          rw [List.mem_map]
          refine ⟨i, mem_halfRange.mpr ⟨hi1, by omega⟩, ?_⟩
          dsimp only; rw [← hj_eq, Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
        · by_cases h2k_gt : 2 * k > d
          · left
            let k' := d - k
            rw [List.mem_flatten]
            refine ⟨classPairs k', List.mem_map.mpr ⟨k', (mem_range_map_succ _ _).mpr ⟨by omega, by omega⟩, rfl⟩, ?_⟩
            rw [List.mem_map]
            refine ⟨j, mem_halfRange.mpr ⟨by omega, hj2⟩, ?_⟩
            -- Need halfBar p (ak k' * j) = i
            have hi_eq : halfBar p (ak k' * j) = i := by
              rw [hj_eq, halfBar_mul_assoc hp hodd]
              have h1 : halfBar p (ak k' * ak k * i) = halfBar p i := by
                apply halfBar_cong_eq hp hodd; right
                have hzk' : (ak k' : Int) ≡ (z : Int) ^ k' [MOD p] := by
                  have h := cong_natMod p (z ^ k'); rw [Int.natCast_pow] at h; exact h
                have hzk : (ak k : Int) ≡ (z : Int) ^ k [MOD p] := by
                  have h := cong_natMod p (z ^ k); rw [Int.natCast_pow] at h; exact h
                have hm := cong_mul (cong_mul hzk' hzk) (cong_refl p (i : Int))
                rw [← Int.pow_add, show k' + k = d by omega] at hm
                have hm2 := cong_trans hm (cong_mul hzd (cong_refl p (i : Int)))
                simpa [Int.natCast_mul] using hm2
              rw [h1, halfBar_of_mem_halfRange (mem_halfRange.mpr ⟨hi1, by omega⟩)]
            dsimp only; rw [hi_eq, Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
          · right
            have hdeven : d % 2 = 0 := by omega
            have hkeq : k = d / 2 := by omega
            subst hkeq
            simp only [hdeven, ↓reduceIte]
            rw [List.mem_map]
            refine ⟨i, List.mem_filter.mpr ⟨mem_halfRange.mpr ⟨hi1, by omega⟩, decide_eq_true (by rw [← hj_eq]; exact hij_lt)⟩, ?_⟩
            rw [← hj_eq]
  -- Compute product via hperm_all!
  let val := fun ij : Nat × Nat => (ij.2 : Int) ^ 2 - (ij.1 : Int) ^ 2
  have hprod_eq : listProdInt ((sameFiberPairs p d).map val) =
      listProdInt (allClassPairs.map val) :=
    (listProdInt_perm (hperm_all.map val)).symm
  rw [hprod_eq]
  dsimp [allClassPairs]
  rw [List.map_append, listProdInt_append]
  -- Compute product of non-involution classes: each contributes (m!)^2
  have hnon_invol :
      listProdInt ((nonInvolRange.map classPairs).flatten.map val) ≡
        ((fact ((p - 1) / 2) : Int) ^ 2) ^ ((d - 1) / 2) [MOD p] := by
    have hgen : ∀ (ks : List Nat), (∀ k ∈ ks, 1 ≤ k ∧ 2 * k < d) →
        listProdInt ((ks.map classPairs).flatten.map val) ≡
          ((fact ((p - 1) / 2) : Int) ^ 2) ^ ks.length [MOD p] := by
      intro ks hks
      induction ks with
      | nil => simp; exact cong_refl p 1
      | cons k rest ih =>
        simp only [List.map_cons, List.flatten_cons, List.map_append, listProdInt_append,
                   List.length_cons, Int.pow_succ]
        have hk_b := hks k (by simp)
        have hak_b := hak_bounds k hk_b.1 (by omega)
        have h1 := non_invol_ratio_class_prod hp hodd hak_b.1 hak_b.2
        have h1' : listProdInt ((classPairs k).map val) ≡ (fact ((p - 1) / 2) : Int) ^ 2 [MOD p] := by
          dsimp [classPairs, val]; rw [List.map_map]; exact h1
        have h2 := ih (fun r hr => hks r (by simp [hr]))
        have hm := cong_mul h1' h2
        rw [Int.mul_comm ((fact ((p - 1) / 2) : Int) ^ 2)] at hm
        exact hm
    have h := hgen nonInvolRange (fun k hk => by rw [mem_range_map_succ] at hk; omega)
    have hlen : nonInvolRange.length = (d - 1) / 2 := by simp [nonInvolRange]
    rw [hlen] at h; exact h
  constructor
  · intro hdeven
    simp only [hdeven, ↓reduceIte]
    have hp4 : p % 4 = 1 := by
      rcases hd_dvd with ⟨q, hq⟩
      have hd2 : d = 2 * (d / 2) := by omega
      rw [hd2, Nat.mul_assoc] at hq
      omega
    have hak_b := hak_bounds (d / 2) (by omega) (by omega)
    have ha_sq : (ak (d / 2) : Int) ^ 2 ≡ -1 [MOD p] := by
      have hzk : (ak (d / 2) : Int) ≡ (z : Int) ^ (d / 2) [MOD p] := by
        have h := cong_natMod p (z ^ (d / 2)); rw [Int.natCast_pow] at h; exact h
      have h1 := cong_pow hzk 2
      rw [← Int.pow_mul, show (d / 2) * 2 = d by omega] at h1
      exact cong_trans h1 hzd
    have hinvol := invol_ratio_class_prod hp hp4 (by omega) (by omega) ha_sq
    have hinvol' : listProdInt (involPairs.map val) ≡
        (-1 : Int) ^ ((p - 1) / 4) * (fact ((p - 1) / 2) : Int) [MOD p] := by
      dsimp [involPairs, val]; rw [List.map_map]; exact hinvol
    have hmf_sq := half_fact_sq_mod4_eq1 hp hp4
    have hnon_invol' : listProdInt ((nonInvolRange.map classPairs).flatten.map val) ≡
        (-1 : Int) ^ (d / 2 - 1) [MOD p] := by
      have h1 := cong_pow hmf_sq ((d - 1) / 2)
      have heq : (d - 1) / 2 = d / 2 - 1 := by omega
      rw [heq] at h1
      exact cong_trans hnon_invol (by rw [heq]; exact h1)
    have hcomb := cong_mul hnon_invol' hinvol'
    rw [← Int.mul_assoc, ← Int.pow_add] at hcomb
    exact hcomb
  · intro hdodd
    have hne : ¬ (d % 2 = 0) := by omega
    simp only [hne, ↓reduceIte]
    simpa [Int.mul_one] using hnon_invol

/-- Corollary 1: For `p ≡ 1 (mod 4)` and any even divisor `d ∣ (p - 1) / 2` (`d ≥ 2`),
    the intra-fiber difference-of-squares product is
    `(-1)^(d / 2 - 1 + (p - 1) / 4) * ((p - 1) / 2)! [MOD p]`. -/
theorem intra_fiber_prod_mod4_eq1 {p d : Nat} (hp : IsPrime p) (hp4 : p % 4 = 1)
    (hd1 : d ≥ 2) (hdeven : d % 2 = 0) (hd_dvd : d ∣ (p - 1) / 2) :
    listProdInt ((sameFiberPairs p d).map (fun ij => (ij.2 : Int) ^ 2 - (ij.1 : Int) ^ 2)) ≡
      (-1 : Int) ^ (d / 2 - 1 + (p - 1) / 4) * (fact ((p - 1) / 2) : Int) [MOD p] :=
  (sameFiberPairs_prod_general hp (by omega) (by omega) hd_dvd).1 hdeven

/-- Helper: `sameFiberPairs p ((p - 1) / 2) = orderedPairs (halfRange p)`. -/
theorem sameFiberPairs_full {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    sameFiberPairs p ((p - 1) / 2) = orderedPairs (halfRange p) := by
  unfold sameFiberPairs
  rw [List.filter_eq_self]
  intro ij hij
  rcases ij with ⟨i, j⟩
  rw [mem_orderedPairs_halfRange] at hij
  have h2m : 2 * ((p - 1) / 2) = p - 1 := by omega
  rw [h2m]
  have hp_gt : p ≥ 3 := by have := hp.1; omega
  have hi_flt := fermat_little hp (prime_not_dvd_of_lt hij.1 (by omega))
  have hj_flt := fermat_little hp (prime_not_dvd_of_lt (p := p) (x := j) (by omega) (by omega))
  rw [← Int.natCast_pow, cong_nat_one_iff hp.1] at hi_flt hj_flt
  exact decide_eq_true (hi_flt.trans hj_flt.symm)

/-- Corollary 2: For `p ≡ 1 (mod 4)`, the full difference-of-squares product over
    all `1 ≤ i < j ≤ (p - 1) / 2` is congruent to `-((p - 1) / 2)! [MOD p]`. -/
theorem full_diff_sq_prod_mod4_eq1 {p : Nat} (hp : IsPrime p) (hp4 : p % 4 = 1) :
    listProdInt ((orderedPairs (halfRange p)).map (fun ij => (ij.2 : Int) ^ 2 - (ij.1 : Int) ^ 2)) ≡
      -(fact ((p - 1) / 2) : Int) [MOD p] := by
  have hp5 : p ≥ 5 := by have := hp.1; omega
  rw [← sameFiberPairs_full hp (by omega)]
  have h := intra_fiber_prod_mod4_eq1 hp hp4 (d := (p - 1) / 2) (by omega) (by omega) (Nat.dvd_refl _)
  have hexp : (p - 1) / 2 / 2 - 1 + (p - 1) / 4 = 2 * ((p - 1) / 4 - 1) + 1 := by omega
  rw [hexp, neg_one_pow_two_mul_add_one] at h
  simpa using h

/-- Corollary 3: For `p ≡ 3 (mod 8)`, the full difference-of-squares product over
    all `1 ≤ i < j ≤ (p - 1) / 2` is congruent to `+1 [MOD p]`. -/
theorem full_diff_sq_prod_mod8_eq3 {p : Nat} (hp : IsPrime p) (hp8 : p % 8 = 3) :
    listProdInt ((orderedPairs (halfRange p)).map (fun ij => (ij.2 : Int) ^ 2 - (ij.1 : Int) ^ 2)) ≡
      1 [MOD p] := by
  have hp3 : p ≥ 3 := by have := hp.1; omega
  rw [← sameFiberPairs_full hp (by omega)]
  have h := (sameFiberPairs_prod_general hp (by omega) (d := (p - 1) / 2) (by omega) (Nat.dvd_refl _)).2 (by omega)
  have hmf := half_fact_sq hp (by omega)
  have heven : (p - 1) / 2 + 1 = 2 * ((p + 1) / 4) := by omega
  rw [heven, neg_one_pow_two_mul] at hmf
  have hpow := cong_pow hmf (((p - 1) / 2 - 1) / 2)
  simpa [Int.one_pow] using cong_trans h hpow

end A309012
