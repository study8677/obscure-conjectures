import A309012.HalfRangeDiff
import A309012.Chebyshev

/-!
# Case `p ≡ 3 (mod 8)` for OEIS A309012

Complete, elementary, self-contained proof of Zhi-Wei Sun's parity conjecture for
16th-power residue inversions when `p` is prime and `p ≡ 3 (mod 8)`:
  `N16 p % 2 = ((p - 3) / 8) % 2`.
-/

namespace A309012

/-! ### Section 1: Generalized Inversion Count, Composition, Conjugation, and `N16 → N2` -/

/-- Inversion count of `f : Nat → Nat` on a list `L : List Nat`. -/
def invCountFn (L : List Nat) (f : Nat → Nat) : Nat :=
  ((orderedPairs L).filter (fun ij => decide (f ij.1 > f ij.2))).length

/-- Symmetric (unordered) inversion indicator of `g : Nat → Nat` on a pair `(a, b)`. -/
def isUnordInv (g : Nat → Nat) (ab : Nat × Nat) : Bool :=
  decide ((ab.1 < ab.2 ∧ g ab.1 > g ab.2) ∨ (ab.2 < ab.1 ∧ g ab.2 > g ab.1))

theorem isUnordInv_symm (g : Nat → Nat) (a b : Nat) :
    isUnordInv g (a, b) = isUnordInv g (b, a) := by
  unfold isUnordInv
  by_cases h1 : (a < b ∧ g a > g b) ∨ (b < a ∧ g b > g a)
  · have h2 : (b < a ∧ g b > g a) ∨ (a < b ∧ g a > g b) := h1.symm
    simp [h1, h2]
  · have h2 : ¬ ((b < a ∧ g b > g a) ∨ (a < b ∧ g a > g b)) := fun h => h1 h.symm
    simp [h1, h2]

/-- Unordered inversion count of `g` on `L`: invariant under permutations of `L`. -/
def invUnord (L : List Nat) (g : Nat → Nat) : Nat :=
  ((orderedPairs L).filter (isUnordInv g)).length

theorem mem_orderedPairs_of_pairwise {α : Type} {R : α → α → Prop} {L : List α}
    (hpw : L.Pairwise R) {ab : α × α} (h : ab ∈ orderedPairs L) : R ab.1 ab.2 := by
  induction L with
  | nil => simp [orderedPairs] at h
  | cons x xs ih =>
    rcases mem_orderedPairs_cons.mp h with ⟨heq, hmem⟩ | hrest
    · rw [heq]; exact (List.pairwise_cons.mp hpw).1 ab.2 hmem
    · exact ih (List.pairwise_cons.mp hpw).2 hrest

theorem orderedPairs_map {α β : Type} (L : List α) (f : α → β) :
    orderedPairs (L.map f) = (orderedPairs L).map (fun ab => (f ab.1, f ab.2)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, orderedPairs, List.map_append, List.map_map, ih]
    congr 1

theorem filter_xor_parity {α : Type} (L : List α) (p q : α → Bool) :
    (L.filter (fun x => xor (p x) (q x))).length % 2 =
      ((L.filter p).length + (L.filter q).length) % 2 := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp <;> omega

theorem invUnord_perm {L1 L2 : List Nat} (h : L1.Perm L2) (g : Nat → Nat) :
    invUnord L1 g = invUnord L2 g := by
  induction h with
  | nil => rfl
  | @cons x l1 l2 hl ih =>
    unfold invUnord at ih ⊢
    simp only [orderedPairs, List.filter_append, List.length_append, ih]
    congr 1
    have hperm : ((l1.map (fun y => (x, y))).filter (isUnordInv g)).Perm
        ((l2.map (fun y => (x, y))).filter (isUnordInv g)) :=
      (hl.map _).filter _
    exact hperm.length_eq
  | @swap x y l =>
    unfold invUnord
    simp only [orderedPairs, List.map_cons, List.cons_append, List.filter_cons,
               List.filter_append, isUnordInv_symm g y x]
    cases isUnordInv g (x, y) <;> simp <;> omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem invUnord_eq_invCountFn {L : List Nat} (hsorted : L.Pairwise (· < ·)) (g : Nat → Nat) :
    invUnord L g = invCountFn L g := by
  unfold invUnord invCountFn
  have heq : (orderedPairs L).filter (isUnordInv g) =
      (orderedPairs L).filter (fun ij => decide (g ij.1 > g ij.2)) := by
    apply List.filter_congr
    intro ij hij
    have hlt : ij.1 < ij.2 := mem_orderedPairs_of_pairwise hsorted hij
    unfold isUnordInv
    have hnot : ¬ (ij.2 < ij.1) := by omega
    by_cases hg : g ij.1 > g ij.2
    · simp [hlt, hg]
    · simp [hlt, hnot, hg]
  rw [heq]

theorem invCountFn_congr {L : List Nat} {f1 f2 : Nat → Nat}
    (h : ∀ x ∈ L, f1 x = f2 x) : invCountFn L f1 = invCountFn L f2 := by
  unfold invCountFn
  congr 1
  apply List.filter_congr
  intro ij hij
  have hm := mem_orderedPairs_of_mem hij
  rw [h ij.1 hm.1, h ij.2 hm.2]

theorem invCountFn_comp_parity (L : List Nat) (f g : Nat → Nat)
    (hnd : L.Nodup)
    (hf_inj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b)
    (hg_inj : ∀ a ∈ L, ∀ b ∈ L, g (f a) = g (f b) → f a = f b) :
    invCountFn L (fun x => g (f x)) % 2 = (invCountFn L f + invUnord (L.map f) g) % 2 := by
  unfold invCountFn invUnord
  rw [orderedPairs_map, List.filter_map, List.length_map]
  have hpoint : (orderedPairs L).filter (fun ij => decide (g (f ij.1) > g (f ij.2))) =
      (orderedPairs L).filter (fun ij =>
        xor (decide (f ij.1 > f ij.2)) ((isUnordInv g ∘ fun ab => (f ab.1, f ab.2)) ij)) := by
    apply List.filter_congr
    intro ij hij
    have hm := mem_orderedPairs_of_mem hij
    have hne : ij.1 ≠ ij.2 := mem_orderedPairs_of_pairwise hnd hij
    have hfne : f ij.1 ≠ f ij.2 := fun h => hne (hf_inj ij.1 hm.1 ij.2 hm.2 h)
    have hgne : g (f ij.1) ≠ g (f ij.2) := fun h => hfne (hg_inj ij.1 hm.1 ij.2 hm.2 h)
    simp only [Function.comp_def, isUnordInv]
    by_cases hlt : f ij.1 < f ij.2
    · have hgt : ¬ (f ij.1 > f ij.2) := by omega
      by_cases hg : g (f ij.1) > g (f ij.2)
      · simp [hlt, hgt, hg]
      · simp [hlt, hgt, hg]
    · have hgt : f ij.1 > f ij.2 := by omega
      by_cases hg : g (f ij.1) > g (f ij.2)
      · have hg2 : ¬ (g (f ij.2) > g (f ij.1)) := by omega
        simp [hlt, hgt, hg, hg2]
      · have hg2 : g (f ij.2) > g (f ij.1) := by omega
        simp [hlt, hgt, hg, hg2]
  rw [hpoint]
  exact filter_xor_parity _ _ _

/-- Conjugation invariance of permutation parity: if `h` maps `L1` bijectively to `L2`,
    `τ` permutes `L1`, `σ` permutes `L2`, and `h (τ x) = σ (h x)` on `L1`, then
    `invUnord L2 σ % 2 = invCountFn L1 τ % 2`. -/
theorem invUnord_conj_parity {L1 L2 : List Nat} {h τ σ : Nat → Nat}
    (h1_nd : L1.Nodup)
    (h1_sorted : L1.Pairwise (· < ·))
    (hh_bij : (L1.map h).Perm L2)
    (hτ_bij : (L1.map τ).Perm L1)
    (hh_inj : ∀ a ∈ L1, ∀ b ∈ L1, h a = h b → a = b)
    (hτ_inj : ∀ a ∈ L1, ∀ b ∈ L1, τ a = τ b → a = b)
    (hσ_inj : ∀ x ∈ L2, ∀ y ∈ L2, σ x = σ y → x = y)
    (hconj : ∀ x ∈ L1, h (τ x) = σ (h x)) :
    invUnord L2 σ % 2 = invCountFn L1 τ % 2 := by
  have h1 := invCountFn_comp_parity L1 τ h h1_nd hτ_inj (fun a ha b hb heq => by
    have hta : τ a ∈ L1 := hτ_bij.mem_iff.mp (List.mem_map.mpr ⟨a, ha, rfl⟩)
    have htb : τ b ∈ L1 := hτ_bij.mem_iff.mp (List.mem_map.mpr ⟨b, hb, rfl⟩)
    exact hh_inj (τ a) hta (τ b) htb heq)
  rw [invUnord_perm hτ_bij h, invUnord_eq_invCountFn h1_sorted h] at h1
  have h2 := invCountFn_comp_parity L1 h σ h1_nd hh_inj (fun a ha b hb heq => by
    have hha : h a ∈ L2 := hh_bij.mem_iff.mp (List.mem_map.mpr ⟨a, ha, rfl⟩)
    have hhb : h b ∈ L2 := hh_bij.mem_iff.mp (List.mem_map.mpr ⟨b, hb, rfl⟩)
    exact hσ_inj (h a) hha (h b) hhb heq)
  rw [invUnord_perm hh_bij σ] at h2
  have heq : invCountFn L1 (fun x => h (τ x)) = invCountFn L1 (fun x => σ (h x)) :=
    invCountFn_congr hconj
  omega

/-- `List.range n` is strictly increasing. -/
theorem pairwise_lt_range (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, by simp, fun a ha b hb => ?_⟩
    rw [List.mem_range] at ha
    simp at hb; omega

/-- Inversion count of `a ↦ (2 * a) % (2 * q + 1)` on `List.range (2 * q + 1)` is `q * (q + 1) / 2`. -/
theorem invCountFn_dbl_mod_odd (q : Nat) :
    invCountFn (List.range (2 * q + 1)) (fun a => (2 * a) % (2 * q + 1)) = q * (q + 1) / 2 := by
  unfold invCountFn
  -- Express filter length over orderedPairs L as a sum over tails
  have hsum_op : ∀ (L : List Nat) (P : Nat × Nat → Bool),
      ((orderedPairs L).filter P).length =
        match L with
        | [] => 0
        | x :: xs => (xs.filter (fun y => P (x, y))).length + ((orderedPairs xs).filter P).length := by
    intro L P
    cases L with
    | nil => rfl
    | cons x xs =>
      simp only [orderedPairs, List.filter_append, List.length_append, List.filter_map, List.length_map]
      rfl
  -- More directly: for any strictly increasing list L, count of pairs (i, j) in orderedPairs L satisfying P
  -- equals sum over i ∈ L of count of j ∈ L with i < j and P (i, j)!
  have hcount_gen : ∀ (L : List Nat) (P : Nat × Nat → Bool), L.Pairwise (· < ·) →
      ((orderedPairs L).filter P).length =
        listSumNat (L.map (fun i => (L.filter (fun j => decide (i < j) && P (i, j))).length)) := by
    intro L P hpw
    induction L with
    | nil => rfl
    | cons x xs ih =>
      have hxs_pw := (List.pairwise_cons.mp hpw).2
      have hx_lt := (List.pairwise_cons.mp hpw).1
      rw [hsum_op (x :: xs) P]
      dsimp only
      rw [ih hxs_pw]
      simp only [List.map_cons, listSumNat_cons]
      have hhead : (xs.filter (fun y => P (x, y))).length =
          ((x :: xs).filter (fun j => decide (x < j) && P (x, j))).length := by
        simp only [List.filter_cons, Nat.lt_irrefl, decide_false, Bool.false_and]
        congr 1
        apply List.filter_congr
        intro y hy
        have hxy : x < y := hx_lt y hy
        simp [hxy]
      have htail : xs.map (fun i => (xs.filter (fun j => decide (i < j) && P (i, j))).length) =
          xs.map (fun i => ((x :: xs).filter (fun j => decide (i < j) && P (i, j))).length) := by
        apply List.map_congr_left
        intro i hi
        have hxi : x < i := hx_lt i hi
        have hnot : ¬ (i < x) := by omega
        simp [hnot]
      rw [hhead, htail]
  let m := 2 * q + 1
  let P : Nat × Nat → Bool := fun ij => decide ((2 * ij.1) % m > (2 * ij.2) % m)
  rw [hcount_gen (List.range m) P (pairwise_lt_range m)]
  -- For each i < m:
  -- if i ≤ q, the j ∈ range m with i < j and (2*i) % m > (2*j) % m are precisely q + 1 ≤ j ≤ q + i (count = i).
  -- if i > q, there are 0 such j.
  have hinner : ∀ i ∈ List.range m,
      ((List.range m).filter (fun j => decide (i < j) && P (i, j))).length =
        if i ≤ q then i else 0 := by
    intro i hi
    rw [List.mem_range] at hi
    by_cases hiq : i ≤ q
    · simp only [hiq, ↓reduceIte]
      have hpred : ∀ j ∈ List.range m,
          (decide (i < j) && P (i, j)) = decide (q < j ∧ j ≤ q + i) := by
        intro j hj
        rw [List.mem_range] at hj
        dsimp [P]
        have h2i : (2 * i) % m = 2 * i := Nat.mod_eq_of_lt (by omega)
        rw [h2i]
        by_cases hjq : j ≤ q
        · have h2j : (2 * j) % m = 2 * j := Nat.mod_eq_of_lt (by omega)
          rw [h2j]
          by_cases hij : i < j <;> simp [hij, show ¬ (q < j) by omega] <;> omega
        · have h2j : (2 * j) % m = 2 * j - m := by
            have : 2 * j = m + (2 * j - m) := by omega
            conv => lhs; rw [this]
            rw [Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by omega)
          rw [h2j]
          have hij : i < j := by omega
          have hqlt : q < j := by omega
          by_cases hle : j ≤ q + i
          · have hgt : 2 * i > 2 * j - m := by omega
            simp [hij, hqlt, hle, hgt]
          · have hng : ¬ (2 * i > 2 * j - m) := by omega
            simp [hij, hqlt, hle, hng]
      rw [List.filter_congr hpred]
      have hperm : ((List.range m).filter (fun j => decide (q < j ∧ j ≤ q + i))).Perm
          ((List.range i).map (fun t => q + 1 + t)) := by
        apply perm_of_nodup_mem_iff
        · exact List.nodup_range.filter _
        · exact nodup_map_of_injOn List.nodup_range (fun a _ b _ h => by omega)
        · intro x
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map]
          constructor
          · rintro ⟨_, h1, h2⟩; exact ⟨x - (q + 1), by omega, by omega⟩
          · rintro ⟨t, ht, rfl⟩; exact ⟨by omega, by omega, by omega⟩
      rw [hperm.length_eq, List.length_map, List.length_range]
    · simp only [hiq, ↓reduceIte]
      have hpred : ∀ j ∈ List.range m, (decide (i < j) && P (i, j)) = false := by
        intro j hj
        rw [List.mem_range] at hj
        dsimp [P]
        by_cases hij : i < j
        · have h2i : (2 * i) % m = 2 * i - m := by
            have : 2 * i = m + (2 * i - m) := by omega
            conv => lhs; rw [this]
            rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
          have h2j : (2 * j) % m = 2 * j - m := by
            have : 2 * j = m + (2 * j - m) := by omega
            conv => lhs; rw [this]
            rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
          rw [h2i, h2j]
          have hng : ¬ (2 * i - m > 2 * j - m) := by omega
          simp [hij, hng]
        · simp [hij]
      rw [List.filter_congr hpred]
      have hnil : ∀ L : List Nat, (L.filter (fun _ => false)).length = 0 := by
        intro L; induction L with | nil => rfl | cons _ _ ih => simp [ih]
      exact hnil _
  have hmap : (List.range m).map (fun i => ((List.range m).filter (fun j => decide (i < j) && P (i, j))).length) =
      (List.range m).map (fun i => if i ≤ q then i else 0) :=
    List.map_congr_left hinner
  rw [hmap]
  -- Sum of (if i ≤ q then i else 0) over i ∈ List.range (2 * q + 1) equals ∑_{i=0}^q i = q * (q + 1) / 2
  have hsum_gen : ∀ (n : Nat),
      listSumNat ((List.range n).map (fun i => if i ≤ q then i else 0)) =
        if n ≤ q + 1 then (n - 1) * n / 2 else q * (q + 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, listSumNat_append, ih]
      simp only [List.map_cons, List.map_nil, listSumNat_cons, listSumNat_nil, Nat.add_zero]
      by_cases hk : k ≤ q
      · have hk1 : k + 1 ≤ q + 1 := by omega
        have hk2 : k ≤ q + 1 := by omega
        simp only [hk, hk1, hk2, ↓reduceIte, Nat.add_sub_cancel]
        cases k with
        | zero => simp
        | succ k' =>
          simp only [Nat.add_sub_cancel]
          -- k' * (k' + 1) / 2 + (k' + 1) = (k' + 1) * (k' + 2) / 2
          have heven : 2 ∣ k' * (k' + 1) := by
            by_cases h : k' % 2 = 0
            · refine ⟨(k' / 2) * (k' + 1), ?_⟩
              have h2 : k' = 2 * (k' / 2) := by omega
              calc k' * (k' + 1) = (2 * (k' / 2)) * (k' + 1) := by rw [← h2]
                _ = 2 * ((k' / 2) * (k' + 1)) := Nat.mul_assoc _ _ _
            · refine ⟨k' * ((k' + 1) / 2), ?_⟩
              have h2 : k' + 1 = 2 * ((k' + 1) / 2) := by omega
              conv => lhs; rw [h2]
              rw [← Nat.mul_assoc, Nat.mul_comm k' 2, Nat.mul_assoc]
          rcases heven with ⟨t, ht⟩
          have h1 : k' * (k' + 1) / 2 = t := by omega
          have h2 : (k' + 1) * (k' + 2) = 2 * (t + (k' + 1)) := by
            rw [Nat.mul_add (k' + 1) k' 2, Nat.mul_comm (k' + 1) k', Nat.mul_comm (k' + 1) 2]
            omega
          rw [h1, h2, Nat.mul_div_right _ (by omega)]
      · have hk1 : ¬ (k + 1 ≤ q + 1) := by omega
        by_cases hk2 : k ≤ q + 1
        · have hkeq : k = q + 1 := by omega
          subst hkeq; simp [hk, hk1]
        · simp [hk, hk1, hk2]
  rw [hsum_gen m]
  by_cases hq0 : q = 0
  · subst hq0; simp [m]
  · have hnot : ¬ (m ≤ q + 1) := by omega
    simp [hnot]

/-- Quadratic residues in `{1, ..., p - 1}` listed in the order `i^2 mod p` for `i ∈ halfRange p`. -/
def qrList (p : Nat) : List Nat :=
  (halfRange p).map (fun i => i ^ 2 % p)

theorem qrList_length (p : Nat) : (qrList p).length = (p - 1) / 2 := by
  simp [qrList, halfRange]

theorem sq_inj_on_halfRange {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    ∀ a ∈ halfRange p, ∀ b ∈ halfRange p, a ^ 2 % p = b ^ 2 % p → a = b := by
  intro a ha b hb heq
  rw [mem_halfRange] at ha hb
  have hcong : ((a : Int) ^ 2) ≡ ((b : Int) ^ 2) [MOD p] := by
    unfold Cong
    have h1 : ((a ^ 2 % p : Nat) : Int) = ((b ^ 2 % p : Nat) : Int) := congrArg _ heq
    rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_pow, Int.natCast_pow] at h1
    have hp0 : (p : Int) > 0 := by have := hp.1; omega
    have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1
    exact Int.dvd_of_emod_eq_zero this
  have hfac : (p : Int) ∣ ((a : Int) - (b : Int)) * ((a : Int) + (b : Int)) := by
    have : ((a : Int) - (b : Int)) * ((a : Int) + (b : Int)) = (a : Int) ^ 2 - (b : Int) ^ 2 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (b : Int) (a : Int)]
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; omega
    rw [this]; exact hcong
  rcases prime_dvd_mul_int hp hfac with hsub | hadd
  · rcases hsub with ⟨t, ht⟩
    have hp_ge : p ≥ 3 := by have := hp.1; omega
    by_cases ht0 : t = 0
    · rw [ht0, Int.mul_zero] at ht; omega
    · by_cases htpos : t ≥ 1
      · have : (p : Int) * t ≥ (p : Int) * 1 := Int.mul_le_mul_of_nonneg_left htpos (by omega)
        rw [Int.mul_one] at this; omega
      · have htneg : t ≤ -1 := by omega
        have : (p : Int) * t ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left htneg (by omega)
        rw [Int.mul_neg_one] at this; omega
  · rcases hadd with ⟨t, ht⟩
    have hp_ge : p ≥ 3 := by have := hp.1; omega
    have hlt : a + b < p := by omega
    by_cases ht0 : t = 0
    · rw [ht0, Int.mul_zero] at ht; omega
    · by_cases htpos : t ≥ 1
      · have : (p : Int) * t ≥ (p : Int) * 1 := Int.mul_le_mul_of_nonneg_left htpos (by omega)
        rw [Int.mul_one] at this; omega
      · have htneg : t ≤ -1 := by omega
        have : (p : Int) * t ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left htneg (by omega)
        rw [Int.mul_neg_one] at this; omega

theorem qrList_nodup {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    (qrList p).Nodup :=
  nodup_map_of_injOn (nodup_halfRange p) (sq_inj_on_halfRange hp hodd)

theorem mem_qrList_bounds {p r : Nat} (hp : IsPrime p) (hr : r ∈ qrList p) :
    1 ≤ r ∧ r < p := by
  rcases List.mem_map.mp hr with ⟨i, hi, rfl⟩
  rw [mem_halfRange] at hi
  have hp_pos : p > 0 := by have := hp.1; omega
  have hlt : i ^ 2 % p < p := Nat.mod_lt _ hp_pos
  have hne0 : i ^ 2 % p ≠ 0 := by
    intro h0
    have hdvd : p ∣ i * i := by
      have : i ^ 2 = i * i := by simp [Nat.pow_succ]
      rw [← this]; exact Nat.dvd_of_mod_eq_zero h0
    rcases prime_dvd_mul_nat hp hdvd with h | h
    · exact prime_not_dvd_of_lt hi.1 (by omega) (Int.ofNat_dvd.mpr h)
    · exact prime_not_dvd_of_lt hi.1 (by omega) (Int.ofNat_dvd.mpr h)
  omega

theorem sq_mod_mem_qrList {p x : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    (hnd : ¬ (p ∣ x)) : x ^ 2 % p ∈ qrList p := by
  have hp_ge : p ≥ 3 := by have := hp.1; omega
  let hb := halfBar p x
  have hmem : hb ∈ halfRange p := halfBar_mem_halfRange hp hodd hnd
  have hsq : hb ^ 2 % p = x ^ 2 % p := by
    have hc := halfBar_sq_cong (p := p) (x := x) (by omega)
    unfold Cong at hc
    have h1 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hc)
    rw [← Int.natCast_pow, ← Int.natCast_pow, ← Int.natCast_emod, ← Int.natCast_emod] at h1
    exact Int.ofNat.inj h1
  exact List.mem_map.mpr ⟨hb, hmem, hsq⟩

theorem mul_mem_qrList {p r s : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    (hr : r ∈ qrList p) (hs : s ∈ qrList p) : (r * s) % p ∈ qrList p := by
  rcases List.mem_map.mp hr with ⟨i, hi, rfl⟩
  rcases List.mem_map.mp hs with ⟨j, hj, rfl⟩
  rw [mem_halfRange] at hi hj
  have hp_ge : p ≥ 3 := by have := hp.1; omega
  have hnd_i : ¬ (p ∣ i) := fun h => prime_not_dvd_of_lt (p := p) hi.1 (by omega) (Int.ofNat_dvd.mpr h)
  have hnd_j : ¬ (p ∣ j) := fun h => prime_not_dvd_of_lt (p := p) hj.1 (by omega) (Int.ofNat_dvd.mpr h)
  have hnd_ij : ¬ (p ∣ i * j) := fun hd => by
    rcases prime_dvd_mul_nat hp hd with h | h
    · exact hnd_i h
    · exact hnd_j h
  have heq : (i ^ 2 % p * (j ^ 2 % p)) % p = (i * j) ^ 2 % p := by
    rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_pow]
  rw [heq]
  exact sq_mod_mem_qrList hp hodd hnd_ij

theorem neg_not_mem_qrList {p r : Nat} (hp : IsPrime p) (hp4 : p % 4 = 3)
    (hr : r ∈ qrList p) : p - r ∉ qrList p := by
  intro hneg
  rcases List.mem_map.mp hr with ⟨i, hi, hri⟩
  rcases List.mem_map.mp hneg with ⟨j, hj, hrj⟩
  rw [mem_halfRange] at hi hj
  have hp_ge : p ≥ 3 := by have := hp.1; omega
  have hrb := mem_qrList_bounds hp hr
  -- i^2 + j^2 ≡ r + (p - r) = p ≡ 0 (mod p)
  have hsum0 : (i ^ 2 + j ^ 2) % p = 0 := by
    rw [Nat.add_mod, hri, hrj, show r + (p - r) = p by omega, Nat.mod_self]
  have hcong : ((i : Int) ^ 2) ≡ -((j : Int) ^ 2) [MOD p] := by
    unfold Cong
    have hd : p ∣ (i ^ 2 + j ^ 2) := Nat.dvd_of_mod_eq_zero hsum0
    rcases hd with ⟨t, ht⟩
    refine ⟨(t : Int), ?_⟩
    have hcast : ((i ^ 2 + j ^ 2 : Nat) : Int) = (p : Int) * (t : Int) := by
      rw [ht, Int.natCast_mul]
    rw [Int.natCast_add, Int.natCast_pow, Int.natCast_pow] at hcast
    omega
  -- Raise to the m = (p - 1) / 2 power (m is odd since p % 4 = 3):
  -- i^(p-1) ≡ (-1)^m * j^(p-1) = -j^(p-1) [MOD p], contradicting Fermat's Little Theorem!
  let m := (p - 1) / 2
  have hpow := cong_pow hcong m
  have hm_odd : m % 2 = 1 := by omega
  have hneg_pow : (-((j : Int) ^ 2)) ^ m = -((j : Int) ^ (2 * m)) := by
    have h1 : (-((j : Int) ^ 2)) = (-1 : Int) * ((j : Int) ^ 2) := by omega
    rw [h1, Int.mul_pow, show (-1 : Int) ^ m = -1 from by
      have : m = 2 * (m / 2) + 1 := by omega
      rw [this, neg_one_pow_two_mul_add_one], ← Int.pow_mul]
    omega
  rw [← Int.pow_mul, hneg_pow, show 2 * m = p - 1 by omega] at hpow
  have hfi := fermat_little hp (prime_not_dvd_of_lt hi.1 (by omega))
  have hfj := fermat_little hp (prime_not_dvd_of_lt hj.1 (by omega))
  have h1 : (1 : Int) ≡ (-1 : Int) [MOD p] :=
    cong_trans (cong_symm hfi) (cong_trans hpow (cong_neg hfj))
  rcases h1 with ⟨t, ht⟩
  have h2 : (p : Int) * t = 2 := by omega
  have hp_le2 : p ≤ 2 := by
    have hpos : t ≥ 1 := by
      by_cases ht0 : t ≤ 0
      · have : (p : Int) * t ≤ (p : Int) * 0 := Int.mul_le_mul_of_nonneg_left ht0 (by omega)
        omega
      · omega
    have : (p : Int) * 1 ≤ (p : Int) * t := Int.mul_le_mul_of_nonneg_left hpos (by omega)
    omega
  omega

/-- For `p ≡ 3 (mod 4)`, `qrList p` and `(qrList p).map (p - ·)` partition `nzRange p`. -/
theorem qrList_or_neg_mem {p x : Nat} (hp : IsPrime p) (hp4 : p % 4 = 3)
    (hx : x ∈ nzRange p) : x ∈ qrList p ∨ p - x ∈ qrList p := by
  have hp_ge : p ≥ 3 := by have := hp.1; omega
  have hnd_qr : (qrList p).Nodup := qrList_nodup hp (by omega)
  have hnd_neg : ((qrList p).map (fun r => p - r)).Nodup :=
    nodup_map_of_injOn hnd_qr (fun a ha b hb heq => by
      have ha' := mem_qrList_bounds hp ha
      have hb' := mem_qrList_bounds hp hb
      omega)
  have hdisj : ∀ r ∈ qrList p, r ∉ (qrList p).map (fun s => p - s) := by
    intro r hr hmem
    rcases List.mem_map.mp hmem with ⟨s, hs, hsr⟩
    have hsb := mem_qrList_bounds hp hs
    have : p - s = r := hsr
    have : s = p - r := by omega
    subst this
    exact neg_not_mem_qrList hp hp4 hr hs
  have hnd_app : (qrList p ++ (qrList p).map (fun r => p - r)).Nodup := by
    rw [List.nodup_append]
    exact ⟨hnd_qr, hnd_neg, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
  have hperm : (qrList p ++ (qrList p).map (fun r => p - r)).Perm (nzRange p) := by
    apply perm_of_nodup_subset_length hnd_app (nodup_nzRange p)
    · intro y hy
      rw [mem_nzRange]
      rcases List.mem_append.mp hy with h1 | h2
      · have hb := mem_qrList_bounds hp h1; omega
      · rcases List.mem_map.mp h2 with ⟨r, hr, rfl⟩
        have hrb := mem_qrList_bounds hp hr
        omega
    · simp only [List.length_append, List.length_map, qrList_length, nzRange, List.length_map, List.length_range]
      omega
  have hx' := hperm.mem_iff.mpr hx
  rcases List.mem_append.mp hx' with h1 | h2
  · exact Or.inl h1
  · rcases List.mem_map.mp h2 with ⟨r, hr, hrx⟩
    have hrb := mem_qrList_bounds hp hr
    have : p - x = r := by omega
    rw [this]; exact Or.inr hr

/-- Section 1 Main Theorem: For prime `p ≡ 3 (mod 8)` (`p ≥ 11`),
    `N16 p % 2 = (Npow p 2 + (p - 3) / 8) % 2`. -/
theorem n16_mod2_eq_n2_add_k {p : Nat} (hp : IsPrime p) (hp8 : p % 8 = 3) (hp11 : p ≥ 11) :
    N16 p % 2 = (Npow p 2 + (p - 3) / 8) % 2 := by
  let k := (p - 3) / 8
  let m := (p - 1) / 2
  have hm_eq : m = 2 * (2 * k) + 1 := by omega
  have hodd : p % 2 = 1 := by omega
  -- Rewrite N16 and Npow p 2 via invCountFn
  have hN16 : N16 p = invCountFn (halfRange p) (fun i => i ^ 16 % p) := by
    unfold N16 invCountFn; exact invCount_eq_filter_orderedPairs (halfRange p) _
  have hN2 : Npow p 2 = invCountFn (halfRange p) (fun i => i ^ 2 % p) := by
    unfold Npow invCountFn; exact invCount_eq_filter_orderedPairs (halfRange p) _
  let f : Nat → Nat := fun i => i ^ 2 % p
  let σ : Nat → Nat := fun r => r ^ 2 % p
  let R := qrList p
  have hR_nd : R.Nodup := qrList_nodup hp hodd
  have hH_nd : (halfRange p).Nodup := nodup_halfRange p
  -- σ is a bijection on R (since p ≡ 3 mod 4 implies r^2 = s^2 → r = s on R!)
  have hσ_maps : ∀ r ∈ R, σ r ∈ R := fun r hr => by
    have hrb := mem_qrList_bounds hp hr
    exact sq_mod_mem_qrList hp hodd (fun hd => prime_not_dvd_of_lt hrb.1 hrb.2 (Int.ofNat_dvd.mpr hd))
  have hσ_inj : ∀ r ∈ R, ∀ s ∈ R, σ r = σ s → r = s := by
    intro r hr s hs heq
    have hrb := mem_qrList_bounds hp hr
    have hsb := mem_qrList_bounds hp hs
    have hcong : ((r : Int) ^ 2) ≡ ((s : Int) ^ 2) [MOD p] := by
      unfold Cong
      have h1 : ((r ^ 2 % p : Nat) : Int) = ((s ^ 2 % p : Nat) : Int) := congrArg _ heq
      rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_pow, Int.natCast_pow] at h1
      exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1)
    have hfac : (p : Int) ∣ ((r : Int) - (s : Int)) * ((r : Int) + (s : Int)) := by
      have : ((r : Int) - (s : Int)) * ((r : Int) + (s : Int)) = (r : Int) ^ 2 - (s : Int) ^ 2 := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (s : Int) (r : Int)]
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; omega
      rw [this]; exact hcong
    rcases prime_dvd_mul_int hp hfac with hsub | hadd
    · rcases hsub with ⟨t, ht⟩
      by_cases ht0 : t = 0
      · rw [ht0, Int.mul_zero] at ht; omega
      · by_cases htpos : t ≥ 1
        · have : (p : Int) * t ≥ (p : Int) * 1 := Int.mul_le_mul_of_nonneg_left htpos (by omega)
          rw [Int.mul_one] at this; omega
        · have : (p : Int) * t ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          rw [Int.mul_neg_one] at this; omega
    · exfalso
      rcases hadd with ⟨t, ht⟩
      have ht1 : t = 1 := by
        by_cases hle0 : t ≤ 0
        · have : (p : Int) * t ≤ (p : Int) * 0 := Int.mul_le_mul_of_nonneg_left hle0 (by omega)
          rw [Int.mul_zero] at this; omega
        · by_cases hge2 : t ≥ 2
          · have : (p : Int) * t ≥ (p : Int) * 2 := Int.mul_le_mul_of_nonneg_left hge2 (by omega)
            omega
          · omega
      rw [ht1, Int.mul_one] at ht
      have hsr : s = p - r := by omega
      rw [hsr] at hs
      exact neg_not_mem_qrList hp (by omega) hr hs
  have hσ_perm : (R.map σ).Perm R := perm_map_of_bij hR_nd hR_nd hσ_maps hσ_inj rfl
  -- Step-by-step composition: i^16 % p = σ (σ (σ (f i)))
  have hf_inj : ∀ a ∈ halfRange p, ∀ b ∈ halfRange p, f a = f b → a = b :=
    sq_inj_on_halfRange hp hodd
  have hpow4 : ∀ i, i ^ 4 % p = σ (f i) := fun i => by
    dsimp [σ, f]
    rw [show i ^ 4 = (i ^ 2) ^ 2 by rw [← Nat.pow_mul]]
    rw [Nat.pow_mod]
  have hpow8 : ∀ i, i ^ 8 % p = σ (i ^ 4 % p) := fun i => by
    dsimp [σ]
    rw [show i ^ 8 = (i ^ 4) ^ 2 by rw [← Nat.pow_mul]]
    rw [Nat.pow_mod]
  have hpow16 : ∀ i, i ^ 16 % p = σ (i ^ 8 % p) := fun i => by
    dsimp [σ]
    rw [show i ^ 16 = (i ^ 8) ^ 2 by rw [← Nat.pow_mul]]
    rw [Nat.pow_mod]
  have hcomp1 : invCountFn (halfRange p) (fun i => i ^ 4 % p) % 2 =
      (Npow p 2 + invUnord R σ) % 2 := by
    rw [invCountFn_congr (fun i _ => hpow4 i), hN2]
    exact invCountFn_comp_parity (halfRange p) f σ hH_nd hf_inj (fun a ha b hb heq =>
      hσ_inj (f a) (List.mem_map.mpr ⟨a, ha, rfl⟩) (f b) (List.mem_map.mpr ⟨b, hb, rfl⟩) heq)
  have hmap4 : ((halfRange p).map (fun i => i ^ 4 % p)).Perm R := by
    have : (halfRange p).map (fun i => i ^ 4 % p) = R.map σ := by
      dsimp [R, qrList]; rw [List.map_map]; apply List.map_congr_left; intro i _; exact hpow4 i
    rw [this]; exact hσ_perm
  have h4_inj : ∀ a ∈ halfRange p, ∀ b ∈ halfRange p, a ^ 4 % p = b ^ 4 % p → a = b := by
    intro a ha b hb heq
    rw [hpow4 a, hpow4 b] at heq
    exact hf_inj a ha b hb (hσ_inj (f a) (List.mem_map.mpr ⟨a, ha, rfl⟩) (f b) (List.mem_map.mpr ⟨b, hb, rfl⟩) heq)
  have hcomp2 : invCountFn (halfRange p) (fun i => i ^ 8 % p) % 2 =
      (invCountFn (halfRange p) (fun i => i ^ 4 % p) + invUnord R σ) % 2 := by
    rw [invCountFn_congr (fun i _ => hpow8 i)]
    have hc := invCountFn_comp_parity (halfRange p) (fun i => i ^ 4 % p) σ hH_nd h4_inj (fun a ha b hb heq =>
      hσ_inj _ (hmap4.mem_iff.mp (List.mem_map.mpr ⟨a, ha, rfl⟩))
             _ (hmap4.mem_iff.mp (List.mem_map.mpr ⟨b, hb, rfl⟩)) heq)
    rwa [invUnord_perm hmap4 σ] at hc
  have hmap8 : ((halfRange p).map (fun i => i ^ 8 % p)).Perm R := by
    have : (halfRange p).map (fun i => i ^ 8 % p) = ((halfRange p).map (fun i => i ^ 4 % p)).map σ := by
      rw [List.map_map]; apply List.map_congr_left; intro i _; exact hpow8 i
    rw [this]; exact (hmap4.map σ).trans hσ_perm
  have h8_inj : ∀ a ∈ halfRange p, ∀ b ∈ halfRange p, a ^ 8 % p = b ^ 8 % p → a = b := by
    intro a ha b hb heq
    rw [hpow8 a, hpow8 b] at heq
    exact h4_inj a ha b hb (hσ_inj _ (hmap4.mem_iff.mp (List.mem_map.mpr ⟨a, ha, rfl⟩))
                                   _ (hmap4.mem_iff.mp (List.mem_map.mpr ⟨b, hb, rfl⟩)) heq)
  have hcomp3 : N16 p % 2 =
      (invCountFn (halfRange p) (fun i => i ^ 8 % p) + invUnord R σ) % 2 := by
    rw [hN16, invCountFn_congr (fun i _ => hpow16 i)]
    have hc := invCountFn_comp_parity (halfRange p) (fun i => i ^ 8 % p) σ hH_nd h8_inj (fun a ha b hb heq =>
      hσ_inj _ (hmap8.mem_iff.mp (List.mem_map.mpr ⟨a, ha, rfl⟩))
             _ (hmap8.mem_iff.mp (List.mem_map.mpr ⟨b, hb, rfl⟩)) heq)
    rwa [invUnord_perm hmap8 σ] at hc
  -- Conjugate σ on R to τ(a) = (2 * a) % m on List.range m via a primitive root g
  rcases exists_primitive_root hp with ⟨g_int, hg_int_nd, hg_ord⟩
  let g : Nat := (g_int % (p : Int)).toNat
  have hg_cong : (g : Int) ≡ g_int [MOD p] := by
    have hnn : g_int % (p : Int) ≥ 0 := Int.emod_nonneg g_int (by omega)
    have hcast : (g : Int) = g_int % (p : Int) := Int.toNat_of_nonneg hnn
    unfold Cong; rw [hcast]
    have hdiv := Int.mul_ediv_add_emod g_int (p : Int)
    refine ⟨-(g_int / (p : Int)), ?_⟩
    rw [Int.mul_neg]; omega
  have hg_nd : ¬ (p ∣ g) := by
    intro hdg
    have h1 : (p : Int) ∣ (g : Int) := Int.ofNat_dvd.mpr hdg
    have h2 : (p : Int) ∣ g_int := by
      rcases h1 with ⟨t1, ht1⟩; rcases hg_cong with ⟨t2, ht2⟩
      exact ⟨t1 - t2, by rw [Int.mul_sub]; omega⟩
    exact hg_int_nd h2
  have hg_ord_nat : g ^ (p - 1) % p = 1 ∧ ∀ d, 1 ≤ d → d < p - 1 → g ^ d % p ≠ 1 := by
    refine ⟨?_, ?_⟩
    · have h1 : ((g : Int) ^ (p - 1)) ≡ 1 [MOD p] := cong_trans (cong_pow hg_cong (p - 1)) hg_ord.2.1
      rw [← Int.natCast_pow, cong_nat_one_iff hp.1] at h1; exact h1
    · intro d hd1 hd2 heq
      have hc : (g_int ^ d) ≡ 1 [MOD p] := by
        have h1 : ((g : Int) ^ d) ≡ 1 [MOD p] := by
          rw [← Int.natCast_pow, cong_nat_one_iff hp.1]; exact heq
        exact cong_trans (cong_pow (cong_symm hg_cong) d) h1
      exact hg_ord.2.2 d (by omega) hd2 hc
  let w := g ^ 2 % p
  let h : Nat → Nat := fun a => w ^ a % p
  let τ : Nat → Nat := fun a => (2 * a) % m
  have hpow_w : ∀ a, w ^ a % p = g ^ (2 * a) % p := fun a => by
    dsimp [w]; rw [← Nat.pow_mod (g ^ 2) a p, ← Nat.pow_mul]
  have hh_maps : ∀ a ∈ List.range m, h a ∈ R := by
    intro a _
    dsimp [h]; rw [hpow_w a, show 2 * a = a * 2 by omega, Nat.pow_mul]
    have hnd_ga : ¬ (p ∣ g ^ a) := fun hd => by
      have : ∀ t, p ∣ g ^ t → p ∣ g := by
        intro t; induction t with
        | zero => intro h0; rw [Nat.pow_zero] at h0; have := Nat.le_of_dvd (by omega) h0; omega
        | succ t' iht =>
          intro h0; rw [Nat.pow_succ] at h0
          rcases prime_dvd_mul_nat hp h0 with h1 | h2
          · exact iht h1
          · exact h2
      exact hg_nd (this a hd)
    exact sq_mod_mem_qrList hp hodd hnd_ga
  have hh_inj : ∀ a ∈ List.range m, ∀ b ∈ List.range m, h a = h b → a = b := by
    intro a ha b hb heq
    rw [List.mem_range] at ha hb
    dsimp [h] at heq; rw [hpow_w a, hpow_w b] at heq
    by_cases hab : a = b
    · exact hab
    · exfalso
      -- WLOG a < b (or split cases)
      have hord_contra : ∀ u v, u < v → v < m → g ^ (2 * u) % p = g ^ (2 * v) % p → False := by
        intro u v huv hvm heqv
        have hcong : ((g : Int) ^ (2 * v)) ≡ ((g : Int) ^ (2 * u)) [MOD p] := by
          unfold Cong
          have h1 : ((g ^ (2 * v) % p : Nat) : Int) = ((g ^ (2 * u) % p : Nat) : Int) := congrArg _ heqv.symm
          rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_pow, Int.natCast_pow] at h1
          exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1)
        have hsplit : (g : Int) ^ (2 * v) = (g : Int) ^ (2 * u) * (g : Int) ^ (2 * (v - u)) := by
          rw [← Int.pow_add, show 2 * u + 2 * (v - u) = 2 * v by omega]
        rw [hsplit] at hcong
        have hdvd : (p : Int) ∣ (g : Int) ^ (2 * u) * ((g : Int) ^ (2 * (v - u)) - 1) := by
          unfold Cong at hcong
          have : (g : Int) ^ (2 * u) * ((g : Int) ^ (2 * (v - u)) - 1) =
              (g : Int) ^ (2 * u) * (g : Int) ^ (2 * (v - u)) - (g : Int) ^ (2 * u) := by
            rw [Int.mul_sub, Int.mul_one]
          rw [this]; exact hcong
        have hnd_gu : ¬ ((p : Int) ∣ (g : Int) ^ (2 * u)) := by
          intro hdp
          have hnat : p ∣ g ^ (2 * u) := by
            rw [← Int.natCast_pow] at hdp; exact Int.ofNat_dvd.mp hdp
          have hpow_dvd : ∀ t, p ∣ g ^ t → p ∣ g := by
            intro t; induction t with
            | zero => intro h0; rw [Nat.pow_zero] at h0; have := Nat.le_of_dvd (by omega) h0; omega
            | succ t' iht =>
              intro h0; rw [Nat.pow_succ] at h0
              rcases prime_dvd_mul_nat hp h0 with h1 | h2
              · exact iht h1
              · exact h2
          exact hg_nd (hpow_dvd _ hnat)
        rcases prime_dvd_mul_int hp hdvd with h1 | h2
        · exact hnd_gu h1
        · have hmod : (g ^ (2 * (v - u))) % p = 1 := by
            have hc : ((g : Int) ^ (2 * (v - u))) ≡ 1 [MOD p] := h2
            rw [← Int.natCast_pow, cong_nat_one_iff hp.1] at hc
            exact hc
          exact hg_ord_nat.2 (2 * (v - u)) (by omega) (by omega) hmod
      by_cases hlt : a < b
      · exact hord_contra a b hlt hb heq
      · exact hord_contra b a (by omega) ha heq.symm
  have hh_bij : ((List.range m).map h).Perm R :=
    perm_map_of_bij List.nodup_range hR_nd hh_maps hh_inj (by simp [R, qrList_length, m])
  have hτ_maps : ∀ a ∈ List.range m, τ a ∈ List.range m := fun a _ =>
    List.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hτ_inj : ∀ a ∈ List.range m, ∀ b ∈ List.range m, τ a = τ b → a = b := by
    intro a ha b hb heq
    rw [List.mem_range] at ha hb
    dsimp [τ] at heq
    by_cases haq : a ≤ 2 * k
    · by_cases hbq : b ≤ 2 * k
      · have h1 : (2 * a) % m = 2 * a := Nat.mod_eq_of_lt (by omega)
        have h2 : (2 * b) % m = 2 * b := Nat.mod_eq_of_lt (by omega)
        omega
      · have h1 : (2 * a) % m = 2 * a := Nat.mod_eq_of_lt (by omega)
        have h2 : (2 * b) % m = 2 * b - m := by
          have : 2 * b = m + (2 * b - m) := by omega
          conv => lhs; rw [this]
          rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
        omega
    · by_cases hbq : b ≤ 2 * k
      · have h1 : (2 * a) % m = 2 * a - m := by
          have : 2 * a = m + (2 * a - m) := by omega
          conv => lhs; rw [this]
          rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
        have h2 : (2 * b) % m = 2 * b := Nat.mod_eq_of_lt (by omega)
        omega
      · have h1 : (2 * a) % m = 2 * a - m := by
          have : 2 * a = m + (2 * a - m) := by omega
          conv => lhs; rw [this]
          rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
        have h2 : (2 * b) % m = 2 * b - m := by
          have : 2 * b = m + (2 * b - m) := by omega
          conv => lhs; rw [this]
          rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
        omega
  have hτ_bij : ((List.range m).map τ).Perm (List.range m) :=
    perm_map_of_bij List.nodup_range List.nodup_range hτ_maps hτ_inj rfl
  have hconj : ∀ a ∈ List.range m, h (τ a) = σ (h a) := by
    intro a _
    dsimp [h, τ, σ]
    rw [hpow_w ((2 * a) % m), hpow_w a, ← Nat.pow_mod (g ^ (2 * a)) 2 p, ← Nat.pow_mul]
    -- Show g ^ (2 * ((2 * a) % m)) % p = g ^ (2 * a * 2) % p using g^(p-1) ≡ 1 (mod p)
    have hdiv : 2 * a = m * ((2 * a) / m) + (2 * a) % m := (Nat.div_add_mod (2 * a) m).symm
    have hexp : 2 * a * 2 = (p - 1) * ((2 * a) / m) + 2 * ((2 * a) % m) := by
      have : 2 * m = p - 1 := by omega
      calc 2 * a * 2 = 2 * (2 * a) := Nat.mul_comm _ _
        _ = 2 * (m * ((2 * a) / m) + (2 * a) % m) := by rw [← hdiv]
        _ = (2 * m) * ((2 * a) / m) + 2 * ((2 * a) % m) := by rw [Nat.mul_add, ← Nat.mul_assoc]
        _ = (p - 1) * ((2 * a) / m) + 2 * ((2 * a) % m) := by rw [this]
    have hcalc : g ^ (2 * ((2 * a) % m)) % p = g ^ (2 * a * 2) % p := by
      calc g ^ (2 * ((2 * a) % m)) % p
          = (1 * g ^ (2 * ((2 * a) % m))) % p := by rw [Nat.one_mul]
        _ = ((g ^ (p - 1) % p) ^ ((2 * a) / m) * g ^ (2 * ((2 * a) % m))) % p := by
              rw [hg_ord_nat.1, Nat.one_pow]
        _ = (g ^ ((p - 1) * ((2 * a) / m)) * g ^ (2 * ((2 * a) % m))) % p := by
              rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.pow_mul, ← Nat.mul_mod]
        _ = g ^ (2 * a * 2) % p := by rw [← Nat.pow_add, ← hexp]
    exact hcalc
  have hσ_par : invUnord R σ % 2 = invCountFn (List.range m) τ % 2 :=
    invUnord_conj_parity List.nodup_range (pairwise_lt_range m) hh_bij hτ_bij hh_inj hτ_inj hσ_inj hconj
  have hτ_cnt : invCountFn (List.range m) τ = (2 * k) * (2 * k + 1) / 2 := by
    dsimp [τ]; rw [hm_eq]; exact invCountFn_dbl_mod_odd (2 * k)
  have hτ_par : invCountFn (List.range m) τ % 2 = k % 2 := by
    rw [hτ_cnt]
    have hdiv2 : (2 * k) * (2 * k + 1) / 2 = k * (2 * k + 1) := by
      rw [show (2 * k) * (2 * k + 1) = 2 * (k * (2 * k + 1)) by rw [Nat.mul_assoc]]
      exact Nat.mul_div_right _ (by omega)
    rw [hdiv2]
    have : k * (2 * k + 1) = 2 * (k * k) + k := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    omega
  omega

/-! ### Section 2: Paley Difference Set and `P(X)^2 ≡ p^(2k) (mod Φ_p(X))` -/

/-- The polynomial `P(X) = ∏_{1 ≤ i < j ≤ (p-1)/2} (X^{r_j} - X^{r_i})`, where `r_i = i^2 mod p`. -/
def polyP (p : Nat) : List Int :=
  polyListProd ((orderedPairs (halfRange p)).map (fun ij =>
    polySub (polyMonomial 1 (ij.2 ^ 2 % p)) (polyMonomial 1 (ij.1 ^ 2 % p))))

theorem sum_qrList_dvd_p {p : Nat} (hp : IsPrime p) (hp8 : p % 8 = 3) (hp11 : p ≥ 11) :
    p ∣ listSumNat (qrList p) := by
  have hodd : p % 2 = 1 := by omega
  let R := qrList p
  have h4_mem : 4 % p ∈ R := by
    have h2 : 2 ∈ halfRange p := mem_halfRange.mpr ⟨by omega, by omega⟩
    exact List.mem_map.mpr ⟨2, h2, by simp⟩
  have h4_eq : 4 % p = 4 := Nat.mod_eq_of_lt (by omega)
  have hmaps : ∀ r ∈ R, (4 * r) % p ∈ R := fun r hr => by
    have := mul_mem_qrList hp hodd h4_mem hr
    rwa [h4_eq] at this
  have hinj : ∀ r ∈ R, ∀ s ∈ R, (4 * r) % p = (4 * s) % p → r = s := by
    intro r hr s hs heq
    have hrb := mem_qrList_bounds hp hr
    have hsb := mem_qrList_bounds hp hs
    have hcong : (4 : Int) * (r : Int) ≡ (4 : Int) * (s : Int) [MOD p] := by
      unfold Cong
      have h1 : ((4 * r % p : Nat) : Int) = ((4 * s % p : Nat) : Int) := congrArg _ heq
      rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_mul, Int.natCast_mul] at h1
      exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1)
    have hfac : (p : Int) ∣ (4 : Int) * ((r : Int) - (s : Int)) := by
      unfold Cong at hcong
      rw [Int.mul_sub]; exact hcong
    rcases prime_dvd_mul_int hp hfac with h4d | hsub
    · exfalso
      have h4n : p ∣ 4 := Int.ofNat_dvd.mp h4d
      have hle : p ≤ 4 := Nat.le_of_dvd (by omega) h4n
      omega
    · rcases hsub with ⟨t, ht⟩
      by_cases ht0 : t = 0
      · rw [ht0, Int.mul_zero] at ht; omega
      · by_cases htpos : t ≥ 1
        · have : (p : Int) * t ≥ (p : Int) * 1 := Int.mul_le_mul_of_nonneg_left htpos (by omega)
          rw [Int.mul_one] at this; omega
        · have : (p : Int) * t ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          rw [Int.mul_neg_one] at this; omega
  have hperm : (R.map (fun r => (4 * r) % p)).Perm R :=
    perm_map_of_bij (qrList_nodup hp hodd) (qrList_nodup hp hodd) hmaps hinj rfl
  have hsum_eq : listSumNat (R.map (fun r => (4 * r) % p)) = listSumNat R :=
    listSumNat_perm hperm
  have hsum_mod : ∀ L : List Nat, listSumNat (L.map (fun r => (4 * r) % p)) % p = (4 * listSumNat L) % p := by
    intro L; induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, listSumNat_cons, Nat.mul_add]
      rw [Nat.add_mod, Nat.mod_mod, ih, ← Nat.add_mod]
  have hmod : listSumNat R % p = (4 * listSumNat R) % p := by
    conv => lhs; rw [← hsum_eq]
    exact hsum_mod R
  have h3dvd : p ∣ 3 * listSumNat R := by
    have hsub : 4 * listSumNat R = listSumNat R + 3 * listSumNat R := by omega
    rw [hsub] at hmod
    have h1 : (listSumNat R + 3 * listSumNat R) % p = (listSumNat R % p + (3 * listSumNat R) % p) % p := Nat.add_mod _ _ _
    rw [h1] at hmod
    have hlt1 : listSumNat R % p < p := Nat.mod_lt _ (by omega)
    have hlt2 : (3 * listSumNat R) % p < p := Nat.mod_lt _ (by omega)
    have h0 : (3 * listSumNat R) % p = 0 := by
      by_cases hsum : listSumNat R % p + (3 * listSumNat R) % p < p
      · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
      · have hsub2 : (listSumNat R % p + (3 * listSumNat R) % p) % p =
            listSumNat R % p + (3 * listSumNat R) % p - p := by
          have : listSumNat R % p + (3 * listSumNat R) % p =
              p + (listSumNat R % p + (3 * listSumNat R) % p - p) := by omega
          conv => lhs; rw [this]
          rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
        rw [hsub2] at hmod; omega
    exact Nat.dvd_of_mod_eq_zero h0
  rcases prime_dvd_mul_nat hp h3dvd with h3 | hS
  · exfalso; have := Nat.le_of_dvd (by omega) h3; omega
  · exact hS

/-- Paley difference count: number of `r ∈ qrList p` such that `(r + d) % p ∈ qrList p`. -/
def paleyCount (p d : Nat) : Nat :=
  ((qrList p).filter (fun r => decide ((r + d) % p ∈ qrList p))).length

theorem paleyCount_eq {p : Nat} (hp : IsPrime p) (hp8 : p % 8 = 3) (hp11 : p ≥ 11) :
    ∀ d ∈ nzRange p, paleyCount p d = 2 * ((p - 3) / 8) := by
  have hodd : p % 2 = 1 := by omega
  have hp4 : p % 4 = 3 := by omega
  let R := qrList p
  have hR_nd : R.Nodup := qrList_nodup hp hodd
  -- Helper: multiplication by any c ∈ R is a bijection on R
  have hmul_bij : ∀ c ∈ R,
      (∀ r ∈ R, (c * r) % p ∈ R) ∧
      (∀ r ∈ R, ∀ s ∈ R, (c * r) % p = (c * s) % p → r = s) ∧
      (R.map (fun r => (c * r) % p)).Perm R := by
    intro c hc
    have hcb := mem_qrList_bounds hp hc
    have hmaps : ∀ r ∈ R, (c * r) % p ∈ R := fun r hr => mul_mem_qrList hp hodd hc hr
    have hinj : ∀ r ∈ R, ∀ s ∈ R, (c * r) % p = (c * s) % p → r = s := by
      intro r hr s hs heq
      have hrb := mem_qrList_bounds hp hr
      have hsb := mem_qrList_bounds hp hs
      have hcong : (c : Int) * (r : Int) ≡ (c : Int) * (s : Int) [MOD p] := by
        unfold Cong
        have h1 : ((c * r % p : Nat) : Int) = ((c * s % p : Nat) : Int) := congrArg _ heq
        rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_mul, Int.natCast_mul] at h1
        exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1)
      have hfac : (p : Int) ∣ (c : Int) * ((r : Int) - (s : Int)) := by
        unfold Cong at hcong; rw [Int.mul_sub]; exact hcong
      rcases prime_dvd_mul_int hp hfac with hcd | hsub
      · exfalso; exact prime_not_dvd_of_lt hcb.1 hcb.2 hcd
      · rcases hsub with ⟨t, ht⟩
        by_cases ht0 : t = 0
        · rw [ht0, Int.mul_zero] at ht; omega
        · by_cases htpos : t ≥ 1
          · have : (p : Int) * t ≥ (p : Int) * 1 := Int.mul_le_mul_of_nonneg_left htpos (by omega)
            rw [Int.mul_one] at this; omega
          · have : (p : Int) * t ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            rw [Int.mul_neg_one] at this; omega
    exact ⟨hmaps, hinj, perm_map_of_bij hR_nd hR_nd hmaps hinj rfl⟩
  -- Helper: (c * x) % p ∈ R ↔ x % p ∈ R for c ∈ R and p ∤ x
  have hmul_mem_iff : ∀ c ∈ R, ∀ x, (c * x) % p ∈ R ↔ x % p ∈ R := by
    intro c hc x
    have hcb := mem_qrList_bounds hp hc
    constructor
    · intro hcx
      have hx0 : x % p ≠ 0 := by
        intro h0
        have : (c * x) % p = 0 := by rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
        have := (mem_qrList_bounds hp hcx).1; omega
      have hxlt : x % p < p := Nat.mod_lt _ (by omega)
      have hmem_nz : x % p ∈ nzRange p := mem_nzRange.mpr ⟨by omega, by omega⟩
      rcases qrList_or_neg_mem hp hp4 hmem_nz with h1 | h2
      · exact h1
      · exfalso
        have hmul_neg := mul_mem_qrList hp hodd hc h2
        have heq_neg : (c * (p - x % p)) % p = p - (c * x) % p := by
          have hcx_b := mem_qrList_bounds hp hcx
          have hadd : (c * (p - x % p) + c * (x % p)) % p = 0 := by
            rw [← Nat.mul_add, show p - x % p + x % p = p by omega, Nat.mul_mod_left]
          have hcx_eq : (c * (x % p)) % p = (c * x) % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          rw [Nat.add_mod, hcx_eq] at hadd
          have hlt := Nat.mod_lt (c * (p - x % p)) (by omega : p > 0)
          by_cases hz : (c * (p - x % p)) % p = 0
          · rw [hz, Nat.zero_add, Nat.mod_eq_of_lt hcx_b.2] at hadd; omega
          · have hsum : (c * (p - x % p)) % p + (c * x) % p = p := by
              by_cases hltp : (c * (p - x % p)) % p + (c * x) % p < p
              · rw [Nat.mod_eq_of_lt hltp] at hadd; omega
              · have hsub : ((c * (p - x % p)) % p + (c * x) % p) % p =
                    (c * (p - x % p)) % p + (c * x) % p - p := by
                  have : (c * (p - x % p)) % p + (c * x) % p =
                      p + ((c * (p - x % p)) % p + (c * x) % p - p) := by omega
                  conv => lhs; rw [this]
                  rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
                rw [hsub] at hadd; omega
            omega
        rw [heq_neg] at hmul_neg
        exact neg_not_mem_qrList hp hp4 hcx hmul_neg
    · intro hx
      have := mul_mem_qrList hp hodd hc hx
      rwa [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at this
  -- Property 1: paleyCount p ((c * d) % p) = paleyCount p d for c ∈ R
  have hmul_invar : ∀ c ∈ R, ∀ d, paleyCount p ((c * d) % p) = paleyCount p d := by
    intro c hc d
    unfold paleyCount
    rcases hmul_bij c hc with ⟨_, _, hperm⟩
    rw [← (hperm.filter _).length_eq, List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro r _
    simp only [Function.comp_def]
    have hmod_eq : ((c * r) % p + (c * d) % p) % p = (c * (r + d)) % p := by
      rw [← Nat.add_mod, ← Nat.mul_add]
    rw [hmod_eq]
    by_cases h : (r + d) % p ∈ R
    · have h' : (c * (r + d)) % p ∈ R := (hmul_mem_iff c hc (r + d)).mpr h
      dsimp only [R] at h h'; simp [h, h']
    · have h' : (c * (r + d)) % p ∉ R := fun h1 => h ((hmul_mem_iff c hc (r + d)).mp h1)
      dsimp only [R] at h h'; simp [h, h']
  -- Property 2: paleyCount p (p - d) = paleyCount p d for d ∈ nzRange p
  have hneg_invar : ∀ d ∈ nzRange p, paleyCount p (p - d) = paleyCount p d := by
    intro d hd
    rw [mem_nzRange] at hd
    unfold paleyCount
    let S1 := R.filter (fun r => decide ((r + d) % p ∈ R))
    let S2 := R.filter (fun s => decide ((s + (p - d)) % p ∈ R))
    have hperm : (S1.map (fun r => (r + d) % p)).Perm S2 := by
      apply perm_of_nodup_mem_iff
      · apply nodup_map_of_injOn (hR_nd.filter _)
        intro a ha b hb heq
        have ha' := mem_qrList_bounds hp (List.mem_filter.mp ha).1
        have hb' := mem_qrList_bounds hp (List.mem_filter.mp hb).1
        have hstep : ∀ x, x < p → ((x + d) % p + (p - d)) % p = x := fun x hx => by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show x + d + (p - d) = x + p by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        have h1 := hstep a ha'.2
        have h2 := hstep b hb'.2
        rw [heq] at h1; omega
      · exact hR_nd.filter _
      · intro s
        simp only [List.mem_map, S1, S2, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨r, ⟨hr, hrs⟩, rfl⟩
          have hrb := mem_qrList_bounds hp hr
          have hback : ((r + d) % p + (p - d)) % p = r := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show r + d + (p - d) = r + p by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hrb.2]
          exact ⟨hrs, by rw [hback]; exact hr⟩
        · rintro ⟨hs, hsr⟩
          have hsb := mem_qrList_bounds hp hs
          have hfwd : ((s + (p - d)) % p + d) % p = s := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show s + (p - d) + d = s + p by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hsb.2]
          exact ⟨(s + (p - d)) % p, ⟨hsr, by rw [hfwd]; exact hs⟩, hfwd⟩
    have hlen := hperm.length_eq.symm
    rw [List.length_map] at hlen
    exact hlen
  -- Therefore paleyCount p d = paleyCount p 1 for every d ∈ nzRange p!
  have hconst : ∀ d ∈ nzRange p, paleyCount p d = paleyCount p 1 := by
    intro d hd
    have hdb := mem_nzRange.mp hd
    rcases qrList_or_neg_mem hp hp4 hd with h1 | h2
    · have := hmul_invar d h1 1
      rwa [Nat.mul_one, Nat.mod_eq_of_lt (by omega)] at this
    · rw [← hneg_invar d hd]
      have := hmul_invar (p - d) h2 1
      rwa [Nat.mul_one, Nat.mod_eq_of_lt (by omega)] at this
  -- Double-count pairs (r, s) ∈ R × R with r ≠ s!
  let allPairs := R.flatMap (fun r => (R.filter (fun s => decide (s ≠ r))).map (fun s => (r, s)))
  have hlen_all : allPairs.length = R.length * (R.length - 1) := by
    have hgen : ∀ L : List Nat, (∀ r ∈ L, r ∈ R) →
        (L.flatMap (fun r => (R.filter (fun s => decide (s ≠ r))).map (fun s => (r, s)))).length =
          L.length * (R.length - 1) := by
      intro L hL
      induction L with
      | nil => simp
      | cons r rs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
        have hr := hL r (by simp)
        have hlen_f : (R.filter (fun s => decide (s ≠ r))).length = R.length - 1 := by
          have hp_r : R.Perm (r :: R.erase r) := List.perm_cons_erase hr
          have hnd_er : r ∉ R.erase r := by
            have := hR_nd.perm hp_r
            exact (List.nodup_cons.mp this).1
          have hf_eq : ((r :: R.erase r).filter (fun s => decide (s ≠ r))) = R.erase r := by
            simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [List.filter_eq_self]
            intro s hs; exact decide_eq_true (fun hsr => hnd_er (hsr ▸ hs))
          rw [(hp_r.filter _).length_eq, hf_eq]
          have := hp_r.length_eq; simp at this; omega
        rw [hlen_f, ih (fun x hx => hL x (by simp [hx]))]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact hgen R (fun _ h => h)
  -- Group allPairs by d = (s + p - r) % p ∈ nzRange p
  have hgroup : ((nzRange p).flatMap (fun d => allPairs.filter (fun rs => decide ((rs.2 + p - rs.1) % p = d)))).length =
      allPairs.length := by
    have hgen : ∀ (P : List (Nat × Nat)), (∀ rs ∈ P, (rs.2 + p - rs.1) % p ∈ nzRange p) →
        ((nzRange p).flatMap (fun d => P.filter (fun rs => decide ((rs.2 + p - rs.1) % p = d)))).length = P.length := by
      intro P hP
      induction P with
      | nil =>
        have : ∀ D : List Nat, (D.flatMap (fun _ => ([] : List (Nat × Nat)))).length = 0 := by
          intro D; induction D with | nil => rfl | cons _ _ ihD => simpa using ihD
        exact this _
      | cons x xs ih =>
        have hx := hP x (by simp)
        have hstep : ∀ (D : List Nat), D.Nodup →
            (D.flatMap (fun d => (x :: xs).filter (fun rs => decide ((rs.2 + p - rs.1) % p = d)))).length =
              (if (x.2 + p - x.1) % p ∈ D then 1 else 0) +
              (D.flatMap (fun d => xs.filter (fun rs => decide ((rs.2 + p - rs.1) % p = d)))).length := by
          intro D hD
          induction D with
          | nil => simp
          | cons d ds ihD =>
            have hd_not := (List.nodup_cons.mp hD).1
            have hds_nd := (List.nodup_cons.mp hD).2
            rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append, ihD hds_nd]
            by_cases heq : (x.2 + p - x.1) % p = d
            · have hhead : ((x :: xs).filter (fun rs => decide ((rs.2 + p - rs.1) % p = d))).length =
                  (xs.filter (fun rs => decide ((rs.2 + p - rs.1) % p = d))).length + 1 := by
                simp [heq]
              rw [hhead]; simp [heq, hd_not]; omega
            · have hhead : ((x :: xs).filter (fun rs => decide ((rs.2 + p - rs.1) % p = d))).length =
                  (xs.filter (fun rs => decide ((rs.2 + p - rs.1) % p = d))).length := by
                simp [heq]
              rw [hhead]
              by_cases hds : (x.2 + p - x.1) % p ∈ ds
              · simp [heq, hds]; omega
              · simp [heq, hds]
        rw [hstep (nzRange p) (nodup_nzRange p), ih (fun y hy => hP y (by simp [hy]))]
        simp [hx]; omega
    exact hgen allPairs (fun rs hrs => by
      rcases List.mem_flatMap.mp hrs with ⟨r, hr, hrs'⟩
      rcases List.mem_map.mp hrs' with ⟨s, hs, rfl⟩
      rcases List.mem_filter.mp hs with ⟨hsR, hne⟩
      have hrb := mem_qrList_bounds hp hr
      have hsb := mem_qrList_bounds hp hsR
      have hne' : s ≠ r := of_decide_eq_true hne
      rw [mem_nzRange]; dsimp only
      have hltp : (s + p - r) % p < p := Nat.mod_lt _ (by omega)
      refine ⟨?_, by omega⟩
      by_cases hlt : r < s
      · have : (s + p - r) % p = s - r := by
          have h1 : s + p - r = p + (s - r) := by omega
          rw [h1, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
        omega
      · have : (s + p - r) % p = s + p - r := Nat.mod_eq_of_lt (by omega)
        omega)
  -- For each d ∈ nzRange p, (allPairs.filter (fun rs => (rs.2 + p - rs.1) % p = d)).length = paleyCount p d
  have hfiber : ∀ d ∈ nzRange p,
      (allPairs.filter (fun rs => decide ((rs.2 + p - rs.1) % p = d))).length = paleyCount p d := by
    intro d hd
    have hdb := mem_nzRange.mp hd
    unfold paleyCount
    let F1 := allPairs.filter (fun rs => decide ((rs.2 + p - rs.1) % p = d))
    let F2 := R.filter (fun r => decide ((r + d) % p ∈ R))
    have hall_nd : allPairs.Nodup := by
      have hgen : ∀ L : List Nat, L.Nodup →
          (L.flatMap (fun r => (R.filter (fun s => decide (s ≠ r))).map (fun s => (r, s)))).Nodup := by
        intro L hL
        induction L with
        | nil => simp
        | cons r rs ih =>
          have hr_not := (List.nodup_cons.mp hL).1
          have hrs_nd := (List.nodup_cons.mp hL).2
          rw [List.flatMap_cons, List.nodup_append]
          refine ⟨nodup_map_of_injOn (hR_nd.filter _) (fun a _ b _ h => by injection h), ih hrs_nd, ?_⟩
          intro x hx y hy hxy
          subst hxy
          rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
          rcases List.mem_flatMap.mp hy with ⟨r', hr', hy'⟩
          rcases List.mem_map.mp hy' with ⟨s', _, heq⟩
          injection heq with hrr' _
          exact hr_not (hrr' ▸ hr')
      exact hgen R hR_nd
    have hperm : (F2.map (fun r => (r, (r + d) % p))).Perm F1 := by
      apply perm_of_nodup_mem_iff
      · exact nodup_map_of_injOn (hR_nd.filter _) (fun a _ b _ h => by injection h)
      · exact hall_nd.filter _
      · intro rs
        simp only [List.mem_map, F1, F2, List.mem_filter, decide_eq_true_eq, allPairs, List.mem_flatMap]
        constructor
        · rintro ⟨r, ⟨hr, hrs⟩, rfl⟩
          have hrb := mem_qrList_bounds hp hr
          have hne : (r + d) % p ≠ r := by
            intro heq
            by_cases hlt : r + d < p
            · rw [Nat.mod_eq_of_lt hlt] at heq; omega
            · have : (r + d) % p = r + d - p := by
                have : r + d = p + (r + d - p) := by omega
                conv => lhs; rw [this]
                rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
              omega
          refine ⟨⟨r, hr, (r + d) % p, ⟨hrs, hne⟩, rfl⟩, ?_⟩
          by_cases hlt : r + d < p
          · rw [Nat.mod_eq_of_lt hlt, show r + d + p - r = p + d by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          · have hmod : (r + d) % p = r + d - p := by
              have : r + d = p + (r + d - p) := by omega
              conv => lhs; rw [this]
              rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
            rw [hmod, show r + d - p + p - r = d by omega, Nat.mod_eq_of_lt (by omega)]
        · rintro ⟨⟨r, hr, s, ⟨hs, hne⟩, rfl⟩, hdiff⟩
          have hrb := mem_qrList_bounds hp hr
          have hsb := mem_qrList_bounds hp hs
          have hs_eq : (r + d) % p = s := by
            rw [← hdiff, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show r + (s + p - r) = s + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hsb.2]
          exact ⟨r, ⟨hr, hs_eq.symm ▸ hs⟩, by rw [hs_eq]⟩
    have hlen := hperm.length_eq.symm
    rw [List.length_map] at hlen
    exact hlen
  -- Sum over d ∈ nzRange p gives (p - 1) * paleyCount p 1 = m * (m - 1)
  have hflat_len : ∀ (D : List Nat) (f : Nat → List (Nat × Nat)),
      (D.flatMap f).length = listSumNat (D.map (fun d => (f d).length)) := by
    intro D f; induction D with | nil => rfl | cons d ds ih => simp [List.flatMap_cons, ih]
  rw [hflat_len, hlen_all] at hgroup
  have hmap_const : (nzRange p).map (fun d => (allPairs.filter (fun rs => decide ((rs.2 + p - rs.1) % p = d))).length) =
      (nzRange p).map (fun _ => paleyCount p 1) :=
    List.map_congr_left (fun d hd => (hfiber d hd).trans (hconst d hd))
  rw [hmap_const] at hgroup
  have hsum_const : ∀ (L : List Nat) (c : Nat), listSumNat (L.map (fun _ => c)) = L.length * c := by
    intro L c; induction L with
    | nil => simp
    | cons _ xs ih => simp [ih, Nat.add_mul]; omega
  rw [hsum_const] at hgroup
  have hlen_nz : (nzRange p).length = p - 1 := by simp [nzRange]
  have hlen_R : R.length = (p - 1) / 2 := qrList_length p
  rw [hlen_nz, hlen_R] at hgroup
  -- (p - 1) * paleyCount p 1 = ((p - 1) / 2) * ((p - 1) / 2 - 1)
  intro d hd
  rw [hconst d hd]
  let k := (p - 3) / 8
  have hp_eq : p - 1 = 2 * (4 * k + 1) := by omega
  have hm_eq : (p - 1) / 2 = 4 * k + 1 := by omega
  rw [hm_eq, hp_eq] at hgroup
  have hmul : (4 * k + 1) * (2 * paleyCount p 1) = (4 * k + 1) * (4 * k) := by
    have hsw : 2 * (4 * k + 1) * paleyCount p 1 = (4 * k + 1) * (2 * paleyCount p 1) := by
      rw [Nat.mul_comm 2 (4 * k + 1), Nat.mul_assoc]
    rw [hsw, show 4 * k + 1 - 1 = 4 * k by omega] at hgroup
    exact hgroup
  have hcancel := Nat.eq_of_mul_eq_mul_left (by omega : 4 * k + 1 > 0) hmul
  omega

/-! ### Section 2b: `∏_{d=1}^{p-1} (1 - X^d) ≡ p (mod Φ_p(X))` -/

/-- Evaluation of a polynomial `F(Z) ∈ (ℤ[X])[Z]` at `a ∈ ℤ[X]`. -/
def rEval : List (List Int) → List Int → List Int
  | [], _ => []
  | c :: cs, a => polyAddInt c (polyMul a (rEval cs a))

/-- Synthetic quotient `G(Z)` satisfying `F(Z) - F(a) = (Z - a) * G(Z)`. -/
def rQuotLinear (a : List Int) : List (List Int) → List (List Int)
  | [] => []
  | [_] => []
  | _ :: cs => rEval cs a :: rQuotLinear a cs

theorem rQuotLinear_length (a : List Int) (F : List (List Int)) :
    (rQuotLinear a F).length = F.length - 1 := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons c2 cs2 =>
      simp only [rQuotLinear, List.length_cons, Nat.add_sub_cancel] at ih ⊢
      omega

/-- Fundamental identity: `F(b) - F(a) = (b - a) * (rQuotLinear a F)(b)` identically in `ℤ[X]`. -/
theorem rEval_sub_eq_mul_rQuotLinear (a b : List Int) (F : List (List Int)) :
    PolyEq (polySub (rEval F b) (rEval F a))
      (polyMul (polySub b a) (rEval (rQuotLinear a F) b)) := by
  induction F with
  | nil =>
    intro k; simp only [rEval, rQuotLinear]
    rw [polyMul_zero_right _ k, coeff_sub]; simp
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [rEval, rQuotLinear]
      intro k
      rw [coeff_sub, coeff_add, coeff_add, polyMul_zero_right b k, polyMul_zero_right a k,
          polyMul_zero_right _ k, coeff_nil, Int.add_zero, Int.sub_self]
    | cons c2 cs2 =>
      simp only [rQuotLinear]
      have h1 : rEval (c :: c2 :: cs2) b = polyAddInt c (polyMul b (rEval (c2 :: cs2) b)) := rfl
      have h2 : rEval (c :: c2 :: cs2) a = polyAddInt c (polyMul a (rEval (c2 :: cs2) a)) := rfl
      have h3 : rEval (rEval (c2 :: cs2) a :: rQuotLinear a (c2 :: cs2)) b =
          polyAddInt (rEval (c2 :: cs2) a) (polyMul b (rEval (rQuotLinear a (c2 :: cs2)) b)) := rfl
      rw [h1, h2, h3]
      let Eb := rEval (c2 :: cs2) b
      let Ea := rEval (c2 :: cs2) a
      let Gb := rEval (rQuotLinear a (c2 :: cs2)) b
      have hrhs1 := polyMul_add_left (polySub b a) Ea (polyMul b Gb)
      have hrhs2 : PolyEq (polyMul (polySub b a) (polyMul b Gb)) (polyMul b (polySub Eb Ea)) :=
        polyEq_trans (polyEq_symm (polyMul_assoc (polySub b a) b Gb))
          (polyEq_trans (polyMul_congr (polyMul_comm (polySub b a) b) (polyEq_refl Gb))
            (polyEq_trans (polyMul_assoc b (polySub b a) Gb)
              (polyMul_congr (polyEq_refl b) (polyEq_symm ih))))
      have hrhs3 := polyMul_sub_right b a Ea
      have hrhs4 := polyMul_sub_left b Eb Ea
      intro k
      have e1 := hrhs1 k; have e2 := hrhs2 k; have e3 := hrhs3 k; have e4 := hrhs4 k
      dsimp only [Eb, Ea, Gb] at e1 e2 e3 e4
      rw [e1, coeff_add, e2, e3, e4, coeff_sub, coeff_add, coeff_add, coeff_sub, coeff_sub]
      omega

/-- Leading-coefficient preservation of `rQuotLinear` up to `PolyEq`. -/
theorem rQuotLinear_getLast_polyEq (a : List Int) (F : List (List Int)) :
    ∀ h : F.length ≥ 2,
      PolyEq ((rQuotLinear a F).getLast (by intro he; have := congrArg List.length he; rw [rQuotLinear_length] at this; simp at this; omega))
        (F.getLast (by intro he; subst he; simp at h)) := by
  induction F with
  | nil => intro h; simp at h
  | cons c cs ih =>
    intro h
    cases cs with
    | nil => simp at h
    | cons c2 cs2 =>
      cases cs2 with
      | nil =>
        intro k
        simp only [rQuotLinear, rEval, List.getLast_singleton, List.getLast_cons_cons]
        rw [coeff_add, polyMul_zero_right a k, coeff_nil, Int.add_zero]
      | cons c3 cs3 =>
        have hsub : (c2 :: c3 :: cs3).length ≥ 2 := by simp
        have hih := ih hsub
        have hne_q : rQuotLinear a (c2 :: c3 :: cs3) ≠ [] := by
          intro he; have := congrArg List.length he; rw [rQuotLinear_length] at this; simp at this
        have hl1 : (rQuotLinear a (c :: c2 :: c3 :: cs3)).getLast
            (by intro he; have := congrArg List.length he; rw [rQuotLinear_length] at this; simp at this) =
            (rQuotLinear a (c2 :: c3 :: cs3)).getLast hne_q := by
          simp only [rQuotLinear]
          exact List.getLast_cons hne_q
        rw [hl1]
        exact hih

/-- Over the integral domain `ℤ[X] / (Φ_p(X))`, a monic polynomial `F(Z)` of degree `d`
    vanishing at `d` pairwise distinct roots `a_1, ..., a_d` satisfies
    `F(b) ≡ ∏ (b - a_i) (mod Φ_p(X))` for every `b ∈ ℤ[X]`. -/
theorem rEval_prod_roots_mod_phiP {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    (roots : List (List Int))
    (hdist : roots.Pairwise (fun a b => ¬ PolyDvd (phiP p) (polySub b a))) :
    ∀ (F : List (List Int)) (hlen : F.length = roots.length + 1),
      PolyEq (F.getLast (by intro h; subst h; simp at hlen)) [1] →
      (∀ a ∈ roots, PolyDvd (phiP p) (rEval F a)) →
      ∀ b : List Int, PolyMod (phiP p) (rEval F b) (polyListProd (roots.map (fun a => polySub b a))) := by
  induction roots with
  | nil =>
    intro F hlen hlast _ b
    cases F with
    | nil => simp at hlen
    | cons c cs =>
      cases cs with
      | nil =>
        simp only [List.map_nil, polyListProd, rEval]
        simp only [List.getLast_singleton] at hlast
        apply polyMod_of_polyEq
        intro k
        rw [coeff_add, polyMul_zero_right b k, coeff_nil, Int.add_zero, hlast k]
      | cons _ _ => simp at hlen
  | cons a rs ih =>
    intro F hlen hlast hroots b
    have hpw := List.pairwise_cons.mp hdist
    have hFge2 : F.length ≥ 2 := by simp at hlen; omega
    let G := rQuotLinear a F
    have hGlen : G.length = rs.length + 1 := by
      dsimp [G]; rw [rQuotLinear_length, hlen]; simp
    have hGlast : PolyEq (G.getLast (by intro h; rw [h] at hGlen; simp at hGlen)) [1] :=
      polyEq_trans (rQuotLinear_getLast_polyEq a F hFge2) hlast
    have hFa : PolyDvd (phiP p) (rEval F a) := hroots a (by simp)
    have hGroots : ∀ r ∈ rs, PolyDvd (phiP p) (rEval G r) := by
      intro r hr
      have hFr : PolyDvd (phiP p) (rEval F r) := hroots r (by simp [hr])
      have hsub : PolyDvd (phiP p) (polySub (rEval F r) (rEval F a)) := polyDvd_sub hFr hFa
      have hmul : PolyDvd (phiP p) (polyMul (polySub r a) (rEval G r)) :=
        polyDvd_congr (rEval_sub_eq_mul_rQuotLinear a r F) hsub
      rcases phiP_prime hp hodd hmul with h1 | h2
      · exact absurd h1 (hpw.1 r hr)
      · exact h2
    have hGb := ih hpw.2 G hGlen hGlast hGroots b
    have hmul_mod := polyMod_mul (polyMod_refl (phiP p) (polySub b a)) hGb
    have hsub_mod : PolyMod (phiP p) (polySub (rEval F b) (rEval F a))
        (polyListProd ((a :: rs).map (fun r => polySub b r))) := by
      simp only [List.map_cons, polyListProd]
      exact polyMod_trans (polyMod_of_polyEq (rEval_sub_eq_mul_rQuotLinear a b F)) hmul_mod
    -- Since Φ_p ∣ rEval F a, rEval F b ≡ rEval F b - rEval F a [MOD Φ_p]
    have hfb_mod : PolyMod (phiP p) (rEval F b) (polySub (rEval F b) (rEval F a)) := by
      unfold PolyMod
      have heq : PolyEq (polySub (rEval F b) (polySub (rEval F b) (rEval F a))) (rEval F a) := fun k => by
        rw [coeff_sub, coeff_sub]; omega
      exact polyDvd_congr (polyEq_symm heq) hFa
    exact polyMod_trans hfb_mod hsub_mod

/-- `Φ_p(X)` does not divide `X^d - 1` for `1 ≤ d < p`. -/
theorem not_phiP_dvd_x_pow_sub_one {p d : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    (hd1 : 1 ≤ d) (hd2 : d < p) :
    ¬ PolyDvd (phiP p) (polySub (polyMonomial 1 d) [1]) := by
  intro ⟨Q, hQ⟩
  have hp_ge : p ≥ 3 := by have := hp.1; omega
  have hphi := phiP_deg_lead (p := p) (by omega)
  have hxd_deg : ¬ PolyZero (polySub (polyMonomial 1 d) [1]) ∧
      polyDeg (polySub (polyMonomial 1 d) [1]) = d ∧
      polyLead (polySub (polyMonomial 1 d) [1]) = 1 := by
    have h := polyDeg_eq_of_coeff (P := polySub (polyMonomial 1 d) [1]) (d := d)
      (by rw [coeff_sub, coeff_monomial]; have h0 : coeff [1] d = 0 := by cases d with | zero => omega | succ _ => rfl
          rw [h0]; simp)
      (fun k hk => by
        rw [coeff_sub, coeff_monomial]
        have hne : k ≠ d := by omega
        have h0 : coeff [1] k = 0 := by cases k with | zero => omega | succ _ => rfl
        simp [hne, h0])
    have hl : coeff (polySub (polyMonomial 1 d) [1]) d = 1 := by
      rw [coeff_sub, coeff_monomial]
      have h0 : coeff [1] d = 0 := by cases d with | zero => omega | succ _ => rfl
      rw [h0]; simp
    exact ⟨h.1, h.2.1, h.2.2.trans hl⟩
  have hQ_nz : ¬ PolyZero Q := by
    intro hQz
    have hQz_eq : PolyEq Q [] := fun k => hQz k
    have h0 : PolyZero (polySub (polyMonomial 1 d) [1]) := fun k => by
      rw [hQ k, (polyMul_congr (polyEq_refl _) hQz_eq) k, polyMul_zero_right _ k]; rfl
    exact hxd_deg.1 h0
  have hdm := polyDeg_mul hphi.1 hQ_nz
  have hdeg_eq : d = (p - 1) + polyDeg Q := by
    have h1 := (polyDeg_congr hQ).2.1
    rw [hxd_deg.2.1, hdm.2.1, hphi.2.1] at h1
    exact h1
  have hd_eq : d = p - 1 := by omega
  have hQ_deg0 : polyDeg Q = 0 := by omega
  have hQ_const : PolyEq Q [polyLead Q] := fun k => by
    cases k with
    | zero =>
      have : coeff Q (polyDeg Q) = polyLead Q := rfl
      rw [hQ_deg0] at this; exact this
    | succ k' => exact coeff_eq_zero_of_gt_deg (by omega)
  have hlead_eq : polyLead (polySub (polyMonomial 1 d) [1]) = polyLead (phiP p) * polyLead Q := by
    have h1 := (polyDeg_congr hQ).2.2
    rw [hdm.2.2] at h1; exact h1
  rw [hxd_deg.2.2, hphi.2.2, Int.one_mul] at hlead_eq
  have hQ1 : PolyEq Q [1] := polyEq_trans hQ_const (fun k => by rw [← hlead_eq])
  have h0 := hQ 0
  rw [(polyMul_congr (polyEq_refl _) hQ1) 0, polyMul_one_right (phiP p) 0,
      coeff_sub, coeff_monomial, coeff_phiP] at h0
  have hne0 : (0 : Nat) ≠ d := by omega
  have h0lt : 0 < p := by omega
  simp [hne0, h0lt] at h0

/-- `∏_{d=1}^{p-1} (1 - X^d) ≡ p (mod Φ_p(X))`. -/
theorem prod_one_sub_x_pow_mod_phiP {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    PolyMod (phiP p)
      (polyListProd ((nzRange p).map (fun d => polySub [1] (polyMonomial 1 d))))
      [(p : Int)] := by
  have hp_ge : p ≥ 3 := by have := hp.1; omega
  let F : List (List Int) := List.replicate p [1]
  let roots : List (List Int) := (nzRange p).map (fun d => polyMonomial 1 d)
  -- Helper 1: (a - 1) * rEval (replicate n [1]) a = a^n - 1
  have hgeom : ∀ (n : Nat) (a : List Int),
      PolyEq (polyMul (polySub a [1]) (rEval (List.replicate n [1]) a))
        (polySub (polyPow a n) [1]) := by
    intro n a
    induction n with
    | zero =>
      intro k
      simp only [List.replicate, rEval, polyPow]
      rw [polyMul_zero_right _ k, coeff_sub, coeff_nil, Int.sub_self]
    | succ m ih =>
      simp only [List.replicate, rEval, polyPow]
      have h1 := polyMul_add_left (polySub a [1]) [1] (polyMul a (rEval (List.replicate m [1]) a))
      have h2 := polyMul_one_right (polySub a [1])
      have h3 : PolyEq (polyMul (polySub a [1]) (polyMul a (rEval (List.replicate m [1]) a)))
          (polyMul a (polySub (polyPow a m) [1])) :=
        polyEq_trans (polyEq_symm (polyMul_assoc (polySub a [1]) a _))
          (polyEq_trans (polyMul_congr (polyMul_comm (polySub a [1]) a) (polyEq_refl _))
            (polyEq_trans (polyMul_assoc a (polySub a [1]) _)
              (polyMul_congr (polyEq_refl a) ih)))
      have h4 := polyMul_sub_left a (polyPow a m) [1]
      have h5 := polyMul_comm (polyPow a m) a
      have h6 := polyMul_one_right a
      intro k
      rw [h1 k, coeff_add, h2 k, h3 k, h4 k, coeff_sub, coeff_sub, coeff_sub, h5 k, h6 k]
      omega
  -- Helper 2: rEval (replicate n [1]) [1] = [n]
  have heval1 : ∀ (n : Nat), PolyEq (rEval (List.replicate n [1]) [1]) [(n : Int)] := by
    intro n
    induction n with
    | zero => intro k; cases k <;> rfl
    | succ m ih =>
      intro k
      simp only [List.replicate, rEval]
      rw [coeff_add, polyMul_one_left _ k, ih k]
      cases k with
      | zero => simp; omega
      | succ _ => rfl
  -- Helper 3: Φ_p does not divide X^d
  have hnot_xd : ∀ (d : Nat), ¬ PolyDvd (phiP p) (polyMonomial 1 d) := by
    intro d hd
    have hphi := phiP_deg_lead (p := p) (by omega)
    have hd_pow : PolyDvd (phiP p) (polyMonomial 1 (d * p)) := by
      -- X^(d*p) = X^d * X^(d*(p-1))
      have hsplit : PolyEq (polyMonomial 1 (d * p))
          (polyMul (polyMonomial 1 d) (polyMonomial 1 (d * (p - 1)))) := by
        have hm := polyMonomial_mul 1 1 d (d * (p - 1))
        rw [Int.one_mul, show d + d * (p - 1) = d * p by
          have : d * p = d * ((p - 1) + 1) := by congr 1; omega
          rw [this, Nat.mul_add, Nat.mul_one, Nat.add_comm]] at hm
        exact polyEq_symm hm
      exact polyDvd_congr (polyEq_symm hsplit) (polyDvd_mul_right hd _)
    have hmod : PolyMod (phiP p) (polyMonomial 1 (d * p)) [1] := by
      have hm := phiP_mod_x_pow (p := p) (by omega) (d * p)
      rw [Nat.mul_mod_left] at hm
      exact hm
    have hdvd1 : PolyDvd (phiP p) [1] := by
      have hsub := polyDvd_sub hd_pow hmod
      have heq : PolyEq (polySub (polyMonomial 1 (d * p)) (polySub (polyMonomial 1 (d * p)) [1])) [1] := fun k => by
        rw [coeff_sub, coeff_sub]; omega
      exact polyDvd_congr heq hsub
    rcases hdvd1 with ⟨Q, hQ⟩
    have h1_nz : ¬ PolyZero [1] := fun h0 => by have := h0 0; simp at this
    have hQ_nz : ¬ PolyZero Q := fun hQz => h1_nz (fun k => by
      have hQz_eq : PolyEq Q [] := fun j => hQz j
      rw [hQ k, (polyMul_congr (polyEq_refl _) hQz_eq) k, polyMul_zero_right _ k]; rfl)
    have hdm := polyDeg_mul hphi.1 hQ_nz
    have hdeg := (polyDeg_congr hQ).2.1
    have hdeg1 : polyDeg [1] = 0 := (polyDeg_eq_of_coeff (P := [1]) (d := 0) (by simp)
      (fun k hk => by cases k with | zero => omega | succ _ => rfl)).2.1
    rw [hdeg1, hdm.2.1, hphi.2.1] at hdeg
    omega
  -- Pairwise distinctness of roots
  have hdist : roots.Pairwise (fun a b => ¬ PolyDvd (phiP p) (polySub b a)) := by
    dsimp [roots]
    rw [List.pairwise_map]
    have hnz_pw : (nzRange p).Pairwise (· < ·) := by
      unfold nzRange
      rw [List.pairwise_map]
      exact (pairwise_lt_range (p - 1)).imp (fun {a b} h => by omega)
    have hnz_mem : ∀ d ∈ nzRange p, 1 ≤ d ∧ d < p := fun d hd => by
      have := mem_nzRange.mp hd; omega
    -- Prove pairwise on nzRange p using bounds
    have hgen : ∀ L : List Nat, L.Pairwise (· < ·) → (∀ d ∈ L, 1 ≤ d ∧ d < p) →
        L.Pairwise (fun d1 d2 => ¬ PolyDvd (phiP p) (polySub (polyMonomial 1 d2) (polyMonomial 1 d1))) := by
      intro L hpw hb
      induction L with
      | nil => simp
      | cons d1 ds ih =>
        rw [List.pairwise_cons] at hpw ⊢
        refine ⟨fun d2 hd2 hdvd => ?_, ih hpw.2 (fun x hx => hb x (by simp [hx]))⟩
        have hlt : d1 < d2 := hpw.1 d2 hd2
        have hb1 := hb d1 (by simp)
        have hb2 := hb d2 (by simp [hd2])
        have hfac : PolyEq (polySub (polyMonomial 1 d2) (polyMonomial 1 d1))
            (polyMul (polyMonomial 1 d1) (polySub (polyMonomial 1 (d2 - d1)) [1])) := by
          have hs := polyMul_sub_left (polyMonomial 1 d1) (polyMonomial 1 (d2 - d1)) [1]
          have hm := polyMonomial_mul 1 1 d1 (d2 - d1)
          rw [Int.one_mul, show d1 + (d2 - d1) = d2 by omega] at hm
          exact polyEq_symm (polyEq_trans hs (polySub_congr hm (polyMul_one_right _)))
        have hdvd' := polyDvd_congr hfac hdvd
        rcases phiP_prime hp hodd hdvd' with h1 | h2
        · exact hnot_xd d1 h1
        · exact not_phiP_dvd_x_pow_sub_one hp hodd (by omega) (by omega) h2
    exact hgen (nzRange p) hnz_pw hnz_mem
  -- Every root a ∈ roots is a root of F mod Φ_p
  have hroots : ∀ a ∈ roots, PolyDvd (phiP p) (rEval F a) := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨d, hd, rfl⟩
    have hdb := mem_nzRange.mp hd
    have hg := hgeom p (polyMonomial 1 d)
    have hpow_d : PolyEq (polyPow (polyMonomial 1 d) p) (polyMonomial 1 (d * p)) := by
      have hgen : ∀ n, PolyEq (polyPow (polyMonomial 1 d) n) (polyMonomial 1 (d * n)) := by
        intro n; induction n with
        | zero => intro k; cases k <;> simp [polyPow, polyMonomial]
        | succ m ihm =>
          simp only [polyPow]
          have := polyEq_trans (polyMul_congr ihm (polyEq_refl _)) (polyMonomial_mul 1 1 (d * m) d)
          simpa [Nat.mul_succ, Int.one_mul] using this
      exact hgen p
    have hmod_dp : PolyDvd (phiP p) (polySub (polyMonomial 1 (d * p)) [1]) := by
      have hm := phiP_mod_x_pow (p := p) (by omega) (d * p)
      rw [Nat.mul_mod_left] at hm
      exact hm
    have hmul_dvd : PolyDvd (phiP p) (polyMul (polySub (polyMonomial 1 d) [1]) (rEval F (polyMonomial 1 d))) :=
      polyDvd_congr (polyEq_symm (polyEq_trans hg (polySub_congr hpow_d (polyEq_refl [1])))) hmod_dp
    rcases phiP_prime hp hodd hmul_dvd with h1 | h2
    · exact absurd h1 (not_phiP_dvd_x_pow_sub_one hp hodd hdb.1 (by omega))
    · exact h2
  -- Apply rEval_prod_roots_mod_phiP at b = [1]!
  have hlen : F.length = roots.length + 1 := by
    simp [F, roots, nzRange]; omega
  have hlast : PolyEq (F.getLast (by intro h; rw [h] at hlen; simp at hlen)) [1] := by
    have hmem : F.getLast (by intro h; rw [h] at hlen; simp at hlen) ∈ F := List.getLast_mem _
    have := List.eq_of_mem_replicate hmem
    rw [this]; exact polyEq_refl [1]
  have hmain := rEval_prod_roots_mod_phiP hp hodd roots hdist F hlen hlast hroots [1]
  rw [List.map_map] at hmain
  have hmap_eq : (nzRange p).map ((fun a => polySub [1] a) ∘ fun d => polyMonomial 1 d) =
      (nzRange p).map (fun d => polySub [1] (polyMonomial 1 d)) := rfl
  rw [hmap_eq] at hmain
  exact polyMod_symm (polyMod_trans (polyMod_of_polyEq (polyEq_symm (heval1 p))) hmain)

/-! ### Section 2c: `P(X)^2 ≡ p^(2k) (mod Φ_p(X))` and `P(X) ≡ ε * p^k (mod Φ_p(X))` -/

/-- All ordered distinct pairs `(r, s)` from a list `L` (`r ≠ s`). -/
def allDistinctPairs {α : Type} [DecidableEq α] (L : List α) : List (α × α) :=
  L.flatMap (fun r => (L.filter (fun s => decide (s ≠ r))).map (fun s => (r, s)))

theorem allDistinctPairs_perm_orderedPairs {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup) :
    (allDistinctPairs L).Perm (orderedPairs L ++ (orderedPairs L).map (fun ab => (ab.2, ab.1))) := by
  apply perm_of_nodup_mem_iff
  · -- allDistinctPairs L is Nodup
    have hgen : ∀ M : List α, M.Nodup →
        (M.flatMap (fun r => (L.filter (fun s => decide (s ≠ r))).map (fun s => (r, s)))).Nodup := by
      intro M hM
      induction M with
      | nil => simp
      | cons r rs ih =>
        have hr_not := (List.nodup_cons.mp hM).1
        have hrs_nd := (List.nodup_cons.mp hM).2
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_of_injOn (hnd.filter _) (fun a _ b _ h => by injection h), ih hrs_nd, ?_⟩
        intro x hx y hy hxy; subst hxy
        rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
        rcases List.mem_flatMap.mp hy with ⟨r', hr', hy'⟩
        rcases List.mem_map.mp hy' with ⟨s', _, heq⟩
        injection heq with hrr' _
        exact hr_not (hrr' ▸ hr')
    exact hgen L hnd
  · -- orderedPairs L ++ (orderedPairs L).map swap is Nodup
    have hop_nd : ∀ M : List α, M.Nodup → (orderedPairs M).Nodup := by
      intro M hM; induction M with
      | nil => simp [orderedPairs]
      | cons x xs ih =>
        have hx := (List.nodup_cons.mp hM).1
        have hxs := (List.nodup_cons.mp hM).2
        rw [orderedPairs, List.nodup_append]
        refine ⟨nodup_map_of_injOn hxs (fun a _ b _ h => by injection h), ih hxs, ?_⟩
        intro a ha b hb hab; subst hab
        rcases List.mem_map.mp ha with ⟨y, _, rfl⟩
        exact hx (mem_orderedPairs_of_mem hb).1
    have h1 := hop_nd L hnd
    have h2 : ((orderedPairs L).map (fun ab => (ab.2, ab.1))).Nodup :=
      nodup_map_of_injOn h1 (fun a _ b _ h => by cases a; cases b; injection h with h1 h2; subst h1; subst h2; rfl)
    rw [List.nodup_append]
    refine ⟨h1, h2, ?_⟩
    intro x hx y hy hxy; subst hxy
    rcases List.mem_map.mp hy with ⟨z, hz, hzx⟩
    -- x = (z.2, z.1) ∈ orderedPairs L and z = (z.1, z.2) ∈ orderedPairs L → impossible for Nodup L!
    have hanti : ∀ M : List α, M.Nodup → ∀ a b, (a, b) ∈ orderedPairs M → (b, a) ∈ orderedPairs M → False := by
      intro M hM; induction M with
      | nil => intro _ _ h; simp [orderedPairs] at h
      | cons u us ih =>
        intro a b hab hba
        have hu := (List.nodup_cons.mp hM).1
        have hus := (List.nodup_cons.mp hM).2
        rcases mem_orderedPairs_cons.mp hab with ⟨rfl, hb⟩ | hab'
        · rcases mem_orderedPairs_cons.mp hba with ⟨hbu, ha⟩ | hba'
          · exact hu (hbu ▸ hb)
          · exact hu (mem_orderedPairs_of_mem hba').2
        · rcases mem_orderedPairs_cons.mp hba with ⟨rfl, ha⟩ | hba'
          · exact hu (mem_orderedPairs_of_mem hab').2
          · exact ih hus a b hab' hba'
    rcases z with ⟨z1, z2⟩
    simp at hzx; rw [← hzx] at hx
    exact hanti L hnd z2 z1 hx hz
  · -- Membership equivalence: (r, s) ∈ allDistinctPairs L ↔ (r, s) ∈ orderedPairs L ∨ (s, r) ∈ orderedPairs L
    intro rs
    rcases rs with ⟨r, s⟩
    simp only [allDistinctPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
               decide_eq_true_eq, List.mem_append]
    constructor
    · rintro ⟨r', hr', s', ⟨hs', hne⟩, heq⟩
      injection heq with h1 h2; subst h1; subst h2
      have htot : ∀ M : List α, ∀ a ∈ M, ∀ b ∈ M, a ≠ b →
          (a, b) ∈ orderedPairs M ∨ (b, a) ∈ orderedPairs M := by
        intro M; induction M with
        | nil => intro _ h; simp at h
        | cons u us ih =>
          intro a ha b hb hne'
          rcases List.mem_cons.mp ha with rfl | ha'
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact absurd rfl hne'
            · exact Or.inl (mem_orderedPairs_cons.mpr (Or.inl ⟨rfl, hb'⟩))
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact Or.inr (mem_orderedPairs_cons.mpr (Or.inl ⟨rfl, ha'⟩))
            · rcases ih a ha' b hb' hne' with h | h
              · exact Or.inl (mem_orderedPairs_cons.mpr (Or.inr h))
              · exact Or.inr (mem_orderedPairs_cons.mpr (Or.inr h))
      rcases htot L r' hr' s' hs' hne.symm with h | h
      · exact Or.inl h
      · exact Or.inr ⟨(s', r'), h, rfl⟩
    · rintro (h | ⟨⟨a, b⟩, hab, heq⟩)
      · have hm := mem_orderedPairs_of_mem h
        have hne : r ≠ s := mem_orderedPairs_of_pairwise hnd h
        exact ⟨r, hm.1, s, ⟨hm.2, hne.symm⟩, rfl⟩
      · injection heq with h1 h2; subst h1; subst h2
        have hm := mem_orderedPairs_of_mem hab
        have hne : a ≠ b := mem_orderedPairs_of_pairwise hnd hab
        exact ⟨b, hm.2, a, ⟨hm.1, hne⟩, rfl⟩

theorem orderedPairs_length {α : Type} (L : List α) :
    2 * (orderedPairs L).length = L.length * (L.length - 1) := by
  induction L with
  | nil => simp [orderedPairs]
  | cons x xs ih =>
    simp only [orderedPairs, List.length_append, List.length_map, List.length_cons, Nat.add_sub_cancel]
    have : 2 * (xs.length + (orderedPairs xs).length) = 2 * xs.length + 2 * (orderedPairs xs).length := Nat.mul_add _ _ _
    rw [this, ih]
    cases h : xs.length with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have h1 : (m + 1) * m = m * m + m := by rw [Nat.add_mul, Nat.one_mul]
      have h2 : (m + 1 + 1) * (m + 1) = m * m + 3 * m + 2 := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      omega

theorem polyListProd_monomial_one {α : Type} (L : List α) (f : α → Nat) :
    PolyEq (polyListProd (L.map (fun x => polyMonomial 1 (f x))))
      (polyMonomial 1 (listSumNat (L.map f))) := by
  induction L with
  | nil => intro k; cases k <;> simp [polyListProd, polyMonomial]
  | cons x xs ih =>
    simp only [List.map_cons, polyListProd, listSumNat_cons]
    have hm := polyMonomial_mul 1 1 (f x) (listSumNat (xs.map f))
    rw [Int.one_mul] at hm
    exact polyEq_trans (polyMul_congr (polyEq_refl _) ih) hm

theorem polyP_sq_mod_phiP {p : Nat} (hp : IsPrime p) (hp8 : p % 8 = 3) (hp11 : p ≥ 11) :
    PolyMod (phiP p) (polyMul (polyP p) (polyP p)) [(p : Int) ^ (2 * ((p - 3) / 8))] := by
  have hodd : p % 2 = 1 := by omega
  let k := (p - 3) / 8
  let m := (p - 1) / 2
  let R := qrList p
  have hR_nd : R.Nodup := qrList_nodup hp hodd
  -- Step 1: polyP p = polyListProd ((orderedPairs R).map (fun rs => X^(rs.2) - X^(rs.1)))
  have hP_eq : polyP p = polyListProd ((orderedPairs R).map (fun rs =>
      polySub (polyMonomial 1 rs.2) (polyMonomial 1 rs.1))) := by
    unfold polyP
    dsimp [R, qrList]
    rw [orderedPairs_map, List.map_map]
    rfl
  -- Step 2: (orderedPairs R).length = 2 * k * (4 * k + 1) (EVEN!)
  have hop_len : (orderedPairs R).length = 2 * k * (4 * k + 1) := by
    have h2 := orderedPairs_length R
    rw [qrList_length] at h2
    have hm_eq : (p - 1) / 2 = 4 * k + 1 := by omega
    rw [hm_eq, Nat.add_sub_cancel] at h2
    have : (4 * k + 1) * (4 * k) = 2 * (2 * k * (4 * k + 1)) := by
      rw [Nat.mul_comm (4 * k + 1) (4 * k), show 4 * k = 2 * (2 * k) by omega, Nat.mul_assoc]
    omega
  -- Step 3: polyMul (polyP p) (polyP p) = polyListProd ((allDistinctPairs R).map (fun rs => X^(rs.1) - X^(rs.2)))
  have hsq_all : PolyEq (polyMul (polyP p) (polyP p))
      (polyListProd ((allDistinctPairs R).map (fun rs => polySub (polyMonomial 1 rs.1) (polyMonomial 1 rs.2)))) := by
    let f : Nat × Nat → List Int := fun rs => polySub (polyMonomial 1 rs.1) (polyMonomial 1 rs.2)
    let g : Nat × Nat → List Int := fun rs => polySub (polyMonomial 1 rs.2) (polyMonomial 1 rs.1)
    have hperm := allDistinctPairs_perm_orderedPairs hR_nd
    have hprod_perm : PolyEq (polyListProd ((allDistinctPairs R).map f))
        (polyMul (polyListProd ((orderedPairs R).map f)) (polyListProd ((orderedPairs R).map g))) := by
      have h1 := polyListProd_perm (hperm.map f)
      rw [List.map_append] at h1
      have h3 : ((orderedPairs R).map (fun ab => (ab.2, ab.1))).map f = (orderedPairs R).map g := by
        rw [List.map_map]; rfl
      rw [h3] at h1
      have h2 := polyListProd_append ((orderedPairs R).map f) ((orderedPairs R).map g)
      exact polyEq_trans h1 h2
    -- Notice f rs = (-1) * g rs, and (orderedPairs R).length is EVEN!
    have hf_neg : PolyEq (polyListProd ((orderedPairs R).map f)) (polyListProd ((orderedPairs R).map g)) := by
      have hmap : PolyEq (polyListProd ((orderedPairs R).map f))
          (polyListProd ((orderedPairs R).map (fun rs => polyMul [-1] (g rs)))) := by
        have hgen : ∀ (L : List (Nat × Nat)),
            PolyEq (polyListProd (L.map f)) (polyListProd (L.map (fun rs => polyMul [-1] (g rs)))) := by
          intro L; induction L with
          | nil => exact polyEq_refl [1]
          | cons x xs ih =>
            simp only [List.map_cons, polyListProd]
            have hx : PolyEq (f x) (polyMul [-1] (g x)) := fun j => by
              dsimp [f, g]
              simp only [polyMul, coeff_add, coeff_scale, coeff_sub]
              cases j <;> simp <;> omega
            exact polyMul_congr hx ih
        exact hgen _
      have hsplit := polyListProd_map_mul (orderedPairs R) (fun _ => [-1]) g
      have hconst := polyListProd_map_const (orderedPairs R) [-1]
      have hneg1_even : PolyEq (polyPow [-1] (orderedPairs R).length) [1] := by
        rw [hop_len]
        have h2pow : ∀ n, PolyEq (polyPow [-1] (2 * n)) [1] := by
          intro n; induction n with
          | zero => exact polyEq_refl [1]
          | succ n' ihn =>
            rw [show 2 * (n' + 1) = 2 * n' + 2 by omega]
            simp only [polyPow]
            have h1 := polyMul_congr (polyMul_congr ihn (polyEq_refl [-1])) (polyEq_refl [-1])
            have h2 := polyMul_congr (polyMul_one_left [-1]) (polyEq_refl [-1])
            have h3 : PolyEq (polyMul [-1] [-1]) [1] := fun j => by
              cases j with | zero => rfl | succ j' => cases j' <;> rfl
            exact polyEq_trans h1 (polyEq_trans h2 h3)
        rw [Nat.mul_assoc]; exact h2pow (k * (4 * k + 1))
      exact polyEq_trans hmap (polyEq_trans hsplit
        (polyEq_trans (polyMul_congr (polyEq_trans hconst hneg1_even) (polyEq_refl _)) (polyMul_one_left _)))
    rw [hP_eq]
    exact polyEq_symm (polyEq_trans hprod_perm (polyMul_congr hf_neg (polyEq_refl _)))
  -- Step 4: For each (r, s) ∈ allDistinctPairs R, X^r - X^s ≡ X^r * (1 - X^((s + p - r) % p)) [MOD Φ_p(X)]!
  let diffOf : Nat × Nat → Nat := fun rs => (rs.2 + p - rs.1) % p
  have hfactor_mod : PolyMod (phiP p)
      (polyListProd ((allDistinctPairs R).map (fun rs => polySub (polyMonomial 1 rs.1) (polyMonomial 1 rs.2))))
      (polyListProd ((allDistinctPairs R).map (fun rs =>
        polyMul (polyMonomial 1 rs.1) (polySub [1] (polyMonomial 1 (diffOf rs)))))) := by
    apply polyMod_listProd
    intro rs hrs
    rcases List.mem_flatMap.mp hrs with ⟨r, hr, hrs'⟩
    rcases List.mem_map.mp hrs' with ⟨s, hs, rfl⟩
    rcases List.mem_filter.mp hs with ⟨hsR, _⟩
    have hrb := mem_qrList_bounds hp hr
    have hsb := mem_qrList_bounds hp hsR
    have hsum_mod : (r + diffOf (r, s)) % p = s := by
      dsimp [diffOf]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show r + (s + p - r) = s + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hsb.2]
    have hxs_mod : PolyMod (phiP p) (polyMonomial 1 s) (polyMonomial 1 (r + diffOf (r, s))) := by
      have hm := phiP_mod_x_pow (p := p) (by omega) (r + diffOf (r, s))
      rw [hsum_mod] at hm
      exact polyMod_symm hm
    have hsub := polyMod_sub (polyMod_refl (phiP p) (polyMonomial 1 r)) hxs_mod
    have hfac : PolyEq (polySub (polyMonomial 1 r) (polyMonomial 1 (r + diffOf (r, s))))
        (polyMul (polyMonomial 1 r) (polySub [1] (polyMonomial 1 (diffOf (r, s))))) := by
      have hs1 := polyMul_sub_left (polyMonomial 1 r) [1] (polyMonomial 1 (diffOf (r, s)))
      have hm1 := polyMonomial_mul 1 1 r (diffOf (r, s))
      rw [Int.one_mul] at hm1
      exact polyEq_symm (polyEq_trans hs1 (polySub_congr (polyMul_one_right _) hm1))
    exact polyMod_trans hsub (polyMod_of_polyEq hfac)
  -- Step 5: Split the product into (∏ X^r) * (∏ (1 - X^(diffOf rs)))
  have hsplit := polyListProd_map_mul (allDistinctPairs R)
    (fun rs => polyMonomial 1 rs.1)
    (fun rs => polySub [1] (polyMonomial 1 (diffOf rs)))
  -- Step 5a: ∏_{(r,s) ∈ allDistinctPairs R} X^r ≡ 1 [MOD Φ_p(X)] because p ∣ ∑ r!
  have hxr_one : PolyMod (phiP p)
      (polyListProd ((allDistinctPairs R).map (fun rs => polyMonomial 1 rs.1))) [1] := by
    have hmon := polyListProd_monomial_one (allDistinctPairs R) (fun rs => rs.1)
    have hsum_eq : listSumNat ((allDistinctPairs R).map (fun rs => rs.1)) = (R.length - 1) * listSumNat R := by
      have hgen : ∀ L : List Nat, (∀ r ∈ L, r ∈ R) →
          listSumNat ((L.flatMap (fun r => (R.filter (fun s => decide (s ≠ r))).map (fun s => (r, s)))).map (fun rs => rs.1)) =
            (R.length - 1) * listSumNat L := by
        intro L hL
        induction L with
        | nil => simp
        | cons r rs ih =>
          simp only [List.flatMap_cons, List.map_append, listSumNat_append, List.map_map, listSumNat_cons, Nat.mul_add]
          have hr := hL r (by simp)
          have hlen_f : (R.filter (fun s => decide (s ≠ r))).length = R.length - 1 := by
            have hp_r : R.Perm (r :: R.erase r) := List.perm_cons_erase hr
            have hnd_er : r ∉ R.erase r := (List.nodup_cons.mp (hR_nd.perm hp_r)).1
            have hf_eq : ((r :: R.erase r).filter (fun s => decide (s ≠ r))) = R.erase r := by
              simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
              rw [List.filter_eq_self]
              intro s hs; exact decide_eq_true (fun hsr => hnd_er (hsr ▸ hs))
            rw [(hp_r.filter _).length_eq, hf_eq]
            have := hp_r.length_eq; simp at this; omega
          have hconst : ∀ (M : List Nat), listSumNat (M.map (fun _ => r)) = M.length * r := by
            intro M; induction M with | nil => simp | cons _ _ ihM => simp [ihM, Nat.add_mul]; omega
          have hmap_r : ((R.filter (fun s => decide (s ≠ r))).map (fun s => (r, s))).map (fun rs => rs.1) =
              (R.filter (fun s => decide (s ≠ r))).map (fun _ => r) := by
            rw [List.map_map]; rfl
          rw [← List.map_map, hmap_r, hconst, hlen_f, ih (fun x hx => hL x (by simp [hx]))]
      exact hgen R (fun _ h => h)
    have hdvd_sum : p ∣ listSumNat ((allDistinctPairs R).map (fun rs => rs.1)) := by
      rw [hsum_eq]
      exact Nat.dvd_trans (sum_qrList_dvd_p hp hp8 hp11) (Nat.dvd_mul_left _ _)
    have hmod_0 : listSumNat ((allDistinctPairs R).map (fun rs => rs.1)) % p = 0 :=
      Nat.mod_eq_zero_of_dvd hdvd_sum
    have hmp := phiP_mod_x_pow (p := p) (by omega) (listSumNat ((allDistinctPairs R).map (fun rs => rs.1)))
    rw [hmod_0] at hmp
    exact polyMod_trans (polyMod_of_polyEq hmon) hmp
  -- Step 5b: Group ∏_{(r,s)} (1 - X^(diffOf rs)) by d ∈ nzRange p using paleyCount_eq!
  have hdiff_perm : ((allDistinctPairs R).map diffOf).Perm
      ((nzRange p).flatMap (fun d => List.replicate (2 * k) d)) := by
    -- Group allDistinctPairs R by diffOf
    have hgrp : ∀ (P : List (Nat × Nat)), (∀ rs ∈ P, diffOf rs ∈ nzRange p) →
        P.Perm ((nzRange p).flatMap (fun d => P.filter (fun rs => decide (diffOf rs = d)))) := by
      intro P hP
      induction P with
      | nil =>
        have hnil : ∀ D : List Nat, D.flatMap (fun d => ([] : List (Nat × Nat)).filter (fun rs => decide (diffOf rs = d))) = [] := by
          intro D; induction D with | nil => rfl | cons _ _ _ => simp
        rw [hnil]
      | cons x xs ih =>
        have hx := hP x (by simp)
        have hstep : ∀ (D : List Nat), D.Nodup → diffOf x ∈ D →
            (D.flatMap (fun d => (x :: xs).filter (fun rs => decide (diffOf rs = d)))).Perm
              (x :: D.flatMap (fun d => xs.filter (fun rs => decide (diffOf rs = d)))) := by
          intro D hD hxin
          induction D with
          | nil => simp at hxin
          | cons d ds ihD =>
            have hd_not := (List.nodup_cons.mp hD).1
            have hds_nd := (List.nodup_cons.mp hD).2
            rw [List.flatMap_cons, List.flatMap_cons]
            by_cases heq : diffOf x = d
            · have hnot_ds : diffOf x ∉ ds := fun h => hd_not (heq ▸ h)
              have hhead : (x :: xs).filter (fun rs => decide (diffOf rs = d)) =
                  x :: xs.filter (fun rs => decide (diffOf rs = d)) := by
                simp [heq]
              have hsame : ds.flatMap (fun d' => (x :: xs).filter (fun rs => decide (diffOf rs = d'))) =
                  ds.flatMap (fun d' => xs.filter (fun rs => decide (diffOf rs = d'))) := by
                have hgen : ∀ (E : List Nat), diffOf x ∉ E →
                    E.flatMap (fun d' => (x :: xs).filter (fun rs => decide (diffOf rs = d'))) =
                    E.flatMap (fun d' => xs.filter (fun rs => decide (diffOf rs = d'))) := by
                  intro E hE; induction E with
                  | nil => rfl
                  | cons e es ihE =>
                    have hne : diffOf x ≠ e := fun h => hE (by simp [h])
                    rw [List.flatMap_cons, List.flatMap_cons, ihE (fun h => hE (by simp [h]))]
                    simp [hne]
                exact hgen ds hnot_ds
              rw [hhead, hsame, List.cons_append]
            · have hxin' : diffOf x ∈ ds := by
                rcases List.mem_cons.mp hxin with h | h
                · exact absurd h heq
                · exact h
              have hhead : (x :: xs).filter (fun rs => decide (diffOf rs = d)) =
                  xs.filter (fun rs => decide (diffOf rs = d)) := by
                simp [heq]
              rw [hhead]
              have hrec := ihD hds_nd hxin'
              have h1 := List.Perm.append_left (xs.filter (fun rs => decide (diffOf rs = d))) hrec
              exact h1.trans List.perm_middle
        have h1 := List.Perm.cons x (ih (fun y hy => hP y (by simp [hy])))
        exact h1.trans (hstep (nzRange p) (nodup_nzRange p) hx).symm
    have hmem_diff : ∀ rs ∈ allDistinctPairs R, diffOf rs ∈ nzRange p := by
      intro rs hrs
      rcases List.mem_flatMap.mp hrs with ⟨r, hr, hrs'⟩
      rcases List.mem_map.mp hrs' with ⟨s, hs, rfl⟩
      rcases List.mem_filter.mp hs with ⟨hsR, hne⟩
      have hrb := mem_qrList_bounds hp hr
      have hsb := mem_qrList_bounds hp hsR
      have hne' : s ≠ r := of_decide_eq_true hne
      rw [mem_nzRange]; dsimp [diffOf]
      have hltp : (s + p - r) % p < p := Nat.mod_lt _ (by omega)
      refine ⟨?_, by omega⟩
      by_cases hlt : r < s
      · have : (s + p - r) % p = s - r := by
          have h1 : s + p - r = p + (s - r) := by omega
          rw [h1, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
        omega
      · have : (s + p - r) % p = s + p - r := Nat.mod_eq_of_lt (by omega)
        omega
    have hp1 := (hgrp (allDistinctPairs R) hmem_diff).map diffOf
    rw [List.map_flatMap] at hp1
    -- For each d ∈ nzRange p, ((allDistinctPairs R).filter (diffOf · = d)).map diffOf = List.replicate (2 * k) d
    have hrep : ∀ d ∈ nzRange p,
        ((allDistinctPairs R).filter (fun rs => decide (diffOf rs = d))).map diffOf =
          List.replicate (2 * k) d := by
      intro d hd
      have hmap_d : ∀ (L : List (Nat × Nat)),
          (L.filter (fun rs => decide (diffOf rs = d))).map diffOf =
            List.replicate (L.filter (fun rs => decide (diffOf rs = d))).length d := by
        intro L; induction L with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filter_cons]
          by_cases hx : diffOf x = d
          · simp [hx, ih, List.replicate]
          · simp [hx, ih]
      rw [hmap_d]
      congr 1
      -- Length equals paleyCount p d = 2 * k!
      have hlen_pc : ((allDistinctPairs R).filter (fun rs => decide (diffOf rs = d))).length = paleyCount p d := by
        have hdb := mem_nzRange.mp hd
        unfold paleyCount
        let F1 := (allDistinctPairs R).filter (fun rs => decide (diffOf rs = d))
        let F2 := R.filter (fun r => decide ((r + d) % p ∈ R))
        have hall_nd : (allDistinctPairs R).Nodup := by
          have hgen : ∀ M : List Nat, M.Nodup →
              (M.flatMap (fun r => (R.filter (fun s => decide (s ≠ r))).map (fun s => (r, s)))).Nodup := by
            intro M hM; induction M with
            | nil => simp
            | cons r rs ih =>
              have hr_not := (List.nodup_cons.mp hM).1
              have hrs_nd := (List.nodup_cons.mp hM).2
              rw [List.flatMap_cons, List.nodup_append]
              refine ⟨nodup_map_of_injOn (hR_nd.filter _) (fun a _ b _ h => by injection h), ih hrs_nd, ?_⟩
              intro x hx y hy hxy; subst hxy
              rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
              rcases List.mem_flatMap.mp hy with ⟨r', hr', hy'⟩
              rcases List.mem_map.mp hy' with ⟨s', _, heq⟩
              injection heq with hrr' _
              exact hr_not (hrr' ▸ hr')
          exact hgen R hR_nd
        have hperm : (F2.map (fun r => (r, (r + d) % p))).Perm F1 := by
          apply perm_of_nodup_mem_iff
          · exact nodup_map_of_injOn (hR_nd.filter _) (fun a _ b _ h => by injection h)
          · exact hall_nd.filter _
          · intro rs
            simp only [List.mem_map, F1, F2, List.mem_filter, decide_eq_true_eq, allDistinctPairs,
                       List.mem_flatMap, diffOf]
            constructor
            · rintro ⟨r, ⟨hr, hrs⟩, rfl⟩
              have hrb := mem_qrList_bounds hp hr
              have hne : (r + d) % p ≠ r := by
                intro heq
                by_cases hlt : r + d < p
                · rw [Nat.mod_eq_of_lt hlt] at heq; omega
                · have : (r + d) % p = r + d - p := by
                    have : r + d = p + (r + d - p) := by omega
                    conv => lhs; rw [this]
                    rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
                  omega
              refine ⟨⟨r, hr, (r + d) % p, ⟨hrs, hne⟩, rfl⟩, ?_⟩
              by_cases hlt : r + d < p
              · rw [Nat.mod_eq_of_lt hlt, show r + d + p - r = p + d by omega,
                    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              · have hmod : (r + d) % p = r + d - p := by
                  have : r + d = p + (r + d - p) := by omega
                  conv => lhs; rw [this]
                  rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
                rw [hmod, show r + d - p + p - r = d by omega, Nat.mod_eq_of_lt (by omega)]
            · rintro ⟨⟨r, hr, s, ⟨hs, _⟩, rfl⟩, hdiff⟩
              have hrb := mem_qrList_bounds hp hr
              have hsb := mem_qrList_bounds hp hs
              have hs_eq : (r + d) % p = s := by
                rw [← hdiff, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                    show r + (s + p - r) = s + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hsb.2]
              exact ⟨r, ⟨hr, hs_eq.symm ▸ hs⟩, by rw [hs_eq]⟩
        have hlen := hperm.length_eq.symm
        rw [List.length_map] at hlen
        exact hlen
      rw [hlen_pc]
      exact paleyCount_eq hp hp8 hp11 d hd
    have hflat_eq : (nzRange p).flatMap (fun d => ((allDistinctPairs R).filter (fun rs => decide (diffOf rs = d))).map diffOf) =
        (nzRange p).flatMap (fun d => List.replicate (2 * k) d) := by
      have hgen : ∀ (D : List Nat) (f1 f2 : Nat → List Nat), (∀ d ∈ D, f1 d = f2 d) → D.flatMap f1 = D.flatMap f2 := by
        intro D f1 f2 hf; induction D with
        | nil => rfl
        | cons d ds ih => simp [List.flatMap_cons, hf d (by simp), ih (fun x hx => hf x (by simp [hx]))]
      exact hgen (nzRange p) _ _ hrep
    rwa [hflat_eq] at hp1
  -- Compute product over flatMap (replicate (2 * k))
  let g_d : Nat → List Int := fun d => polySub [1] (polyMonomial 1 d)
  have hprod_diff : PolyEq
      (polyListProd ((allDistinctPairs R).map (fun rs => g_d (diffOf rs))))
      (polyPow (polyListProd ((nzRange p).map g_d)) (2 * k)) := by
    have h1 : (allDistinctPairs R).map (fun rs => g_d (diffOf rs)) = ((allDistinctPairs R).map diffOf).map g_d := by
      rw [List.map_map]; rfl
    rw [h1]
    have hp1 := polyListProd_perm (hdiff_perm.map g_d)
    -- Show polyListProd ((D.flatMap (replicate n)).map g_d) = (polyListProd (D.map g_d))^n
    have hpow_flat : ∀ (D : List Nat) (n : Nat),
        PolyEq (polyListProd ((D.flatMap (fun d => List.replicate n d)).map g_d))
          (polyPow (polyListProd (D.map g_d)) n) := by
      intro D n
      induction D with
      | nil =>
        simp only [List.flatMap_nil, List.map_nil, polyListProd]
        have h1p : ∀ r, PolyEq (polyPow [1] r) [1] := by
          intro r; induction r with
          | zero => exact polyEq_refl [1]
          | succ r' ihr => exact polyEq_trans (polyMul_congr ihr (polyEq_refl [1])) (polyMul_one_right [1])
        exact polyEq_symm (h1p n)
      | cons d ds ih =>
        simp only [List.flatMap_cons, List.map_append, List.map_cons, polyListProd]
        have happ := polyListProd_append ((List.replicate n d).map g_d) ((ds.flatMap (fun x => List.replicate n x)).map g_d)
        have hrep_pow : ∀ r, PolyEq (polyListProd ((List.replicate r d).map g_d)) (polyPow (g_d d) r) := by
          intro r; induction r with
          | zero => exact polyEq_refl [1]
          | succ r' ihr =>
            simp only [List.replicate, List.map_cons, polyListProd, polyPow]
            exact polyEq_trans (polyMul_congr (polyEq_refl _) ihr) (polyMul_comm (g_d d) _)
        have hmul_pow : ∀ (A B : List Int) (r : Nat),
            PolyEq (polyMul (polyPow A r) (polyPow B r)) (polyPow (polyMul A B) r) := by
          intro A B r; induction r with
          | zero => exact polyMul_one_left [1]
          | succ r' ihr =>
            simp only [polyPow]
            -- (A^r' * A) * (B^r' * B) = (A^r' * B^r') * (A * B) = (A*B)^r' * (A*B)
            have hsw : PolyEq (polyMul (polyMul (polyPow A r') A) (polyMul (polyPow B r') B))
                (polyMul (polyMul (polyPow A r') (polyPow B r')) (polyMul A B)) :=
              polyEq_trans (polyMul_assoc (polyPow A r') A _)
                (polyEq_trans (polyMul_congr (polyEq_refl _)
                  (polyEq_trans (polyEq_symm (polyMul_assoc A (polyPow B r') B))
                    (polyEq_trans (polyMul_congr (polyMul_comm A (polyPow B r')) (polyEq_refl B))
                      (polyMul_assoc (polyPow B r') A B))))
                  (polyEq_symm (polyMul_assoc (polyPow A r') (polyPow B r') (polyMul A B))))
            exact polyEq_trans hsw (polyMul_congr ihr (polyEq_refl _))
        exact polyEq_trans happ (polyEq_trans (polyMul_congr (hrep_pow n) ih) (hmul_pow _ _ n))
    exact polyEq_trans hp1 (hpow_flat (nzRange p) (2 * k))
  -- Combine with prod_one_sub_x_pow_mod_phiP!
  have hprod_p := polyMod_pow (prod_one_sub_x_pow_mod_phiP hp hodd) (2 * k)
  have hpow_const : ∀ (c : Int) (n : Nat), PolyEq (polyPow [c] n) [c ^ n] := by
    intro c n; induction n with
    | zero => simp only [polyPow, Int.pow_zero]; exact polyEq_refl [1]
    | succ n' ihn =>
      simp only [polyPow, Int.pow_succ]
      have h1 := polyMul_congr ihn (polyEq_refl [c])
      intro j; rw [h1 j]; simp only [polyMul, coeff_add, coeff_scale]; cases j <;> simp
  have hfinal_diff : PolyMod (phiP p)
      (polyListProd ((allDistinctPairs R).map (fun rs => polySub [1] (polyMonomial 1 (diffOf rs)))))
      [(p : Int) ^ (2 * k)] :=
    polyMod_trans (polyMod_of_polyEq hprod_diff) (polyMod_trans hprod_p (polyMod_of_polyEq (hpow_const (p : Int) (2 * k))))
  have hcomb := polyMod_mul hxr_one hfinal_diff
  exact polyMod_trans (polyMod_of_polyEq hsq_all)
    (polyMod_trans hfactor_mod
      (polyMod_trans (polyMod_of_polyEq hsplit)
        (polyMod_trans hcomb (polyMod_of_polyEq (polyMul_one_left _)))))

/-- Consequently, `P(X) ≡ ε * p^k (mod Φ_p(X))` for some `ε ∈ {1, -1}`. -/
theorem exists_eps_polyP_mod_phiP {p : Nat} (hp : IsPrime p) (hp8 : p % 8 = 3) (hp11 : p ≥ 11) :
    ∃ eps : Int, (eps = 1 ∨ eps = -1) ∧
      PolyMod (phiP p) (polyP p) [eps * (p : Int) ^ ((p - 3) / 8)] := by
  let k := (p - 3) / 8
  have hsq := polyP_sq_mod_phiP hp hp8 hp11
  -- P^2 - p^(2k) = (P - p^k) * (P + p^k)
  have hfac : PolyEq (polySub (polyMul (polyP p) (polyP p)) [(p : Int) ^ (2 * k)])
      (polyMul (polySub (polyP p) [(p : Int) ^ k]) (polyAddInt (polyP p) [(p : Int) ^ k])) := by
    have h1 := polyMul_add_left (polySub (polyP p) [(p : Int) ^ k]) (polyP p) [(p : Int) ^ k]
    have h2 := polyMul_sub_right (polyP p) [(p : Int) ^ k] (polyP p)
    have h3 := polyMul_sub_right (polyP p) [(p : Int) ^ k] [(p : Int) ^ k]
    have h4 := polyMul_comm (polyP p) [(p : Int) ^ k]
    have h5 : PolyEq (polyMul [(p : Int) ^ k] [(p : Int) ^ k]) [(p : Int) ^ (2 * k)] := fun j => by
      simp only [polyMul, coeff_add, coeff_scale]
      cases j with
      | zero =>
        simp only [coeff_cons_zero, Int.add_zero]
        rw [← Int.pow_add, show k + k = 2 * k by omega]
      | succ j' => cases j' <;> simp
    intro j
    rw [h1 j, coeff_add, h2 j, h3 j, coeff_sub, coeff_sub, coeff_sub, h4 j, h5 j]
    omega
  have hdvd : PolyDvd (phiP p) (polyMul (polySub (polyP p) [(p : Int) ^ k]) (polyAddInt (polyP p) [(p : Int) ^ k])) :=
    polyDvd_congr hfac hsq
  rcases phiP_prime hp (by omega) hdvd with hpos | hneg
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [Int.one_mul]; exact hpos
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have heq : PolyEq (polyAddInt (polyP p) [(p : Int) ^ k]) (polySub (polyP p) [-1 * (p : Int) ^ k]) := fun j => by
      rw [coeff_add, coeff_sub]; cases j <;> simp <;> omega
    exact polyDvd_congr heq hneg

/-! ### Section 3: Shift `X = 1 - T` Pins Down `ε = (-1)^k` -/

/-- Auxiliary polynomial `H(T)` satisfying `Ψ_p(T) = T^(p-1) + p * H(T)` and `H(0) = 1`. -/
def polyH (p : Nat) : List Int :=
  (List.range (p - 1)).map (fun j => (-1 : Int) ^ j * ((choose p (j + 1) / p : Nat) : Int))

theorem coeff_polyH {p : Nat} (_hp : IsPrime p) (j : Nat) :
    coeff (polyH p) j =
      if j < p - 1 then (-1 : Int) ^ j * ((choose p (j + 1) / p : Nat) : Int) else 0 := by
  unfold polyH
  have hgen : ∀ (n : Nat) (f : Nat → Int) (j : Nat),
      coeff ((List.range n).map f) j = if j < n then f j else 0 := by
    intro n f; induction n generalizing f with
    | zero => intro j; simp
    | succ m ih =>
      intro j
      have hr : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := List.range_succ_eq_map
      rw [hr, List.map_cons, List.map_map]
      cases j with
      | zero => simp
      | succ j' =>
        simp only [coeff_cons_succ, Function.comp_def, ih (fun x => f (x + 1)) j']
        by_cases h : j' < m
        · have h1 : j' + 1 < m + 1 := by omega
          simp [h, h1]
        · have h1 : ¬ (j' + 1 < m + 1) := by omega
          simp [h, h1]
  exact hgen (p - 1) _ j

theorem psiP_eq_T_pow_add_p_mul_polyH {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    PolyEq (psiP p) (polyAddInt (polyMonomial 1 (p - 1)) (polyScaleInt (p : Int) (polyH p))) := by
  have hp_ge : p ≥ 3 := by have := hp.1; omega
  intro j
  rw [coeff_psiP (by omega), coeff_add, coeff_monomial, coeff_scale, coeff_polyH hp]
  by_cases hlt : j < p - 1
  · have hne : j ≠ p - 1 := by omega
    simp only [hlt, hne, ↓reduceIte, Int.zero_add]
    have hdvd : p ∣ choose p (j + 1) := prime_dvd_choose hp (by omega) (by omega)
    have hmul : p * (choose p (j + 1) / p) = choose p (j + 1) := Nat.mul_div_cancel' hdvd
    have hcast : (p : Int) * ((choose p (j + 1) / p : Nat) : Int) = (choose p (j + 1) : Int) := by
      rw [← Int.natCast_mul, hmul]
    rw [Int.mul_left_comm (p : Int) ((-1 : Int) ^ j), hcast]
  · by_cases heq : j = p - 1
    · subst heq
      simp only [hlt, ↓reduceIte, Int.mul_zero, Int.add_zero]
      have hsub : p - 1 + 1 = p := by omega
      rw [hsub, choose_self]
      have heven : (-1 : Int) ^ (p - 1) = 1 := by
        have : p - 1 = 2 * ((p - 1) / 2) := by omega
        rw [this, neg_one_pow_two_mul]
      rw [heven]; simp
    · have hgt : p < j + 1 := by omega
      simp only [hlt, heq, ↓reduceIte, Int.mul_zero, Int.add_zero, choose_eq_zero_of_lt hgt]
      simp

theorem polyShiftOneSub_sub (P Q : List Int) :
    PolyEq (polyShiftOneSub (polySub P Q)) (polySub (polyShiftOneSub P) (polyShiftOneSub Q)) := by
  unfold polyShiftOneSub polySub polyNeg
  exact polyEq_trans (polyCompLinear_add 1 (-1) P _)
    (polyAdd_congr (polyEq_refl _) (polyCompLinear_scale 1 (-1) (-1) Q))

theorem polyShiftOneSub_listProd (Ps : List (List Int)) :
    PolyEq (polyShiftOneSub (polyListProd Ps)) (polyListProd (Ps.map polyShiftOneSub)) := by
  induction Ps with
  | nil =>
    intro k; unfold polyShiftOneSub; simp only [polyListProd, List.map_nil, polyCompLinear]
    rw [coeff_add, polyMul_zero_right [1, -1] k, coeff_nil, Int.add_zero]
  | cons P Ps ih =>
    simp only [polyListProd, List.map_cons]
    exact polyEq_trans (polyCompLinear_mul 1 (-1) P (polyListProd Ps)) (polyMul_congr (polyEq_refl _) ih)

theorem polyShiftOneSub_monomial_one (n : Nat) :
    PolyEq (polyShiftOneSub (polyMonomial 1 n)) (polyPow [1, -1] n) := by
  unfold polyShiftOneSub
  have h1 : PolyEq (polyMonomial 1 n) (polyPow [0, 1] n) := polyEq_symm (polyPow_monomial_one n)
  have h2 := polyCompLinear_congr 1 (-1) h1
  have h3 := polyCompLinear_pow 1 (-1) [0, 1] n
  have hx : PolyEq (polyCompLinear 1 (-1) [0, 1]) [1, -1] := fun k => by
    simp only [polyCompLinear, polyMul, polyScaleInt, polyAddInt]
    cases k with | zero => rfl | succ k1 => cases k1 with | zero => rfl | succ k2 => cases k2 <;> rfl
  have hpow_congr : ∀ m, PolyEq (polyPow (polyCompLinear 1 (-1) [0, 1]) m) (polyPow [1, -1] m) := by
    intro m; induction m with
    | zero => exact polyEq_refl [1]
    | succ m' ihm => exact polyMul_congr ihm hx
  exact polyEq_trans h2 (polyEq_trans h3 (hpow_congr n))

/-- Section 3 Main Theorem: For prime `p ≡ 3 (mod 8)` (`p ≥ 11`), the sign in
    `P(X) ≡ ε * p^k (mod Φ_p(X))` is `ε = (-1)^k`! -/
theorem polyP_mod_phiP_exact_sign {p : Nat} (hp : IsPrime p) (hp8 : p % 8 = 3) (hp11 : p ≥ 11) :
    PolyMod (phiP p) (polyP p) [(-1 : Int) ^ ((p - 3) / 8) * (p : Int) ^ ((p - 3) / 8)] := by
  have hodd : p % 2 = 1 := by omega
  let k := (p - 3) / 8
  rcases exists_eps_polyP_mod_phiP hp hp8 hp11 with ⟨eps, heps_pm, hP_mod⟩
  suffices heps_eq : eps = (-1 : Int) ^ k by
    rwa [heps_eq] at hP_mod
  -- Apply polyShiftOneSub to Φ_p(X) ∣ (P(X) - eps * p^k)
  rcases hP_mod with ⟨Q, hQ⟩
  have hshift_dvd : PolyDvd (psiP p) (polySub (polyShiftOneSub (polyP p)) [eps * (p : Int) ^ k]) := by
    refine ⟨polyShiftOneSub Q, ?_⟩
    have h1 := polyCompLinear_congr 1 (-1) hQ
    have h2 := polyCompLinear_mul 1 (-1) (phiP p) Q
    have h3 := polyShiftOneSub_sub (polyP p) [eps * (p : Int) ^ k]
    have hconst : PolyEq (polyShiftOneSub [eps * (p : Int) ^ k]) [eps * (p : Int) ^ k] := fun j => by
      unfold polyShiftOneSub; simp only [polyCompLinear]
      rw [coeff_add, polyMul_zero_right [1, -1] j, coeff_nil, Int.add_zero]
    exact polyEq_trans (polyEq_symm (polyEq_trans h3 (polySub_congr (polyEq_refl _) hconst)))
      (polyEq_trans h1 h2)
  -- Factor T^N out of polyShiftOneSub (polyP p) where N = (orderedPairs (halfRange p)).length = k * (p - 1)
  let pairs := orderedPairs (halfRange p)
  have hN_eq : pairs.length = k * (p - 1) := by
    have h2 := orderedPairs_length (halfRange p)
    have hlen : (halfRange p).length = 4 * k + 1 := by simp [halfRange]; omega
    rw [hlen, Nat.add_sub_cancel] at h2
    have h8 : (4 * k + 1) * (4 * k) = 2 * (k * (p - 1)) := by
      have : p - 1 = 2 * (4 * k + 1) := by omega
      rw [this, Nat.mul_comm (4 * k + 1) (4 * k), show 4 * k = 2 * (2 * k) by omega]
      rw [Nat.mul_assoc 2, Nat.mul_assoc 2, Nat.mul_left_comm k 2]
    dsimp [pairs]; omega
  -- For each pair (i, j), shift(X^(r_j) - X^(r_i)) = T * U_{ij}(T) with U_{ij}(0) = r_i - r_j!
  let factorShift : Nat × Nat → List Int := fun ij =>
    polySub (polyPow [1, -1] (ij.2 ^ 2 % p)) (polyPow [1, -1] (ij.1 ^ 2 % p))
  let uFactor : Nat × Nat → List Int := fun ij => (factorShift ij).tail
  have hfactor_T : ∀ ij : Nat × Nat,
      PolyEq (polyShiftOneSub (polySub (polyMonomial 1 (ij.2 ^ 2 % p)) (polyMonomial 1 (ij.1 ^ 2 % p))))
        (polyMul [0, 1] (uFactor ij)) := by
    intro ij
    have h1 := polyEq_trans (polyShiftOneSub_sub _ _)
      (polySub_congr (polyShiftOneSub_monomial_one (ij.2 ^ 2 % p)) (polyShiftOneSub_monomial_one (ij.1 ^ 2 % p)))
    have h0 : coeff (factorShift ij) 0 = 0 := by
      dsimp [factorShift]
      rw [coeff_sub, coeff_one_sub_pow, coeff_one_sub_pow, choose_zero_right, choose_zero_right]
      simp
    have htail : PolyEq (factorShift ij) (polyMul [0, 1] (uFactor ij)) := fun j => by
      rw [coeff_mul_X]
      cases hfs : factorShift ij with
      | nil => cases j <;> simp [uFactor, hfs]
      | cons c cs =>
        cases j with
        | zero =>
          simp only [↓reduceIte]
          have : c = 0 := by rw [hfs] at h0; exact h0
          exact this
        | succ j' => simp [uFactor, hfs]
    exact polyEq_trans h1 htail
  have hu0 : ∀ ij : Nat × Nat, coeff (uFactor ij) 0 = (ij.1 ^ 2 % p : Int) - (ij.2 ^ 2 % p : Int) := by
    intro ij
    have h1 : coeff (uFactor ij) 0 = coeff (factorShift ij) 1 := by
      cases hfs : factorShift ij with
      | nil => simp [uFactor, hfs]
      | cons c cs => simp [uFactor, hfs]
    rw [h1]
    dsimp [factorShift]
    rw [coeff_sub, coeff_one_sub_pow, coeff_one_sub_pow, choose_one, choose_one]
    simp; omega
  -- Product over all pairs: polyShiftOneSub (polyP p) = T^N * U
  let U := polyListProd (pairs.map uFactor)
  have hP_shift_eq : PolyEq (polyShiftOneSub (polyP p)) (polyMul (polyMonomial 1 (k * (p - 1))) U) := by
    unfold polyP
    have h1 := polyShiftOneSub_listProd (pairs.map (fun ij =>
      polySub (polyMonomial 1 (ij.2 ^ 2 % p)) (polyMonomial 1 (ij.1 ^ 2 % p))))
    rw [List.map_map] at h1
    have h2 : PolyEq (polyListProd (pairs.map (polyShiftOneSub ∘ fun ij =>
        polySub (polyMonomial 1 (ij.2 ^ 2 % p)) (polyMonomial 1 (ij.1 ^ 2 % p)))))
        (polyListProd (pairs.map (fun ij => polyMul [0, 1] (uFactor ij)))) := by
      have hgen : ∀ L : List (Nat × Nat),
          PolyEq (polyListProd (L.map (polyShiftOneSub ∘ fun ij =>
            polySub (polyMonomial 1 (ij.2 ^ 2 % p)) (polyMonomial 1 (ij.1 ^ 2 % p)))))
            (polyListProd (L.map (fun ij => polyMul [0, 1] (uFactor ij)))) := by
        intro L; induction L with
        | nil => exact polyEq_refl [1]
        | cons x xs ih =>
          simp only [List.map_cons, polyListProd, Function.comp_def]
          exact polyMul_congr (hfactor_T x) ih
      exact hgen pairs
    have h3 := polyListProd_map_mul pairs (fun _ => [0, 1]) uFactor
    have h4 := polyListProd_map_const pairs [0, 1]
    have h5 := polyPow_monomial_one pairs.length
    have h45 := polyEq_trans h4 h5
    rw [hN_eq] at h45
    exact polyEq_trans h1 (polyEq_trans h2 (polyEq_trans h3 (polyMul_congr h45 (polyEq_refl U))))
  -- Compute coeff U 0 ≡ 1 [MOD p] using full_diff_sq_prod_mod8_eq3!
  have hcoeff_prod0 : ∀ (Ps : List (List Int)), coeff (polyListProd Ps) 0 = listProdInt (Ps.map (fun P => coeff P 0)) := by
    intro Ps; induction Ps with
    | nil => rfl
    | cons P Ps ih =>
      simp only [polyListProd, List.map_cons, listProdInt_cons]
      rw [coeff_mul]
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
                 listSumInt_cons, listSumInt_nil, Int.add_zero, Nat.sub_zero, ih]
  have hU0_cong : coeff U 0 ≡ 1 [MOD p] := by
    dsimp [U]
    rw [hcoeff_prod0, List.map_map]
    have hmap_u : pairs.map ((fun P => coeff P 0) ∘ uFactor) =
        pairs.map (fun ij => -((ij.2 ^ 2 % p : Int) - (ij.1 ^ 2 % p : Int))) := by
      apply List.map_congr_left
      intro ij _; simp only [Function.comp_def, hu0]; omega
    rw [hmap_u]
    have hneg_prod : listProdInt (pairs.map (fun ij => -((ij.2 ^ 2 % p : Int) - (ij.1 ^ 2 % p : Int)))) =
        (-1 : Int) ^ pairs.length * listProdInt (pairs.map (fun ij => (ij.2 ^ 2 % p : Int) - (ij.1 ^ 2 % p : Int))) := by
      have h1 : pairs.map (fun ij => -((ij.2 ^ 2 % p : Int) - (ij.1 ^ 2 % p : Int))) =
          pairs.map (fun ij => (-1 : Int) * ((ij.2 ^ 2 % p : Int) - (ij.1 ^ 2 % p : Int))) := by
        apply List.map_congr_left; intro ij _; omega
      rw [h1, listProdInt_map_mul, listProdInt_map_const]
    rw [hneg_prod, hN_eq]
    have hNeven : (-1 : Int) ^ (k * (p - 1)) = 1 := by
      have : k * (p - 1) = 2 * (k * ((p - 1) / 2)) := by
        have hp1 : p - 1 = 2 * ((p - 1) / 2) := by omega
        conv => lhs; rw [hp1]
        rw [Nat.mul_left_comm]
      rw [this, neg_one_pow_two_mul]
    rw [hNeven, Int.one_mul]
    have hmod_prod : listProdInt (pairs.map (fun ij => (ij.2 ^ 2 % p : Int) - (ij.1 ^ 2 % p : Int))) ≡
        listProdInt (pairs.map (fun ij => (ij.2 : Int) ^ 2 - (ij.1 : Int) ^ 2)) [MOD p] := by
      have hgen : ∀ L : List (Nat × Nat),
          listProdInt (L.map (fun ij => (ij.2 ^ 2 % p : Int) - (ij.1 ^ 2 % p : Int))) ≡
          listProdInt (L.map (fun ij => (ij.2 : Int) ^ 2 - (ij.1 : Int) ^ 2)) [MOD p] := by
        intro L; induction L with
        | nil => exact cong_refl p 1
        | cons ij rest ih =>
          simp only [List.map_cons, listProdInt_cons]
          have hc : ∀ x : Nat, ((x ^ 2 % p : Nat) : Int) ≡ (x : Int) ^ 2 [MOD p] := fun x => by
            unfold Cong
            rw [Int.natCast_emod, Int.natCast_pow]
            have hdiv := Int.mul_ediv_add_emod ((x : Int) ^ 2) (p : Int)
            refine ⟨-((x : Int) ^ 2 / (p : Int)), ?_⟩
            rw [Int.mul_neg]; omega
          exact cong_mul (cong_sub (hc ij.2) (hc ij.1)) ih
      exact hgen pairs
    exact cong_trans hmod_prod (full_diff_sq_prod_mod8_eq3 hp hp8)
  -- Now use Ψ_p(T) = T^(p-1) + p * H(T): p * H(T) ≡ -T^(p-1) [MOD Ψ_p(T)]
  have hpH_mod : PolyMod (psiP p) (polyScaleInt (p : Int) (polyH p)) (polyMonomial (-1) (p - 1)) := by
    unfold PolyMod
    have hsub : PolyEq (polySub (polyScaleInt (p : Int) (polyH p)) (polyMonomial (-1) (p - 1))) (psiP p) := by
      intro j
      rw [(psiP_eq_T_pow_add_p_mul_polyH hp hodd) j, coeff_sub, coeff_add, coeff_monomial, coeff_monomial]
      split <;> omega
    exact polyDvd_congr (polyEq_symm hsub) (polyDvd_refl (psiP p))
  -- Raise to the k-th power: p^k * H(T)^k ≡ (-1)^k * T^(k*(p-1)) [MOD Ψ_p(T)]
  have hpHk_mod : PolyMod (psiP p)
      (polyMul [(p : Int) ^ k] (polyPow (polyH p) k))
      (polyScaleInt ((-1 : Int) ^ k) (polyMonomial 1 (k * (p - 1)))) := by
    have hpow := polyMod_pow hpH_mod k
    have hlhs : PolyEq (polyPow (polyScaleInt (p : Int) (polyH p)) k)
        (polyMul [(p : Int) ^ k] (polyPow (polyH p) k)) := by
      have hgen : ∀ n, PolyEq (polyPow (polyScaleInt (p : Int) (polyH p)) n)
          (polyMul [(p : Int) ^ n] (polyPow (polyH p) n)) := by
        intro n; induction n with
        | zero => exact polyEq_symm (polyMul_one_left [1])
        | succ n' ihn =>
          simp only [polyPow, Int.pow_succ]
          have h1 := polyMul_congr ihn (polyEq_refl (polyScaleInt (p : Int) (polyH p)))
          -- (p^n' * H^n') * (p * H) = (p^n' * p) * (H^n' * H)
          have hsc : PolyEq (polyScaleInt (p : Int) (polyH p)) (polyMul [(p : Int)] (polyH p)) := fun j => by
            simp only [polyMul, coeff_add, coeff_scale]; cases j <;> simp
          have h2 := polyMul_congr (polyEq_refl (polyMul [(p : Int) ^ n'] (polyPow (polyH p) n'))) hsc
          have h3 : PolyEq (polyMul (polyMul [(p : Int) ^ n'] (polyPow (polyH p) n')) (polyMul [(p : Int)] (polyH p)))
              (polyMul (polyMul [(p : Int) ^ n'] [(p : Int)]) (polyMul (polyPow (polyH p) n') (polyH p))) :=
            polyEq_trans (polyMul_assoc [(p : Int) ^ n'] (polyPow (polyH p) n') _)
              (polyEq_trans (polyMul_congr (polyEq_refl _)
                (polyEq_trans (polyEq_symm (polyMul_assoc (polyPow (polyH p) n') [(p : Int)] (polyH p)))
                  (polyEq_trans (polyMul_congr (polyMul_comm (polyPow (polyH p) n') [(p : Int)]) (polyEq_refl _))
                    (polyMul_assoc [(p : Int)] (polyPow (polyH p) n') (polyH p)))))
                (polyEq_symm (polyMul_assoc [(p : Int) ^ n'] [(p : Int)] _)))
          have h4 : PolyEq (polyMul [(p : Int) ^ n'] [(p : Int)]) [(p : Int) ^ n' * (p : Int)] := fun j => by
            simp only [polyMul, coeff_add, coeff_scale]; cases j <;> simp
          exact polyEq_trans h1 (polyEq_trans h2 (polyEq_trans h3 (polyMul_congr h4 (polyEq_refl _))))
      exact hgen k
    have hrhs : PolyEq (polyPow (polyMonomial (-1) (p - 1)) k)
        (polyScaleInt ((-1 : Int) ^ k) (polyMonomial 1 (k * (p - 1)))) := by
      have hgen : ∀ n, PolyEq (polyPow (polyMonomial (-1) (p - 1)) n)
          (polyMonomial ((-1 : Int) ^ n) (n * (p - 1))) := by
        intro n; induction n with
        | zero => intro j; cases j <;> simp [polyPow, polyMonomial]
        | succ n' ihn =>
          simp only [polyPow, Int.pow_succ]
          have hm := polyMonomial_mul ((-1 : Int) ^ n') (-1) (n' * (p - 1)) (p - 1)
          rw [show n' * (p - 1) + (p - 1) = (n' + 1) * (p - 1) by rw [Nat.add_mul, Nat.one_mul]] at hm
          exact polyEq_trans (polyMul_congr ihn (polyEq_refl _)) hm
      refine polyEq_trans (hgen k) (fun j => ?_)
      rw [coeff_scale, coeff_monomial, coeff_monomial]; split <;> simp
    exact polyMod_trans (polyMod_of_polyEq (polyEq_symm hlhs))
      (polyMod_trans hpow (polyMod_of_polyEq hrhs))
  -- Multiply (T^N * U - eps * p^k) by H(T)^k mod Ψ_p(T)
  have hmul_H : PolyDvd (psiP p)
      (polyMul (polyMonomial 1 (k * (p - 1)))
        (polySub (polyMul U (polyPow (polyH p) k)) [eps * (-1 : Int) ^ k])) := by
    have hd1 : PolyDvd (psiP p)
        (polyMul (polySub (polyMul (polyMonomial 1 (k * (p - 1))) U) [eps * (p : Int) ^ k]) (polyPow (polyH p) k)) :=
      polyDvd_mul_right (polyDvd_congr (polySub_congr hP_shift_eq (polyEq_refl _)) hshift_dvd) (polyPow (polyH p) k)
    -- Expand: T^N * (U * H^k) - eps * (p^k * H^k)
    have hexp : PolyEq
        (polyMul (polySub (polyMul (polyMonomial 1 (k * (p - 1))) U) [eps * (p : Int) ^ k]) (polyPow (polyH p) k))
        (polySub (polyMul (polyMonomial 1 (k * (p - 1))) (polyMul U (polyPow (polyH p) k)))
          (polyScaleInt eps (polyMul [(p : Int) ^ k] (polyPow (polyH p) k)))) := by
      have h1 := polyMul_sub_right (polyMul (polyMonomial 1 (k * (p - 1))) U) [eps * (p : Int) ^ k] (polyPow (polyH p) k)
      have h2 := polyMul_assoc (polyMonomial 1 (k * (p - 1))) U (polyPow (polyH p) k)
      have h3 : PolyEq (polyMul [eps * (p : Int) ^ k] (polyPow (polyH p) k))
          (polyScaleInt eps (polyMul [(p : Int) ^ k] (polyPow (polyH p) k))) := fun j => by
        simp only [polyMul, coeff_add, coeff_scale, Int.mul_assoc]; cases j <;> simp
      exact polyEq_trans h1 (polySub_congr h2 h3)
    have hd2 : PolyDvd (psiP p)
        (polySub (polyMul (polyMonomial 1 (k * (p - 1))) (polyMul U (polyPow (polyH p) k)))
          (polyScaleInt eps (polyMul [(p : Int) ^ k] (polyPow (polyH p) k)))) :=
      polyDvd_congr hexp hd1
    have hsc_mod : PolyDvd (psiP p)
        (polyScaleInt eps (polySub (polyMul [(p : Int) ^ k] (polyPow (polyH p) k))
          (polyScaleInt ((-1 : Int) ^ k) (polyMonomial 1 (k * (p - 1)))))) :=
      polyDvd_scale eps hpHk_mod
    have hadd := polyDvd_add hd2 hsc_mod
    have hclean : PolyEq
        (polyAddInt
          (polySub (polyMul (polyMonomial 1 (k * (p - 1))) (polyMul U (polyPow (polyH p) k)))
            (polyScaleInt eps (polyMul [(p : Int) ^ k] (polyPow (polyH p) k))))
          (polyScaleInt eps (polySub (polyMul [(p : Int) ^ k] (polyPow (polyH p) k))
            (polyScaleInt ((-1 : Int) ^ k) (polyMonomial 1 (k * (p - 1)))))))
        (polyMul (polyMonomial 1 (k * (p - 1)))
          (polySub (polyMul U (polyPow (polyH p) k)) [eps * (-1 : Int) ^ k])) := by
      have hr : PolyEq
          (polyMul (polyMonomial 1 (k * (p - 1))) (polySub (polyMul U (polyPow (polyH p) k)) [eps * (-1 : Int) ^ k]))
          (polySub (polyMul (polyMonomial 1 (k * (p - 1))) (polyMul U (polyPow (polyH p) k)))
            (polyScaleInt eps (polyScaleInt ((-1 : Int) ^ k) (polyMonomial 1 (k * (p - 1)))))) := by
        have hs := polyMul_sub_left (polyMonomial 1 (k * (p - 1))) (polyMul U (polyPow (polyH p) k)) [eps * (-1 : Int) ^ k]
        have hc : PolyEq (polyMul (polyMonomial 1 (k * (p - 1))) [eps * (-1 : Int) ^ k])
            (polyScaleInt eps (polyScaleInt ((-1 : Int) ^ k) (polyMonomial 1 (k * (p - 1))))) := fun j => by
          rw [polyMul_comm _ _ j]; simp only [polyMul, coeff_add, coeff_scale]
          cases j <;> simp [Int.mul_assoc]
        exact polyEq_trans hs (polySub_congr (polyEq_refl _) hc)
      intro j
      rw [hr j, coeff_add, coeff_sub, coeff_scale, coeff_sub, coeff_scale, coeff_scale, coeff_sub, coeff_scale]
      rw [Int.mul_sub]
      omega
    exact polyDvd_congr hclean hadd
  -- Cancel T^(k*(p-1)) and take constant term mod p!
  have hdvd_V := cancel_T_pow_dvd_psiP hp (k * (p - 1)) _ hmul_H
  have hp_dvd0 := dvd_coeff_zero_of_psiP_dvd hp hdvd_V
  -- Evaluate coeff 0 of U * H^k - eps * (-1)^k
  have hH0 : coeff (polyH p) 0 = 1 := by
    rw [coeff_polyH hp]
    have h0lt : 0 < p - 1 := by omega
    simp only [h0lt, ↓reduceIte, Int.pow_zero, Int.one_mul, Nat.zero_add, choose_one, Nat.div_self (by omega : p > 0)]
    rfl
  have hHk0 : ∀ n, coeff (polyPow (polyH p) n) 0 = 1 := by
    intro n; induction n with
    | zero => rfl
    | succ n' ihn =>
      simp only [polyPow]; rw [coeff_mul]
      simp [List.range_succ, ihn, hH0]
  have hV0 : coeff (polySub (polyMul U (polyPow (polyH p) k)) [eps * (-1 : Int) ^ k]) 0 =
      coeff U 0 - eps * (-1 : Int) ^ k := by
    rw [coeff_sub, coeff_mul]
    simp [List.range_succ, hHk0 k]
  rw [hV0] at hp_dvd0
  have hcong_eps : (1 : Int) ≡ eps * (-1 : Int) ^ k [MOD p] :=
    cong_trans (cong_symm hU0_cong) hp_dvd0
  -- Since eps * (-1)^k ∈ {1, -1} and p ≥ 11, eps * (-1)^k = 1 → eps = (-1)^k!
  have hprod_pm : eps * (-1 : Int) ^ k = 1 ∨ eps * (-1 : Int) ^ k = -1 := by
    have hk_pm : (-1 : Int) ^ k = 1 ∨ (-1 : Int) ^ k = -1 := by
      by_cases h : k % 2 = 0
      · left; rw [show k = 2 * (k / 2) by omega, neg_one_pow_two_mul]
      · right; rw [show k = 2 * (k / 2) + 1 by omega, neg_one_pow_two_mul_add_one]
    rcases heps_pm with h1 | h1 <;> rcases hk_pm with h2 | h2 <;> simp [h1, h2]
  rcases hprod_pm with h1 | hneg1
  · have hmul := congrArg (· * (-1 : Int) ^ k) h1
    rw [Int.mul_assoc, ← Int.pow_add, show k + k = 2 * k by omega, neg_one_pow_two_mul, Int.mul_one, Int.one_mul] at hmul
    exact hmul
  · exfalso
    rw [hneg1] at hcong_eps
    rcases hcong_eps with ⟨t, ht⟩
    have h2 : (p : Int) * t = 2 := by omega
    have ht_pos : t ≥ 1 := by
      by_cases hle : t ≤ 0
      · have : (p : Int) * t ≤ (p : Int) * 0 := Int.mul_le_mul_of_nonneg_left hle (by omega)
        omega
      · omega
    have : (p : Int) * 1 ≤ (p : Int) * t := Int.mul_le_mul_of_nonneg_left ht_pos (by omega)
    omega

/-! ### Section 4: Chebyshev Lift + Dyadic Bisection Forces `2 ∣ Npow p 2` -/

theorem polyCompSq_dvd {A B : List Int} (h : PolyDvd A B) :
    PolyDvd (polyCompSq A) (polyCompSq B) := by
  rcases h with ⟨Q, hQ⟩
  exact ⟨polyCompSq Q, polyEq_trans (polyCompSq_congr hQ) (polyCompSq_mul A Q)⟩

theorem polyLiftCheb_const (M : Nat) (c : Int) :
    PolyEq (polyLiftCheb M [c]) (polyMonomial c M) := by
  cases M with
  | zero => intro k; cases k <;> simp [polyLiftCheb, polyMonomial]
  | succ m =>
    intro k
    simp only [polyLiftCheb, coeff_add, polyMul_zero_right [1, 0, 1] k, coeff_nil, Int.add_zero]

theorem polyLiftCheb_four_sub_sq :
    PolyEq (polyLiftCheb 2 [4, 0, -1]) (polyScaleInt (-1) (polyMul [-1, 0, 1] [-1, 0, 1])) := by
  intro k
  -- Direct check for k = 0, 1, 2, 3, 4, and k ≥ 5!
  cases k with
  | zero => rfl
  | succ k1 =>
    cases k1 with
    | zero => rfl
    | succ k2 =>
      cases k2 with
      | zero => rfl
      | succ k3 =>
        cases k3 with
        | zero => rfl
        | succ k4 =>
          cases k4 with
          | zero => rfl
          | succ k5 =>
            simp [polyLiftCheb, polyMul, polyAddInt, polyScaleInt, polyMonomial]

theorem polyLiftCheb_pow (d L : Nat) {A : List Int} (hA : ∀ k > d, coeff A k = 0) :
    PolyEq (polyLiftCheb (d * L) (polyPow A L)) (polyPow (polyLiftCheb d A) L) := by
  induction L with
  | zero =>
    simp only [Nat.mul_zero, polyPow]; intro k; cases k <;> simp [polyLiftCheb]
  | succ l ihl =>
    have hAl : ∀ k > d * l, coeff (polyPow A l) k = 0 := by
      clear ihl
      induction l with
      | zero => intro k hk; cases k with | zero => omega | succ _ => rfl
      | succ l' ihl' =>
        intro k hk; simp only [polyPow, coeff_mul]
        have h0 : ∀ M : List Nat,
            listSumInt (M.map (fun i => coeff (polyPow A l') i * coeff A (k - i))) = 0 := by
          intro M; induction M with
          | nil => rfl
          | cons x xs ihM =>
            simp only [List.map_cons, listSumInt_cons, ihM, Int.add_zero]
            by_cases hx : x > d * l'
            · rw [ihl' x hx, Int.zero_mul]
            · rw [hA (k - x) (by rw [Nat.mul_succ] at hk; omega), Int.mul_zero]
        exact h0 _
    rw [Nat.mul_succ]
    simp only [polyPow]
    exact polyEq_trans (polyLiftCheb_mul (d * l) d hAl hA) (polyMul_congr ihl (polyEq_refl _))

theorem listSumNat_orderedPairs_add (L : List Nat) :
    listSumNat ((orderedPairs L).map (fun ab => ab.1 + ab.2)) = (L.length - 1) * listSumNat L := by
  induction L with
  | nil => simp [orderedPairs]
  | cons x xs ih =>
    simp only [orderedPairs, List.map_append, listSumNat_append, List.map_map,
               List.length_cons, Nat.add_sub_cancel, listSumNat_cons, Nat.mul_add, ih]
    have hhead : ∀ (M : List Nat), listSumNat (M.map (fun y => x + y)) = M.length * x + listSumNat M := by
      intro M; induction M with | nil => simp | cons y ys ihM => simp [ihM, Nat.add_mul]; omega
    have hmap : (xs.map (fun y => (x, y))).map (fun ab => ab.1 + ab.2) = xs.map (fun y => x + y) := by
      rw [List.map_map]; rfl
    rw [← List.map_map, hmap, hhead]
    cases h : xs.length with
    | zero =>
      have : xs = [] := List.eq_nil_of_length_eq_zero h
      subst this; simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have h1 : (m + 1) * listSumNat xs = m * listSumNat xs + listSumNat xs := by rw [Nat.add_mul, Nat.one_mul]
      have h2 : (m + 1) * x = m * x + x := by rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Key Theorem: For prime `p ≡ 3 (mod 8)` (`p ≥ 11`), `Npow p 2` is EVEN (`Npow p 2 % 2 = 0`)! -/
theorem n2_even_mod8_eq3 {p : Nat} (hp : IsPrime p) (hp8 : p % 8 = 3) (hp11 : p ≥ 11) :
    Npow p 2 % 2 = 0 := by
  by_cases heven : Npow p 2 % 2 = 0
  · exact heven
  · exfalso
    have hN2_odd : Npow p 2 % 2 = 1 := by omega
    have hodd : p % 2 = 1 := by omega
    let k := (p - 3) / 8
    let L := k * (4 * k + 1)
    let pairs := orderedPairs (halfRange p)
    have hpairs_len : pairs.length = 2 * L := by
      have h2 := orderedPairs_length (halfRange p)
      have hlen : (halfRange p).length = 4 * k + 1 := by simp [halfRange]; omega
      rw [hlen, Nat.add_sub_cancel] at h2
      have h4 : (4 * k + 1) * (4 * k) = 2 * (2 * L) := by
        dsimp [L]
        calc (4 * k + 1) * (4 * k) = (4 * k) * (4 * k + 1) := Nat.mul_comm _ _
          _ = (2 * (2 * k)) * (4 * k + 1) := by congr 1; omega
          _ = 2 * (2 * (k * (4 * k + 1))) := by rw [Nat.mul_assoc 2 (2 * k), Nat.mul_assoc 2 k]
      dsimp [pairs]; omega
    -- Step 1: Apply polyCompSq to P(X) ≡ (-1)^k * p^k [MOD Φ_p(X)]
    have hP_sq_dvd : PolyDvd (polyCompSq (phiP p))
        (polySub (polyCompSq (polyP p)) [(-1 : Int) ^ k * (p : Int) ^ k]) := by
      have h1 := polyCompSq_dvd (polyP_mod_phiP_exact_sign hp hp8 hp11)
      have h2 := polyCompSq_sub (polyP p) [(-1 : Int) ^ k * (p : Int) ^ k]
      have h3 : PolyEq (polyCompSq [(-1 : Int) ^ k * (p : Int) ^ k]) [(-1 : Int) ^ k * (p : Int) ^ k] := fun j => by
        cases j with | zero => rfl | succ j' => cases j' <;> rfl
      exact polyDvd_congr (polyEq_trans h2 (polySub_congr (polyEq_refl _) h3)) h1
    -- Step 2: Factor each term of polyCompSq (polyP p)!
    let rOf : Nat → Nat := fun i => i ^ 2 % p
    let dOf : Nat × Nat → Nat := fun ij => if rOf ij.1 < rOf ij.2 then rOf ij.2 - rOf ij.1 else rOf ij.1 - rOf ij.2
    let minOf : Nat × Nat → Nat := fun ij => if rOf ij.1 < rOf ij.2 then rOf ij.1 else rOf ij.2
    let sgnOf : Nat × Nat → Int := fun ij => if rOf ij.1 > rOf ij.2 then -1 else 1
    let ds := pairs.map dOf
    have hds_bounds : ∀ d ∈ ds, 1 ≤ d ∧ d < p := by
      intro d hd
      rcases List.mem_map.mp hd with ⟨ij, hij, rfl⟩
      have hm := mem_orderedPairs_of_mem hij
      have hne_i : ij.1 ≠ ij.2 := mem_orderedPairs_of_pairwise (nodup_halfRange p) hij
      have hne_r : rOf ij.1 ≠ rOf ij.2 := fun h => hne_i (sq_inj_on_halfRange hp hodd ij.1 hm.1 ij.2 hm.2 h)
      have hb1 := mem_qrList_bounds hp (List.mem_map.mpr ⟨ij.1, hm.1, rfl⟩)
      have hb2 := mem_qrList_bounds hp (List.mem_map.mpr ⟨ij.2, hm.2, rfl⟩)
      dsimp only [dOf, rOf] at hne_r ⊢
      split <;> omega
    -- Single-factor identity: polyCompSq (X^(r_j) - X^(r_i)) = sgn * Y^(2*min) * [-1,0,1] * lift_{d-1}(S_d)
    have hfac_single : ∀ ij ∈ pairs,
        PolyEq (polyCompSq (polySub (polyMonomial 1 (rOf ij.2)) (polyMonomial 1 (rOf ij.1))))
          (polyMul (polyMul [sgnOf ij] (polyMonomial 1 (2 * minOf ij)))
            (polyMul [-1, 0, 1] (polyLiftCheb (dOf ij - 1) (chebS (dOf ij))))) := by
      intro ij hij
      have hm := mem_orderedPairs_of_mem hij
      have hne_i : ij.1 ≠ ij.2 := mem_orderedPairs_of_pairwise (nodup_halfRange p) hij
      have hne_r : rOf ij.1 ≠ rOf ij.2 := fun h => hne_i (sq_inj_on_halfRange hp hodd ij.1 hm.1 ij.2 hm.2 h)
      have hd_ge1 : dOf ij ≥ 1 := (hds_bounds (dOf ij) (List.mem_map.mpr ⟨ij, hij, rfl⟩)).1
      have hcheb := polyLiftCheb_chebS (dOf ij) hd_ge1
      have hcs := polyEq_trans (polyCompSq_sub (polyMonomial 1 (rOf ij.2)) (polyMonomial 1 (rOf ij.1)))
        (polySub_congr (polyCompSq_monomial 1 (rOf ij.2)) (polyCompSq_monomial 1 (rOf ij.1)))
      refine polyEq_trans hcs ?_
      refine polyEq_trans ?_ (polyMul_congr (polyEq_refl _) (polyEq_symm hcheb))
      dsimp [sgnOf, minOf, dOf]
      by_cases hlt : rOf ij.1 < rOf ij.2
      · have hng : ¬ (rOf ij.1 > rOf ij.2) := by omega
        simp only [hlt, hng, ↓reduceIte]
        have h1 := polyMul_one_left (polyMonomial 1 (2 * rOf ij.1))
        have h2 := polyMul_sub_left (polyMonomial 1 (2 * rOf ij.1)) (polyMonomial 1 (2 * (rOf ij.2 - rOf ij.1))) [1]
        have h3 := polyMonomial_mul 1 1 (2 * rOf ij.1) (2 * (rOf ij.2 - rOf ij.1))
        rw [Int.one_mul, show 2 * rOf ij.1 + 2 * (rOf ij.2 - rOf ij.1) = 2 * rOf ij.2 by omega] at h3
        exact polyEq_symm (polyEq_trans (polyMul_congr h1 (polyEq_refl _))
          (polyEq_trans h2 (polySub_congr h3 (polyMul_one_right _))))
      · have hgt : rOf ij.1 > rOf ij.2 := by omega
        simp only [hlt, hgt, ↓reduceIte]
        have h2 := polyMul_sub_left (polyMonomial 1 (2 * rOf ij.2)) (polyMonomial 1 (2 * (rOf ij.1 - rOf ij.2))) [1]
        have h3 := polyMonomial_mul 1 1 (2 * rOf ij.2) (2 * (rOf ij.1 - rOf ij.2))
        rw [Int.one_mul, show 2 * rOf ij.2 + 2 * (rOf ij.1 - rOf ij.2) = 2 * rOf ij.1 by omega] at h3
        have hinner := polyEq_trans h2 (polySub_congr h3 (polyMul_one_right _))
        have hassoc := polyMul_assoc [-1] (polyMonomial 1 (2 * rOf ij.2)) (polySub (polyMonomial 1 (2 * (rOf ij.1 - rOf ij.2))) [1])
        have hcomb := polyEq_trans hassoc (polyMul_congr (polyEq_refl [-1]) hinner)
        intro j
        rw [hcomb j]; simp only [polyMul, coeff_add, coeff_scale, coeff_sub]
        cases j <;> simp <;> omega
    -- Product over all pairs:
    let A := listSumNat (pairs.map (fun ij => 2 * minOf ij))
    let D_ds := listSumNat (ds.map (fun d => d - 1))
    let M := 2 * L + D_ds
    let F := polyMul (polyPow [4, 0, -1] L) (polyListProd (ds.map chebS))
    -- Show polyListProd (ds.map (fun d => polyLiftCheb (d - 1) (chebS d))) = polyLiftCheb D_ds (polyListProd (ds.map chebS))
    have hprod_cheb : PolyEq
        (polyListProd (ds.map (fun d => polyLiftCheb (d - 1) (chebS d))))
        (polyLiftCheb D_ds (polyListProd (ds.map chebS))) := by
      have hgen : ∀ (es : List Nat), (∀ d ∈ es, 1 ≤ d ∧ d < p) →
          (∀ j > listSumNat (es.map (fun d => d - 1)), coeff (polyListProd (es.map chebS)) j = 0) ∧
          PolyEq (polyListProd (es.map (fun d => polyLiftCheb (d - 1) (chebS d))))
            (polyLiftCheb (listSumNat (es.map (fun d => d - 1))) (polyListProd (es.map chebS))) := by
        intro es hes
        induction es with
        | nil =>
          refine ⟨fun j hj => by cases j with | zero => simp at hj | succ _ => rfl, ?_⟩
          intro j; cases j <;> simp [polyListProd, polyLiftCheb]
        | cons d rest ih =>
          have hd_b := hes d (by simp)
          have hih := ih (fun x hx => hes x (by simp [hx]))
          refine ⟨?_, ?_⟩
          · intro j hj
            simp only [List.map_cons, polyListProd, listSumNat_cons] at hj ⊢
            rw [coeff_mul]
            have h0 : ∀ W : List Nat,
                listSumInt (W.map (fun i => coeff (chebS d) i * coeff (polyListProd (rest.map chebS)) (j - i))) = 0 := by
              intro W; induction W with
              | nil => rfl
              | cons x xs ihW =>
                simp only [List.map_cons, listSumInt_cons, ihW, Int.add_zero]
                by_cases hx : x ≥ d
                · rw [chebS_coeff_gt d x hx, Int.zero_mul]
                · rw [hih.1 (j - x) (by omega), Int.mul_zero]
            exact h0 _
          · simp only [List.map_cons, polyListProd, listSumNat_cons]
            have hm := polyLiftCheb_mul (d - 1) (listSumNat (rest.map (fun r => r - 1)))
              (fun j hj => chebS_coeff_gt d j (by omega)) hih.1
            exact polyEq_trans (polyMul_congr (polyEq_refl _) hih.2) (polyEq_symm hm)
      exact (hgen ds hds_bounds).2
    -- Degree bound for F: ∀ j > M, coeff F j = 0
    have h4u_deg : ∀ j > 2 * L, coeff (polyPow [4, 0, -1] L) j = 0 := by
      have h1 : ∀ j > 2, coeff [4, 0, -1] j = 0 := fun j hj => by
        cases j with | zero => omega | succ j1 => cases j1 with | zero => omega | succ j2 => cases j2 with | zero => omega | succ _ => rfl
      have hgen : ∀ n j, j > 2 * n → coeff (polyPow [4, 0, -1] n) j = 0 := by
        intro n; induction n with
        | zero => intro j hj; cases j with | zero => omega | succ _ => rfl
        | succ n' ihn =>
          intro j hj; simp only [polyPow, coeff_mul]
          have h0 : ∀ W : List Nat,
              listSumInt (W.map (fun i => coeff (polyPow [4, 0, -1] n') i * coeff [4, 0, -1] (j - i))) = 0 := by
            intro W; induction W with
            | nil => rfl
            | cons x xs ihW =>
              simp only [List.map_cons, listSumInt_cons, ihW, Int.add_zero]
              by_cases hx : x > 2 * n'
              · rw [ihn x hx, Int.zero_mul]
              · rw [h1 (j - x) (by omega), Int.mul_zero]
          exact h0 _
      exact hgen L
    have hds_deg : ∀ j > D_ds, coeff (polyListProd (ds.map chebS)) j = 0 := by
      have hgen : ∀ es : List Nat, (∀ d ∈ es, 1 ≤ d ∧ d < p) →
          ∀ j > listSumNat (es.map (fun d => d - 1)), coeff (polyListProd (es.map chebS)) j = 0 := by
        intro es hes; induction es with
        | nil => intro j hj; cases j with | zero => simp at hj | succ _ => rfl
        | cons d rest ih =>
          intro j hj; simp only [List.map_cons, polyListProd, listSumNat_cons] at hj ⊢; rw [coeff_mul]
          have hd_b := hes d (by simp)
          have h0 : ∀ W : List Nat,
              listSumInt (W.map (fun i => coeff (chebS d) i * coeff (polyListProd (rest.map chebS)) (j - i))) = 0 := by
            intro W; induction W with
            | nil => rfl
            | cons x xs ihW =>
              simp only [List.map_cons, listSumInt_cons, ihW, Int.add_zero]
              by_cases hx : x ≥ d
              · rw [chebS_coeff_gt d x hx, Int.zero_mul]
              · rw [ih (fun x hx => hes x (by simp [hx])) (j - x) (by omega), Int.mul_zero]
          exact h0 _
      exact hgen ds hds_bounds
    have hF_deg : ∀ j > M, coeff F j = 0 := by
      intro j hj; dsimp [F, M] at hj ⊢; rw [coeff_mul]
      have h0 : ∀ W : List Nat,
          listSumInt (W.map (fun i => coeff (polyPow [4, 0, -1] L) i * coeff (polyListProd (ds.map chebS)) (j - i))) = 0 := by
        intro W; induction W with
        | nil => rfl
        | cons x xs ihW =>
          simp only [List.map_cons, listSumInt_cons, ihW, Int.add_zero]
          by_cases hx : x > 2 * L
          · rw [h4u_deg x hx, Int.zero_mul]
          · rw [hds_deg (j - x) (by omega), Int.mul_zero]
      exact h0 _
    -- Compute ([-1, 0, 1])^(2 * L) = (-1)^L * lift_{2*L}((4 - u^2)^L)
    have hneg_sq_pow : PolyEq (polyPow [-1, 0, 1] (2 * L))
        (polyMul [(-1 : Int) ^ L] (polyLiftCheb (2 * L) (polyPow [4, 0, -1] L))) := by
      have h2L : ∀ n, PolyEq (polyPow [-1, 0, 1] (2 * n))
          (polyMul [(-1 : Int) ^ n] (polyPow (polyLiftCheb 2 [4, 0, -1]) n)) := by
        intro n; induction n with
        | zero => exact polyEq_symm (polyMul_one_left [1])
        | succ n' ihn =>
          rw [show 2 * (n' + 1) = (2 * n' + 1) + 1 by omega]
          simp only [polyPow, Int.pow_succ]
          have h1 : PolyEq (polyMul (polyMul (polyPow [-1, 0, 1] (2 * n')) [-1, 0, 1]) [-1, 0, 1])
              (polyMul (polyPow [-1, 0, 1] (2 * n')) (polyMul [-1, 0, 1] [-1, 0, 1])) :=
            polyMul_assoc _ _ _
          have hsq : PolyEq (polyMul [-1, 0, 1] [-1, 0, 1]) (polyMul [-1] (polyLiftCheb 2 [4, 0, -1])) := by
            have h := polyLiftCheb_four_sub_sq
            intro j; have hj := h j
            rw [coeff_scale] at hj
            have hmul1 : coeff (polyMul [-1] (polyLiftCheb 2 [4, 0, -1])) j =
                (-1 : Int) * coeff (polyLiftCheb 2 [4, 0, -1]) j := by
              simp only [polyMul, coeff_add, coeff_scale]; cases j <;> simp
            rw [hmul1, hj]; omega
          have h2 := polyEq_trans h1 (polyMul_congr ihn hsq)
          -- ([-1^n'] * lift^n') * ([-1] * lift) = ([-1^n' * -1]) * (lift^n' * lift)
          have h3 : PolyEq (polyMul (polyMul [(-1 : Int) ^ n'] (polyPow (polyLiftCheb 2 [4, 0, -1]) n'))
              (polyMul [-1] (polyLiftCheb 2 [4, 0, -1])))
              (polyMul (polyMul [(-1 : Int) ^ n'] [-1])
                (polyMul (polyPow (polyLiftCheb 2 [4, 0, -1]) n') (polyLiftCheb 2 [4, 0, -1]))) :=
            polyEq_trans (polyMul_assoc [(-1 : Int) ^ n'] _ _)
              (polyEq_trans (polyMul_congr (polyEq_refl _)
                (polyEq_trans (polyEq_symm (polyMul_assoc _ [-1] _))
                  (polyEq_trans (polyMul_congr (polyMul_comm _ [-1]) (polyEq_refl _))
                    (polyMul_assoc [-1] _ _))))
                (polyEq_symm (polyMul_assoc [(-1 : Int) ^ n'] [-1] _)))
          have h4 : PolyEq (polyMul [(-1 : Int) ^ n'] [-1]) [(-1 : Int) ^ n' * -1] := fun j => by
            simp only [polyMul, coeff_add, coeff_scale]; cases j <;> simp
          exact polyEq_trans h2 (polyEq_trans h3 (polyMul_congr h4 (polyEq_refl _)))
      have hl := polyLiftCheb_pow 2 L (A := [4, 0, -1]) (fun j hj => by
        cases j with | zero => omega | succ j1 => cases j1 with | zero => omega | succ j2 => cases j2 with | zero => omega | succ _ => rfl)
      exact polyEq_trans (h2L L) (polyMul_congr (polyEq_refl _) (polyEq_symm hl))
    -- Compute product of signs [sgnOf ij] over pairs = [(-1)^(Npow p 2)] = [-1] (since Npow p 2 is odd!)
    have hsgn_prod : PolyEq (polyListProd (pairs.map (fun ij => [sgnOf ij]))) [-1] := by
      have hgen : ∀ (P : List (Nat × Nat)) (f : Nat × Nat → Int),
          PolyEq (polyListProd (P.map (fun x => [f x]))) [listProdInt (P.map f)] := by
        intro P f; induction P with
        | nil => exact polyEq_refl [1]
        | cons x xs ih =>
          simp only [List.map_cons, polyListProd, listProdInt_cons]
          have h1 := polyMul_congr (polyEq_refl [f x]) ih
          intro j; rw [h1 j]; simp only [polyMul, coeff_add, coeff_scale]; cases j <;> simp
      have hN2_eq : listProdInt (pairs.map sgnOf) = (-1 : Int) ^ (Npow p 2) := by
        have h1 : Npow p 2 = (pairs.filter (fun ij => decide (rOf ij.1 > rOf ij.2))).length := by
          unfold Npow; exact invCount_eq_filter_orderedPairs (halfRange p) rOf
        rw [h1]
        have hmap_eq : pairs.map sgnOf =
            pairs.map (fun ij => if decide (rOf ij.1 > rOf ij.2) then (-1 : Int) else 1) := by
          apply List.map_congr_left; intro ij _
          dsimp [sgnOf]; by_cases h : rOf ij.1 > rOf ij.2 <;> simp [h]
        rw [hmap_eq]
        exact listProdInt_map_neg_one_pow pairs (fun ij => decide (rOf ij.1 > rOf ij.2))
      have hodd_pow : (-1 : Int) ^ (Npow p 2) = -1 := by
        rw [show Npow p 2 = 2 * (Npow p 2 / 2) + 1 by omega, neg_one_pow_two_mul_add_one]
      rw [hodd_pow] at hN2_eq
      rw [← hN2_eq]; exact hgen pairs sgnOf
    -- Assemble full product: polyCompSq (polyP p) = [ - (-1)^k ] * Y^A * polyLiftCheb M F!
    have hL_sign : (-1 : Int) ^ L = (-1 : Int) ^ k := by
      have hpar : L % 2 = k % 2 := by
        dsimp [L]
        have h4 : k * (4 * k) = 2 * (2 * k * k) := by
          calc k * (4 * k) = 4 * (k * k) := Nat.mul_left_comm k 4 k
            _ = (2 * 2) * (k * k) := rfl
            _ = 2 * (2 * (k * k)) := Nat.mul_assoc 2 2 (k * k)
            _ = 2 * (2 * k * k) := by rw [Nat.mul_assoc 2 k k]
        rw [Nat.mul_add, Nat.mul_one, h4]
        omega
      by_cases hk : k % 2 = 0
      · rw [show L = 2 * (L / 2) by omega, show k = 2 * (k / 2) by omega, neg_one_pow_two_mul, neg_one_pow_two_mul]
      · rw [show L = 2 * (L / 2) + 1 by omega, show k = 2 * (k / 2) + 1 by omega, neg_one_pow_two_mul_add_one, neg_one_pow_two_mul_add_one]
    have hP_lift : PolyEq (polyCompSq (polyP p))
        (polyMul [-((-1 : Int) ^ k)] (polyMul (polyMonomial 1 A) (polyLiftCheb M F))) := by
      unfold polyP
      have h1 := polyCompSq_listProd (pairs.map (fun ij =>
        polySub (polyMonomial 1 (rOf ij.2)) (polyMonomial 1 (rOf ij.1))))
      rw [List.map_map] at h1
      have h2 : PolyEq (polyListProd (pairs.map (polyCompSq ∘ fun ij =>
          polySub (polyMonomial 1 (rOf ij.2)) (polyMonomial 1 (rOf ij.1)))))
          (polyListProd (pairs.map (fun ij =>
            polyMul (polyMul [sgnOf ij] (polyMonomial 1 (2 * minOf ij)))
              (polyMul [-1, 0, 1] (polyLiftCheb (dOf ij - 1) (chebS (dOf ij))))))) := by
        have hgen : ∀ W : List (Nat × Nat), (∀ ij ∈ W, ij ∈ pairs) →
            PolyEq (polyListProd (W.map (polyCompSq ∘ fun ij =>
              polySub (polyMonomial 1 (rOf ij.2)) (polyMonomial 1 (rOf ij.1)))))
              (polyListProd (W.map (fun ij =>
                polyMul (polyMul [sgnOf ij] (polyMonomial 1 (2 * minOf ij)))
                  (polyMul [-1, 0, 1] (polyLiftCheb (dOf ij - 1) (chebS (dOf ij))))))) := by
          intro W hW; induction W with
          | nil => exact polyEq_refl [1]
          | cons x xs ih =>
            simp only [List.map_cons, polyListProd, Function.comp_def]
            exact polyMul_congr (hfac_single x (hW x (by simp))) (ih (fun y hy => hW y (by simp [hy])))
        exact hgen pairs (fun _ h => h)
      have h3 := polyListProd_map_mul pairs
        (fun ij => polyMul [sgnOf ij] (polyMonomial 1 (2 * minOf ij)))
        (fun ij => polyMul [-1, 0, 1] (polyLiftCheb (dOf ij - 1) (chebS (dOf ij))))
      have h4a := polyListProd_map_mul pairs (fun ij => [sgnOf ij]) (fun ij => polyMonomial 1 (2 * minOf ij))
      have h4b := polyListProd_map_mul pairs (fun _ => [-1, 0, 1]) (fun ij => polyLiftCheb (dOf ij - 1) (chebS (dOf ij)))
      have hA_eq := polyListProd_monomial_one pairs (fun ij => 2 * minOf ij)
      have h4b1 := polyEq_trans (polyListProd_map_const pairs [-1, 0, 1]) (by rw [hpairs_len]; exact hneg_sq_pow)
      have h4b2 : PolyEq (polyListProd (pairs.map (fun ij => polyLiftCheb (dOf ij - 1) (chebS (dOf ij)))))
          (polyLiftCheb D_ds (polyListProd (ds.map chebS))) := by
        have : pairs.map (fun ij => polyLiftCheb (dOf ij - 1) (chebS (dOf ij))) =
            ds.map (fun d => polyLiftCheb (d - 1) (chebS d)) := by
          dsimp [ds]; rw [List.map_map]; rfl
        rw [this]; exact hprod_cheb
      -- Combine h4b1 and h4b2: (-1)^L * lift_{2*L}((4-u^2)^L) * lift_{D_ds}(∏ S_d) = (-1)^k * lift_M(F)
      have h4b_comb : PolyEq
          (polyMul (polyMul [(-1 : Int) ^ L] (polyLiftCheb (2 * L) (polyPow [4, 0, -1] L)))
            (polyLiftCheb D_ds (polyListProd (ds.map chebS))))
          (polyMul [(-1 : Int) ^ k] (polyLiftCheb M F)) := by
        rw [hL_sign]
        have hm := polyLiftCheb_mul (2 * L) D_ds h4u_deg hds_deg
        exact polyEq_trans (polyMul_assoc [(-1 : Int) ^ k] _ _) (polyMul_congr (polyEq_refl _) (polyEq_symm hm))
      -- Combine ([-1] * Y^A) * ([(-1)^k] * lift_M(F)) = [-(-1)^k] * (Y^A * lift_M(F))
      have hsw : PolyEq
          (polyMul (polyMul [-1] (polyMonomial 1 A)) (polyMul [(-1 : Int) ^ k] (polyLiftCheb M F)))
          (polyMul [-((-1 : Int) ^ k)] (polyMul (polyMonomial 1 A) (polyLiftCheb M F))) := by
        let LF := polyLiftCheb M F
        have hs1 : PolyEq
            (polyMul (polyMul [-1] (polyMonomial 1 A)) (polyMul [(-1 : Int) ^ k] LF))
            (polyMul (polyMul [-1] [(-1 : Int) ^ k]) (polyMul (polyMonomial 1 A) LF)) :=
          polyEq_trans (polyMul_assoc [-1] (polyMonomial 1 A) (polyMul [(-1 : Int) ^ k] LF))
            (polyEq_trans (polyMul_congr (polyEq_refl [-1])
              (polyEq_trans (polyEq_symm (polyMul_assoc (polyMonomial 1 A) [(-1 : Int) ^ k] LF))
                (polyEq_trans (polyMul_congr (polyMul_comm (polyMonomial 1 A) [(-1 : Int) ^ k]) (polyEq_refl LF))
                  (polyMul_assoc [(-1 : Int) ^ k] (polyMonomial 1 A) LF))))
              (polyEq_symm (polyMul_assoc [-1] [(-1 : Int) ^ k] (polyMul (polyMonomial 1 A) LF))))
        have hc : PolyEq (polyMul [-1] [(-1 : Int) ^ k]) [-((-1 : Int) ^ k)] := fun j => by
          simp only [polyMul, coeff_add, coeff_scale]; cases j <;> simp
        exact polyEq_trans hs1 (polyMul_congr hc (polyEq_refl (polyMul (polyMonomial 1 A) LF)))
      exact polyEq_trans h1 (polyEq_trans h2 (polyEq_trans h3
        (polyEq_trans (polyMul_congr (polyEq_trans h4a (polyMul_congr hsgn_prod hA_eq))
          (polyEq_trans h4b (polyEq_trans (polyMul_congr h4b1 h4b2) h4b_comb))) hsw)))
    -- Step 3: Prove 2 * p ∣ (A + M), so Y^(A + M) ≡ 1 [MOD Φ_p(Y^2)]!
    have hAM_dvd : 2 * p ∣ (A + M) := by
      -- First show M = ∑ dOf ij!
      have hM_eq : M = listSumNat (pairs.map dOf) := by
        dsimp [M, D_ds, ds]
        have hgen : ∀ W : List (Nat × Nat), (∀ ij ∈ W, dOf ij ≥ 1) →
            W.length + listSumNat ((W.map dOf).map (fun d => d - 1)) = listSumNat (W.map dOf) := by
          intro W hW; induction W with
          | nil => simp
          | cons x xs ih =>
            have hx := hW x (by simp)
            simp only [List.length_cons, List.map_cons, listSumNat_cons]
            have hih := ih (fun y hy => hW y (by simp [hy]))
            omega
        rw [← hpairs_len]
        exact hgen pairs (fun ij hij => (hds_bounds (dOf ij) (List.mem_map.mpr ⟨ij, hij, rfl⟩)).1)
      -- Show A + M = ∑ (rOf ij.1 + rOf ij.2)!
      have hAM_sum : A + M = listSumNat (pairs.map (fun ij => rOf ij.1 + rOf ij.2)) := by
        rw [hM_eq]; dsimp [A]
        have hgen : ∀ W : List (Nat × Nat),
            listSumNat (W.map (fun ij => 2 * minOf ij)) + listSumNat (W.map dOf) =
              listSumNat (W.map (fun ij => rOf ij.1 + rOf ij.2)) := by
          intro W; induction W with
          | nil => simp
          | cons ij rest ih =>
            simp only [List.map_cons, listSumNat_cons]
            have hpt : 2 * minOf ij + dOf ij = rOf ij.1 + rOf ij.2 := by
              dsimp [minOf, dOf]; split <;> omega
            omega
        exact hgen pairs
      -- Express via orderedPairs (qrList p)
      have hAM_qr : A + M = (4 * k) * listSumNat (qrList p) := by
        rw [hAM_sum]
        have hmap_r : pairs.map (fun ij => rOf ij.1 + rOf ij.2) =
            (orderedPairs (qrList p)).map (fun ab => ab.1 + ab.2) := by
          dsimp [pairs, qrList, rOf]; rw [orderedPairs_map, List.map_map]; rfl
        rw [hmap_r, listSumNat_orderedPairs_add, qrList_length]
        have : (p - 1) / 2 - 1 = 4 * k := by omega
        rw [this]
      rw [hAM_qr]
      rcases sum_qrList_dvd_p hp hp8 hp11 with ⟨c, hc⟩
      rw [hc]
      refine ⟨2 * k * c, ?_⟩
      rw [show 4 * k = 2 * (2 * k) by omega, Nat.mul_assoc 2, Nat.mul_left_comm (2 * k) p c, ← Nat.mul_assoc 2 p]
    -- Therefore Φ_p(Y^2) ∣ (Y^(A + M) - 1)!
    have hYAM_mod : PolyDvd (polyCompSq (phiP p)) (polySub (polyMonomial 1 (A + M)) [1]) := by
      rcases hAM_dvd with ⟨t, ht⟩
      have h1 : PolyDvd (phiP p) (polySub (polyMonomial 1 (p * t)) [1]) := by
        have hm := phiP_mod_x_pow (p := p) (by omega) (p * t)
        rw [Nat.mul_mod_right] at hm; exact hm
      have h2 := polyCompSq_dvd h1
      have h3 : PolyEq (polyCompSq (polySub (polyMonomial 1 (p * t)) [1]))
          (polySub (polyMonomial 1 (A + M)) [1]) := by
        have ha := polyCompSq_sub (polyMonomial 1 (p * t)) [1]
        have hb := polyCompSq_monomial 1 (p * t)
        rw [show 2 * (p * t) = A + M by rw [ht, Nat.mul_assoc]] at hb
        have hc : PolyEq (polyCompSq [1]) [1] := fun j => by
          cases j with | zero => rfl | succ j' => cases j' <;> rfl
        exact polyEq_trans ha (polySub_congr hb hc)
      exact polyDvd_congr h3 h2
    -- Step 4: Multiply Φ_p(Y^2) ∣ (P(Y^2) - (-1)^k * p^k) by [-(-1)^k] * Y^M and reduce Y^(A+M) ≡ 1!
    have hlift_dvd : PolyDvd (polyCompSq (phiP p)) (polyLiftCheb M (polyAddInt F [(p : Int) ^ k])) := by
      have hsub1 : PolyDvd (polyCompSq (phiP p))
          (polySub (polyMul [-((-1 : Int) ^ k)] (polyMul (polyMonomial 1 A) (polyLiftCheb M F)))
            [(-1 : Int) ^ k * (p : Int) ^ k]) :=
        polyDvd_congr (polySub_congr hP_lift (polyEq_refl _)) hP_sq_dvd
      -- Multiply by [-(-1)^k] * Y^M
      have hmul1 : PolyDvd (polyCompSq (phiP p))
          (polyMul (polyMul [-((-1 : Int) ^ k)] (polyMonomial 1 M))
            (polySub (polyMul [-((-1 : Int) ^ k)] (polyMul (polyMonomial 1 A) (polyLiftCheb M F)))
              [(-1 : Int) ^ k * (p : Int) ^ k])) :=
        polyDvd_mul_left _ hsub1
      -- Compute (-(-1)^k) * (-(-1)^k) = 1 and (-(-1)^k) * ((-1)^k * p^k) = -(p^k)
      have hsq_sgn : (-((-1 : Int) ^ k)) * (-((-1 : Int) ^ k)) = 1 := by
        rw [Int.neg_mul_neg, ← Int.pow_add, show k + k = 2 * k by omega, neg_one_pow_two_mul]
      have hneg_sgn : (-((-1 : Int) ^ k)) * ((-1 : Int) ^ k * (p : Int) ^ k) = -((p : Int) ^ k) := by
        rw [← Int.mul_assoc, Int.neg_mul, ← Int.pow_add, show k + k = 2 * k by omega, neg_one_pow_two_mul, Int.neg_mul, Int.one_mul]
      have hexpand : PolyEq
          (polyMul (polyMul [-((-1 : Int) ^ k)] (polyMonomial 1 M))
            (polySub (polyMul [-((-1 : Int) ^ k)] (polyMul (polyMonomial 1 A) (polyLiftCheb M F)))
              [(-1 : Int) ^ k * (p : Int) ^ k]))
          (polyAddInt (polyMul (polyMonomial 1 (A + M)) (polyLiftCheb M F))
            (polyMonomial ((p : Int) ^ k) M)) := by
        have hs := polyMul_sub_left (polyMul [-((-1 : Int) ^ k)] (polyMonomial 1 M))
          (polyMul [-((-1 : Int) ^ k)] (polyMul (polyMonomial 1 A) (polyLiftCheb M F)))
          [(-1 : Int) ^ k * (p : Int) ^ k]
        -- Term 1: ([-s] * Y^M) * ([-s] * (Y^A * lift)) = Y^(A+M) * lift
        have ht1 : PolyEq
            (polyMul (polyMul [-((-1 : Int) ^ k)] (polyMonomial 1 M))
              (polyMul [-((-1 : Int) ^ k)] (polyMul (polyMonomial 1 A) (polyLiftCheb M F))))
            (polyMul (polyMonomial 1 (A + M)) (polyLiftCheb M F)) := by
          let T := polyMul (polyMonomial 1 A) (polyLiftCheb M F)
          have ha : PolyEq
              (polyMul (polyMul [-((-1 : Int) ^ k)] (polyMonomial 1 M)) (polyMul [-((-1 : Int) ^ k)] T))
              (polyMul (polyMul [-((-1 : Int) ^ k)] [-((-1 : Int) ^ k)]) (polyMul (polyMonomial 1 M) T)) :=
            polyEq_trans (polyMul_assoc [-((-1 : Int) ^ k)] (polyMonomial 1 M) (polyMul [-((-1 : Int) ^ k)] T))
              (polyEq_trans (polyMul_congr (polyEq_refl [-((-1 : Int) ^ k)])
                (polyEq_trans (polyEq_symm (polyMul_assoc (polyMonomial 1 M) [-((-1 : Int) ^ k)] T))
                  (polyEq_trans (polyMul_congr (polyMul_comm (polyMonomial 1 M) [-((-1 : Int) ^ k)]) (polyEq_refl T))
                    (polyMul_assoc [-((-1 : Int) ^ k)] (polyMonomial 1 M) T))))
                (polyEq_symm (polyMul_assoc [-((-1 : Int) ^ k)] [-((-1 : Int) ^ k)] (polyMul (polyMonomial 1 M) T))))
          have hb : PolyEq (polyMul [-((-1 : Int) ^ k)] [-((-1 : Int) ^ k)]) [1] := fun j => by
            simp only [polyMul, coeff_add, coeff_scale]; cases j with
            | zero => simp [hsq_sgn]
            | succ j' => cases j' <;> simp
          have hc : PolyEq (polyMul (polyMonomial 1 M) T)
              (polyMul (polyMonomial 1 (A + M)) (polyLiftCheb M F)) := by
            have hm := polyMonomial_mul 1 1 M A
            rw [Int.one_mul, Nat.add_comm] at hm
            exact polyEq_trans (polyEq_symm (polyMul_assoc (polyMonomial 1 M) (polyMonomial 1 A) (polyLiftCheb M F)))
              (polyMul_congr hm (polyEq_refl (polyLiftCheb M F)))
          exact polyEq_trans ha (polyEq_trans (polyMul_congr hb hc) (polyMul_one_left _))
        -- Term 2: ([-s] * Y^M) * [s * p^k] = polyMonomial (-p^k) M
        have ht2 : PolyEq
            (polyMul (polyMul [-((-1 : Int) ^ k)] (polyMonomial 1 M)) [(-1 : Int) ^ k * (p : Int) ^ k])
            (polyMonomial (-((p : Int) ^ k)) M) := by
          let C := [(-1 : Int) ^ k * (p : Int) ^ k]
          have ha : PolyEq
              (polyMul (polyMul [-((-1 : Int) ^ k)] (polyMonomial 1 M)) C)
              (polyMul (polyMul [-((-1 : Int) ^ k)] C) (polyMonomial 1 M)) :=
            polyEq_trans (polyMul_assoc [-((-1 : Int) ^ k)] (polyMonomial 1 M) C)
              (polyEq_trans (polyMul_congr (polyEq_refl [-((-1 : Int) ^ k)]) (polyMul_comm (polyMonomial 1 M) C))
                (polyEq_symm (polyMul_assoc [-((-1 : Int) ^ k)] C (polyMonomial 1 M))))
          have hb : PolyEq (polyMul [-((-1 : Int) ^ k)] C) [-((p : Int) ^ k)] := fun j => by
            simp only [C, polyMul, coeff_add, coeff_scale]; cases j with
            | zero => simp [hneg_sgn]
            | succ j' => cases j' <;> simp
          have hc : PolyEq (polyMul [-((p : Int) ^ k)] (polyMonomial 1 M)) (polyMonomial (-((p : Int) ^ k)) M) := fun j => by
            simp only [polyMul, coeff_add, coeff_scale, coeff_monomial]
            cases j with
            | zero => split <;> simp
            | succ j' => split <;> simp
          exact polyEq_trans ha (polyEq_trans (polyMul_congr hb (polyEq_refl (polyMonomial 1 M))) hc)
        intro j
        rw [hs j, coeff_sub, ht1 j, ht2 j, coeff_add, coeff_monomial, coeff_monomial]
        split <;> omega
      have hdvd_am := polyDvd_congr hexpand hmul1
      -- Subtract (Y^(A+M) - 1) * lift_M(F) (which is divisible by Φ_p(Y^2))!
      have hsub_am := polyDvd_sub hdvd_am (polyDvd_mul_right hYAM_mod (polyLiftCheb M F))
      have hclean : PolyEq
          (polySub (polyAddInt (polyMul (polyMonomial 1 (A + M)) (polyLiftCheb M F)) (polyMonomial ((p : Int) ^ k) M))
            (polyMul (polySub (polyMonomial 1 (A + M)) [1]) (polyLiftCheb M F)))
          (polyLiftCheb M (polyAddInt F [(p : Int) ^ k])) := by
        have hr1 := polyLiftCheb_add M F [(p : Int) ^ k]
        have hr2 := polyLiftCheb_const M ((p : Int) ^ k)
        have hms := polyMul_sub_right (polyMonomial 1 (A + M)) [1] (polyLiftCheb M F)
        have hm1 := polyMul_one_left (polyLiftCheb M F)
        intro j
        rw [hr1 j, coeff_add, hr2 j, coeff_sub, coeff_add, hms j, coeff_sub, hm1 j]
        omega
      exact polyDvd_congr hclean hsub_am
    -- Step 5: Descend to S_p(u) ∣ (F(u) + p^k) and contradict chebS_not_dvd_pos_plus_const!
    have hFp_deg : ∀ j > M, coeff (polyAddInt F [(p : Int) ^ k]) j = 0 := by
      intro j hj
      rw [coeff_add, hF_deg j hj]
      have h0 : coeff [(p : Int) ^ k] j = 0 := by cases j with | zero => omega | succ _ => rfl
      rw [h0]; rfl
    have hSp_dvd : PolyDvd (chebS p) (polyAddInt F [(p : Int) ^ k]) :=
      chebS_dvd_of_lift_dvd (by omega) hFp_deg hlift_dvd
    have hpk_ge1 : (p : Int) ^ k ≥ 1 := by
      have : p ^ k ≥ 1 := Nat.one_le_pow k p (by omega)
      have hcast : ((p ^ k : Nat) : Int) = (p : Int) ^ k := Int.natCast_pow p k
      omega
    exact chebS_not_dvd_pos_plus_const (by omega) ds hds_bounds hpk_ge1 hSp_dvd

/-- **Main Theorem (Case `p ≡ 3 (mod 8)`)**:
    For every prime `p ≡ 3 (mod 8)`, `N16 p % 2 = ((p - 3) / 8) % 2`. -/
theorem a309012_mod8_eq3 {p : Nat} (hp : IsPrime p) (hp8 : p % 8 = 3) :
    N16 p % 2 = ((p - 3) / 8) % 2 := by
  by_cases hp3 : p = 3
  · subst hp3
    -- Direct computation: halfRange 3 = [1], orderedPairs [1] = [], so N16 3 = 0
    have h : N16 3 = 0 := by
      unfold N16 invCount halfRange
      rfl
    rw [h]
  · have hp11 : p ≥ 11 := by
      have := hp.1
      omega
    rw [n16_mod2_eq_n2_add_k hp hp8 hp11, Nat.add_mod, n2_even_mod8_eq3 hp hp8 hp11]
    omega

end A309012

