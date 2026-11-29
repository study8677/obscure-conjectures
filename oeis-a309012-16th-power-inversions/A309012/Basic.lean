/-
  A309012/Basic.lean
  ==================
  Core definitions for OEIS A309012 and standalone elementary number theory
  foundations (zero Mathlib, zero sorry, zero native_decide).
-/

namespace A309012

/-! ### Section 1: Exact OEIS A309012 Definitions -/

/-- Exact primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Half-range `{1, 2, ..., (p - 1) / 2}` in strictly increasing order. -/
def halfRange (p : Nat) : List Nat :=
  (List.range ((p - 1) / 2)).map (· + 1)

/-- Quarter-range `{1, 2, ..., (p - 1) / 4}` in strictly increasing order. -/
def quarterRange (p : Nat) : List Nat :=
  (List.range ((p - 1) / 4)).map (· + 1)

/-- Full nonzero residue range `{1, 2, ..., p - 1}`. -/
def nzRange (p : Nat) : List Nat :=
  (List.range (p - 1)).map (· + 1)

/-- Number of ordered pairs `(i, j)` appearing in order in `L` with `f i > f j`. -/
def invCount (L : List Nat) (f : Nat → Nat) : Nat :=
  match L with
  | [] => 0
  | i :: rest => (rest.filter (fun j => decide (f i > f j))).length + invCount rest f

/-- OEIS A309012: number of ordered pairs `(i, j)` with `0 < i < j < p/2`
    and `(i^16 mod p) > (j^16 mod p)`. -/
def N16 (p : Nat) : Nat :=
  invCount (halfRange p) (fun i => i ^ 16 % p)

/-- General `k`-th power inversion count on `0 < i < j < p/2`. -/
def Npow (p k : Nat) : Nat :=
  invCount (halfRange p) (fun i => i ^ k % p)

/-- Quadratic residue predicate mod `p` (for `1 ≤ k < p`, equivalent to `Leg(k, p) = 1`). -/
def IsQR (p k : Nat) : Prop :=
  k % p ≠ 0 ∧ ∃ x : Nat, x < p ∧ (x * x) % p = k % p

/-- Decidable check for `IsQR p k`. -/
def isQRBool (p k : Nat) : Bool :=
  decide (k % p ≠ 0) && (List.range p).any (fun x => decide ((x * x) % p = k % p))

theorem isQRBool_eq_true_iff (p k : Nat) : isQRBool p k = true ↔ IsQR p k := by
  unfold isQRBool IsQR
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]

/-- Number of `0 < k < p/4` with Legendre symbol `(k/p) = 1`. -/
def legPosCount (p : Nat) : Nat :=
  ((quarterRange p).filter (isQRBool p)).length

/-! ### Section 2: List Utilities, Permutations, Sums, and Products -/

def listSumInt : List Int → Int
  | [] => 0
  | x :: xs => x + listSumInt xs

def listProdInt : List Int → Int
  | [] => 1
  | x :: xs => x * listProdInt xs

def listSumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSumNat xs

@[simp] theorem listSumInt_nil : listSumInt [] = 0 := rfl
@[simp] theorem listSumInt_cons (x : Int) (xs : List Int) :
    listSumInt (x :: xs) = x + listSumInt xs := rfl

@[simp] theorem listProdInt_nil : listProdInt [] = 1 := rfl
@[simp] theorem listProdInt_cons (x : Int) (xs : List Int) :
    listProdInt (x :: xs) = x * listProdInt xs := rfl

@[simp] theorem listSumNat_nil : listSumNat [] = 0 := rfl
@[simp] theorem listSumNat_cons (x : Nat) (xs : List Nat) :
    listSumNat (x :: xs) = x + listSumNat xs := rfl

theorem listSumInt_append (l1 l2 : List Int) :
    listSumInt (l1 ++ l2) = listSumInt l1 + listSumInt l2 := by
  induction l1 with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_assoc]

theorem listProdInt_append (l1 l2 : List Int) :
    listProdInt (l1 ++ l2) = listProdInt l1 * listProdInt l2 := by
  induction l1 with
  | nil => simp
  | cons x xs ih => simp [ih, Int.mul_assoc]

theorem listSumNat_append (l1 l2 : List Nat) :
    listSumNat (l1 ++ l2) = listSumNat l1 + listSumNat l2 := by
  induction l1 with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem listSumInt_perm {l1 l2 : List Int} (h : l1.Perm l2) :
    listSumInt l1 = listSumInt l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem listProdInt_perm {l1 l2 : List Int} (h : l1.Perm l2) :
    listProdInt l1 = listProdInt l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l =>
    simp only [listProdInt_cons]
    rw [← Int.mul_assoc, Int.mul_comm y x, Int.mul_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem listSumNat_perm {l1 l2 : List Nat} (h : l1.Perm l2) :
    listSumNat l1 = listSumNat l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem listProdInt_map_mul {α : Type} (L : List α) (f g : α → Int) :
    listProdInt (L.map (fun x => f x * g x)) =
      listProdInt (L.map f) * listProdInt (L.map g) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, listProdInt_cons, ih]
    rw [Int.mul_assoc, Int.mul_left_comm (g x), ← Int.mul_assoc]

theorem listProdInt_map_const {α : Type} (L : List α) (c : Int) :
    listProdInt (L.map (fun _ => c)) = c ^ L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, listProdInt_cons, List.length_cons, ih, Int.pow_succ, Int.mul_comm]

theorem listSumNat_map_add {α : Type} (L : List α) (f g : α → Nat) :
    listSumNat (L.map (fun x => f x + g x)) =
      listSumNat (L.map f) + listSumNat (L.map g) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, listSumNat_cons, ih]
    omega

theorem listSumInt_map_add {α : Type} (L : List α) (f g : α → Int) :
    listSumInt (L.map (fun x => f x + g x)) =
      listSumInt (L.map f) + listSumInt (L.map g) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, listSumInt_cons, ih]
    omega

theorem neg_one_pow_two_mul (k : Nat) : (-1 : Int) ^ (2 * k) = 1 := by
  rw [Int.pow_mul]
  have h : (-1 : Int) ^ 2 = 1 := by decide
  rw [h, Int.one_pow]

theorem neg_one_pow_two_mul_add_one (k : Nat) : (-1 : Int) ^ (2 * k + 1) = -1 := by
  rw [Int.pow_succ, neg_one_pow_two_mul]
  decide

theorem neg_one_pow_eq_ite (n : Nat) : (-1 : Int) ^ n = if n % 2 = 0 then 1 else -1 := by
  by_cases h : n % 2 = 0
  · simp only [h, ite_true]
    have : n = 2 * (n / 2) := by omega
    rw [this, neg_one_pow_two_mul]
  · simp only [h, ite_false]
    have : n = 2 * (n / 2) + 1 := by omega
    rw [this, neg_one_pow_two_mul_add_one]

/-- Two `Nodup` lists with the same membership are permutations of each other. -/
theorem perm_of_nodup_mem_iff {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    l1.Perm l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => exact List.Perm.nil
    | cons y ys =>
      have : y ∈ ([] : List α) := (hmem y).2 (by simp)
      simp at this
  | cons x xs ih =>
    have hx_not : x ∉ xs := (List.nodup_cons.mp h1).1
    have hxs : xs.Nodup := (List.nodup_cons.mp h1).2
    have hx2 : x ∈ l2 := (hmem x).1 (by simp)
    have hperm2 : l2.Perm (x :: l2.erase x) := List.perm_cons_erase hx2
    have herase_nodup : (l2.erase x).Nodup := (List.nodup_cons.mp (hperm2.nodup_iff.mp h2)).2
    have hmem' : ∀ y, y ∈ xs ↔ y ∈ l2.erase x := by
      intro y
      constructor
      · intro hy
        have hne : y ≠ x := fun h => hx_not (h ▸ hy)
        have hy2 : y ∈ l2 := (hmem y).1 (by simp [hy])
        have hy_perm : y ∈ x :: l2.erase x := hperm2.subset hy2
        rcases List.mem_cons.mp hy_perm with rfl | h
        · exact absurd rfl hne
        · exact h
      · intro hy
        have hx_not_er : x ∉ l2.erase x := (List.nodup_cons.mp (hperm2.nodup_iff.mp h2)).1
        have hne : y ≠ x := fun h => hx_not_er (h ▸ hy)
        have hy2 : y ∈ l2 := hperm2.symm.subset (List.mem_cons_of_mem x hy)
        rcases List.mem_cons.mp ((hmem y).2 hy2) with rfl | h
        · exact absurd rfl hne
        · exact h
    exact (List.Perm.cons x (ih hxs herase_nodup hmem')).trans hperm2.symm

/-- Pigeonhole on `Nodup` lists: an injection between equal-length `Nodup` lists is a permutation. -/
theorem sublist_length_le_of_nodup {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons x xs ih =>
    have hx_not : x ∉ xs := (List.nodup_cons.mp h1).1
    have hxs : xs.Nodup := (List.nodup_cons.mp h1).2
    have hx2 : x ∈ l2 := hsub x (by simp)
    have hperm2 : l2.Perm (x :: l2.erase x) := List.perm_cons_erase hx2
    have hsub' : ∀ y ∈ xs, y ∈ l2.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => hx_not (h ▸ hy)
      have hy2 : y ∈ x :: l2.erase x := hperm2.subset (hsub y (by simp [hy]))
      rcases List.mem_cons.mp hy2 with rfl | h
      · exact absurd rfl hne
      · exact h
    have hlen : xs.length ≤ (l2.erase x).length := ih hxs hsub'
    have hlen2 : l2.length = (l2.erase x).length + 1 := by
      simpa using hperm2.length_eq
    simp only [List.length_cons]
    omega

theorem perm_of_nodup_subset_length {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2)
    (hlen : l1.length = l2.length) : l1.Perm l2 := by
  apply perm_of_nodup_mem_iff h1 h2
  intro x
  constructor
  · exact hsub x
  · intro hx2
    by_cases hx1 : x ∈ l1
    · exact hx1
    · exfalso
      have h1' : (x :: l1).Nodup := List.nodup_cons.mpr ⟨hx1, h1⟩
      have hsub' : ∀ y ∈ x :: l1, y ∈ l2 := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | h
        · exact hx2
        · exact hsub y h
      have hle := sublist_length_le_of_nodup h1' hsub'
      simp only [List.length_cons] at hle
      omega

theorem nodup_map_of_injOn {α β : Type} {L : List α} {f : α → β}
    (hL : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∉ xs := (List.nodup_cons.mp hL).1
    have hxs : xs.Nodup := (List.nodup_cons.mp hL).2
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hxs (fun a ha b hb => hinj a (by simp [ha]) b (by simp [hb]))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have := hinj y (by simp [hy]) x (by simp) hfy
    exact hx (this ▸ hy)

theorem perm_map_of_bij {α β : Type} [DecidableEq β] {l1 : List α} {l2 : List β}
    {f : α → β} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hmaps : ∀ x ∈ l1, f x ∈ l2)
    (hinj : ∀ x ∈ l1, ∀ y ∈ l1, f x = f y → x = y)
    (hlen : l1.length = l2.length) :
    (l1.map f).Perm l2 := by
  apply perm_of_nodup_subset_length (nodup_map_of_injOn h1 hinj) h2
  · intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact hmaps x hx
  · simp [hlen]

/-- Basic properties of `halfRange`, `quarterRange`, `nzRange`. -/
theorem mem_range_map_succ (n x : Nat) :
    x ∈ (List.range n).map (· + 1) ↔ 1 ≤ x ∧ x ≤ n := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩

theorem nodup_range_map_succ (n : Nat) :
    ((List.range n).map (· + 1)).Nodup := by
  apply nodup_map_of_injOn List.nodup_range
  intro a _ b _ h; omega

theorem mem_halfRange {p x : Nat} :
    x ∈ halfRange p ↔ 1 ≤ x ∧ x ≤ (p - 1) / 2 :=
  mem_range_map_succ ((p - 1) / 2) x

theorem nodup_halfRange (p : Nat) : (halfRange p).Nodup :=
  nodup_range_map_succ ((p - 1) / 2)

theorem length_halfRange (p : Nat) : (halfRange p).length = (p - 1) / 2 := by
  simp [halfRange]

theorem mem_quarterRange {p x : Nat} :
    x ∈ quarterRange p ↔ 1 ≤ x ∧ x ≤ (p - 1) / 4 :=
  mem_range_map_succ ((p - 1) / 4) x

theorem nodup_quarterRange (p : Nat) : (quarterRange p).Nodup :=
  nodup_range_map_succ ((p - 1) / 4)

theorem mem_nzRange {p x : Nat} :
    x ∈ nzRange p ↔ 1 ≤ x ∧ x ≤ p - 1 :=
  mem_range_map_succ (p - 1) x

theorem nodup_nzRange (p : Nat) : (nzRange p).Nodup :=
  nodup_range_map_succ (p - 1)

theorem length_nzRange (p : Nat) : (nzRange p).length = p - 1 := by
  simp [nzRange]

/-! ### Section 3: Congruence Modulo `p` on `Int` -/

def Cong (p : Nat) (a b : Int) : Prop :=
  (p : Int) ∣ (a - b)

notation:50 a " ≡ " b " [MOD " p "]" => Cong p a b

theorem cong_refl (p : Nat) (a : Int) : a ≡ a [MOD p] := ⟨0, by omega⟩

theorem cong_symm {p : Nat} {a b : Int} (h : a ≡ b [MOD p]) : b ≡ a [MOD p] := by
  rcases h with ⟨k, hk⟩
  exact ⟨-k, by rw [Int.mul_neg]; omega⟩

theorem cong_trans {p : Nat} {a b c : Int}
    (h1 : a ≡ b [MOD p]) (h2 : b ≡ c [MOD p]) : a ≡ c [MOD p] := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 + k2, by rw [Int.mul_add]; omega⟩

theorem cong_add {p : Nat} {a b c d : Int}
    (h1 : a ≡ b [MOD p]) (h2 : c ≡ d [MOD p]) : a + c ≡ b + d [MOD p] := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 + k2, by rw [Int.mul_add]; omega⟩

theorem cong_sub {p : Nat} {a b c d : Int}
    (h1 : a ≡ b [MOD p]) (h2 : c ≡ d [MOD p]) : a - c ≡ b - d [MOD p] := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k1 - k2, by rw [Int.mul_sub]; omega⟩

theorem cong_neg {p : Nat} {a b : Int} (h : a ≡ b [MOD p]) : -a ≡ -b [MOD p] := by
  rcases h with ⟨k, hk⟩
  exact ⟨-k, by rw [Int.mul_neg]; omega⟩

theorem cong_mul {p : Nat} {a b c d : Int}
    (h1 : a ≡ b [MOD p]) (h2 : c ≡ d [MOD p]) : a * c ≡ b * d [MOD p] := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨k1 * c + b * k2, ?_⟩
  have h : a * c - b * d = (a - b) * c + b * (c - d) := by
    rw [Int.sub_mul, Int.mul_sub]; omega
  rw [h, hk1, hk2, Int.mul_add, Int.mul_assoc, Int.mul_left_comm b (p : Int) k2]

theorem cong_pow {p : Nat} {a b : Int} (h : a ≡ b [MOD p]) (n : Nat) :
    a ^ n ≡ b ^ n [MOD p] := by
  induction n with
  | zero => simp only [Int.pow_zero]; exact cong_refl p 1
  | succ k ih =>
    simp only [Int.pow_succ]
    exact cong_mul ih h

theorem cong_listProdInt {α : Type} {p : Nat} (L : List α) (f g : α → Int)
    (h : ∀ x ∈ L, f x ≡ g x [MOD p]) :
    listProdInt (L.map f) ≡ listProdInt (L.map g) [MOD p] := by
  induction L with
  | nil => exact cong_refl p 1
  | cons x xs ih =>
    simp only [List.map_cons, listProdInt_cons]
    exact cong_mul (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem cong_listSumInt {α : Type} {p : Nat} (L : List α) (f g : α → Int)
    (h : ∀ x ∈ L, f x ≡ g x [MOD p]) :
    listSumInt (L.map f) ≡ listSumInt (L.map g) [MOD p] := by
  induction L with
  | nil => exact cong_refl p 0
  | cons x xs ih =>
    simp only [List.map_cons, listSumInt_cons]
    exact cong_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem cong_iff_emod_eq {p : Nat} (_hp : p > 0) (a b : Int) :
    a ≡ b [MOD p] ↔ a % (p : Int) = b % (p : Int) := by
  unfold Cong
  constructor
  · rintro ⟨k, hk⟩
    have ha : a = b + (p : Int) * k := by omega
    rw [ha, Int.add_mul_emod_self_left]
  · intro h
    refine ⟨a / (p : Int) - b / (p : Int), ?_⟩
    have ha := Int.mul_ediv_add_emod a (p : Int)
    have hb := Int.mul_ediv_add_emod b (p : Int)
    rw [Int.mul_sub]
    omega

theorem cong_natMod (p n : Nat) : ((n % p : Nat) : Int) ≡ (n : Int) [MOD p] := by
  refine ⟨-(n / p : Nat), ?_⟩
  have h := Nat.div_add_mod n p
  have h' : (p : Int) * (n / p : Nat) + (n % p : Nat) = (n : Int) := by omega
  rw [Int.mul_neg]
  omega

theorem cong_nat_iff {p : Nat} (hp : p > 0) (a b : Nat) :
    (a : Int) ≡ (b : Int) [MOD p] ↔ a % p = b % p := by
  rw [cong_iff_emod_eq hp]
  constructor <;> (intro h; omega)

theorem cong_nat_one_iff {p : Nat} (hp : p > 1) (a : Nat) :
    (a : Int) ≡ (1 : Int) [MOD p] ↔ a % p = 1 := by
  have h := cong_nat_iff (show p > 0 by omega) a 1
  rw [Nat.mod_eq_of_lt hp] at h
  exact h

theorem cong_zero_iff_dvd {p : Nat} (a : Int) :
    a ≡ 0 [MOD p] ↔ (p : Int) ∣ a := by
  unfold Cong; simp

theorem dvd_int_ofNat_iff (p n : Nat) :
    (p : Int) ∣ (n : Int) ↔ p ∣ n := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases hp0 : p = 0
    · subst hp0; simp at hk; exact ⟨0, by omega⟩
    · have hk0 : 0 ≤ k := by
        by_cases hlt : k < 0
        · exfalso
          have hk1 : k ≤ -1 := by omega
          have hmul : (p : Int) * k ≤ (p : Int) * (-1) :=
            Int.mul_le_mul_of_nonneg_left hk1 (by omega)
          omega
        · omega
      refine ⟨k.toNat, ?_⟩
      have hkeq : (k.toNat : Int) = k := by omega
      have : ((p * k.toNat : Nat) : Int) = (n : Int) := by
        rw [Int.natCast_mul, hkeq, ← hk]
      exact Int.ofNat.inj this.symm
  · rintro ⟨k, hk⟩
    exact ⟨(k : Int), by rw [← Int.natCast_mul, hk]⟩

theorem not_cong_one_neg_one {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    ¬ ((1 : Int) ≡ (-1 : Int) [MOD p]) := by
  rintro ⟨k, hk⟩
  have h2 : (2 : Int) = (p : Int) * k := by omega
  have hpos : p ≥ 3 := by have := hp.1; omega
  by_cases hk1 : k ≥ 1
  · have : (p : Int) * k ≥ (p : Int) * 1 := Int.mul_le_mul_of_nonneg_left hk1 (by omega)
    omega
  · have : k ≤ 0 := by omega
    have : (p : Int) * k ≤ (p : Int) * 0 := Int.mul_le_mul_of_nonneg_left this (by omega)
    omega

theorem neg_one_pow_cong_iff {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (a b : Nat) :
    ((-1 : Int) ^ a ≡ (-1 : Int) ^ b [MOD p]) ↔ a % 2 = b % 2 := by
  rw [neg_one_pow_eq_ite a, neg_one_pow_eq_ite b]
  split <;> split
  · rename_i ha hb
    exact ⟨fun _ => ha.trans hb.symm, fun _ => cong_refl p 1⟩
  · rename_i ha hb
    exact ⟨fun h => absurd h (not_cong_one_neg_one hp hodd), fun h => by omega⟩
  · rename_i ha hb
    exact ⟨fun h => absurd (cong_symm h) (not_cong_one_neg_one hp hodd), fun h => by omega⟩
  · rename_i ha hb
    have ha1 : a % 2 = 1 := by omega
    have hb1 : b % 2 = 1 := by omega
    exact ⟨fun _ => ha1.trans hb1.symm, fun _ => cong_refl p (-1)⟩

/-! ### Section 4: Bezout, Euclid's Lemma, and Modular Inverses -/

/-- Extended Euclidean algorithm on `Nat`, returning `(x, y)` with `a * x + b * y = gcd a b`. -/
def extGcd : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
    let (x, y) := extGcd (b % (a + 1)) (a + 1)
    (y - (b / (a + 1) : Int) * x, x)
termination_by a _ => a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

theorem extGcd_spec (a b : Nat) :
    let (x, y) := extGcd a b
    (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Int) := by
  match a with
  | 0 => simp [extGcd]
  | a + 1 =>
    rw [extGcd]
    have ih := extGcd_spec (b % (a + 1)) (a + 1)
    dsimp only at ih ⊢
    generalize extGcd (b % (a + 1)) (a + 1) = res at ih ⊢
    rcases res with ⟨x, y⟩
    dsimp only at ih ⊢
    have hgcd : Nat.gcd (a + 1) b = Nat.gcd (b % (a + 1)) (a + 1) := Nat.gcd_rec (a + 1) b
    rw [hgcd, ← ih]
    have hdiv_nat := Nat.div_add_mod b (a + 1)
    have hdiv : (b : Int) = ((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int) + ((b % (a + 1) : Nat) : Int) := by
      have : (( (a + 1) * (b / (a + 1)) + b % (a + 1) : Nat) : Int) = (b : Int) := by rw [hdiv_nat]
      simpa [Int.natCast_add, Int.natCast_mul] using this.symm
    have hmul : ((a + 1 : Nat) : Int) * (y - ((b / (a + 1) : Nat) : Int) * x) + (b : Int) * x
        = ((b % (a + 1) : Nat) : Int) * x + ((a + 1 : Nat) : Int) * y := by
      rw [Int.mul_sub, ← Int.mul_assoc]
      have h2 : (b : Int) * x =
          (((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int)) * x +
          ((b % (a + 1) : Nat) : Int) * x := by
        rw [← Int.add_mul, ← hdiv]
      omega
    exact hmul
termination_by a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

theorem coprime_of_prime_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.gcd p a = 1 := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hd with h1 | h2
  · exact h1
  · exfalso
    exact hnd (h2 ▸ Nat.gcd_dvd_right p a)

theorem exists_inv_mod_prime {p : Nat} (hp : IsPrime p) {a : Int} (hnd : ¬ ((p : Int) ∣ a)) :
    ∃ b : Int, a * b ≡ 1 [MOD p] := by
  have hp_pos : p > 0 := by have := hp.1; omega
  let r : Nat := (a % (p : Int)).toNat
  have hr_eq : (r : Int) = a % (p : Int) := by
    have hnn : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
    omega
  have hr_nd : ¬ (p ∣ r) := by
    intro h
    rcases h with ⟨k, hk⟩
    have hlt : a % (p : Int) < (p : Int) := Int.emod_lt_of_pos a (by omega)
    have hr0 : r = 0 := by
      cases k with
      | zero => omega
      | succ k' =>
        have : p * (k' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos k')
        omega
    exact hnd (Int.dvd_of_emod_eq_zero (by omega))
  have hgcd : Nat.gcd p r = 1 := coprime_of_prime_not_dvd hp hr_nd
  have hbez := extGcd_spec p r
  rw [hgcd] at hbez
  dsimp only at hbez
  refine ⟨(extGcd p r).2, ?_⟩
  have h1 : (r : Int) * (extGcd p r).2 ≡ 1 [MOD p] := by
    refine ⟨-(extGcd p r).1, ?_⟩
    rw [Int.mul_neg]
    omega
  have ha_cong : a ≡ (r : Int) [MOD p] := by
    rw [cong_iff_emod_eq hp_pos, hr_eq, Int.emod_emod]
  exact cong_trans (cong_mul ha_cong (cong_refl p _)) h1

theorem prime_dvd_mul_int {p : Nat} (hp : IsPrime p) {a b : Int}
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  by_cases ha : (p : Int) ∣ a
  · exact Or.inl ha
  · right
    rcases exists_inv_mod_prime hp ha with ⟨c, hc⟩
    have h1 : (a * c) * b ≡ 1 * b [MOD p] := cong_mul hc (cong_refl p b)
    have h2 : (a * c) * b = (a * b) * c := by
      rw [Int.mul_assoc, Int.mul_comm c b, ← Int.mul_assoc]
    have h3 : (a * b) * c ≡ 0 [MOD p] := by
      rw [cong_zero_iff_dvd]
      rcases h with ⟨k, hk⟩
      exact ⟨k * c, by rw [hk, Int.mul_assoc]⟩
    have h4 : b ≡ 0 [MOD p] := by
      have := cong_trans (cong_symm h1) (h2 ▸ h3)
      simpa using this
    exact (cong_zero_iff_dvd b).mp h4

theorem prime_dvd_mul_nat {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hi : (p : Int) ∣ (a : Int) * (b : Int) := by
    rw [← Int.natCast_mul]
    exact (dvd_int_ofNat_iff p (a * b)).mpr h
  rcases prime_dvd_mul_int hp hi with h1 | h2
  · exact Or.inl ((dvd_int_ofNat_iff p a).mp h1)
  · exact Or.inr ((dvd_int_ofNat_iff p b).mp h2)

theorem cong_cancel_left {p : Nat} (hp : IsPrime p) {c a b : Int}
    (hnd : ¬ ((p : Int) ∣ c)) (h : c * a ≡ c * b [MOD p]) :
    a ≡ b [MOD p] := by
  have h1 : (p : Int) ∣ c * (a - b) := by
    rw [Int.mul_sub]; exact h
  rcases prime_dvd_mul_int hp h1 with hc | hab
  · exact absurd hc hnd
  · exact hab

theorem cong_cancel_right {p : Nat} (hp : IsPrime p) {c a b : Int}
    (hnd : ¬ ((p : Int) ∣ c)) (h : a * c ≡ b * c [MOD p]) :
    a ≡ b [MOD p] := by
  rw [Int.mul_comm a c, Int.mul_comm b c] at h
  exact cong_cancel_left hp hnd h

theorem prime_not_dvd_of_lt {p x : Nat} (hx1 : 1 ≤ x) (hx2 : x < p) :
    ¬ ((p : Int) ∣ (x : Int)) := by
  rw [dvd_int_ofNat_iff]
  rintro ⟨k, hk⟩
  cases k with
  | zero => omega
  | succ k' =>
    have : p * (k' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos k')
    omega

theorem prime_not_dvd_pow {p : Nat} (hp : IsPrime p) {a : Int} (hnd : ¬ ((p : Int) ∣ a)) :
    ∀ n : Nat, ¬ ((p : Int) ∣ a ^ n) := by
  intro n
  induction n with
  | zero =>
    have hp2 := hp.1
    simpa using prime_not_dvd_of_lt (p := p) (x := 1) (by omega) (by omega)
  | succ k ih =>
    rw [Int.pow_succ]
    intro h
    rcases prime_dvd_mul_int hp h with h1 | h2
    · exact ih h1
    · exact hnd h2

theorem prime_not_dvd_listProdInt {p : Nat} (hp : IsPrime p) (L : List Int)
    (h : ∀ x ∈ L, ¬ ((p : Int) ∣ x)) : ¬ ((p : Int) ∣ listProdInt L) := by
  induction L with
  | nil =>
    simp only [listProdInt_nil]
    have hp2 := hp.1
    exact prime_not_dvd_of_lt (p := p) (x := 1) (by omega) (by omega)
  | cons x xs ih =>
    simp only [listProdInt_cons]
    intro hdvd
    rcases prime_dvd_mul_int hp hdvd with hx | hxs
    · exact h x (by simp) hx
    · exact ih (fun y hy => h y (by simp [hy])) hxs

/-! ### Section 5: Factorial, Fermat's Little Theorem, and Wilson's Theorem -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_eq_listProdInt (n : Nat) :
    (fact n : Int) = listProdInt (((List.range n).map (· + 1)).map (fun x : Nat => (x : Int))) := by
  induction n with
  | zero => simp [fact]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_append, listProdInt_append]
    simp only [List.map_cons, List.map_nil, listProdInt_cons, listProdInt_nil, Int.mul_one]
    rw [← ih, fact, Int.natCast_mul, Int.mul_comm]

theorem prime_not_dvd_fact {p n : Nat} (hp : IsPrime p) (hn : n < p) :
    ¬ ((p : Int) ∣ (fact n : Int)) := by
  rw [fact_eq_listProdInt]
  apply prime_not_dvd_listProdInt hp
  intro x hx
  rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
  rw [mem_range_map_succ] at hk
  exact prime_not_dvd_of_lt hk.1 (by omega)

/-- Fermat's Little Theorem: `a^(p-1) ≡ 1 [MOD p]` for `p ∤ a`. -/
theorem fermat_little {p : Nat} (hp : IsPrime p) {a : Int} (hnd : ¬ ((p : Int) ∣ a)) :
    a ^ (p - 1) ≡ 1 [MOD p] := by
  have hp_pos : p > 0 := by have := hp.1; omega
  let r : Nat := (a % (p : Int)).toNat
  have hnn : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
  have hr_eq : (r : Int) = a % (p : Int) := Int.toNat_of_nonneg hnn
  have hr_pos : 1 ≤ r := by
    by_cases hr0 : r = 0
    · exfalso; exact hnd (Int.dvd_of_emod_eq_zero (by omega))
    · omega
  have hr_lt : r < p := by
    have := Int.emod_lt_of_pos a (show (0 : Int) < (p : Int) by omega)
    omega
  have hmaps : ∀ x ∈ nzRange p, (r * x) % p ∈ nzRange p := by
    intro x hx
    rw [mem_nzRange] at hx ⊢
    refine ⟨?_, by have := Nat.mod_lt (r * x) hp_pos; omega⟩
    by_cases h0 : (r * x) % p = 0
    · exfalso
      rcases prime_dvd_mul_nat hp (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
      · exact prime_not_dvd_of_lt hr_pos hr_lt ((dvd_int_ofNat_iff p r).mpr h1)
      · exact prime_not_dvd_of_lt hx.1 (by omega) ((dvd_int_ofNat_iff p x).mpr h2)
    · omega
  have hinj : ∀ x ∈ nzRange p, ∀ y ∈ nzRange p, (r * x) % p = (r * y) % p → x = y := by
    intro x hx y hy hxy
    rw [mem_nzRange] at hx hy
    have hc : ((r : Int) * (x : Int)) ≡ ((r : Int) * (y : Int)) [MOD p] := by
      rw [← Int.natCast_mul, ← Int.natCast_mul, cong_nat_iff hp_pos]
      exact hxy
    have hxy_c := cong_cancel_left hp (prime_not_dvd_of_lt hr_pos hr_lt) hc
    rw [cong_nat_iff hp_pos, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hxy_c
    exact hxy_c
  have hperm : ((nzRange p).map (fun x => (r * x) % p)).Perm (nzRange p) :=
    perm_map_of_bij (nodup_nzRange p) (nodup_nzRange p) hmaps hinj rfl
  have hprod_eq :
      listProdInt (((nzRange p).map (fun x => (r * x) % p)).map (fun x : Nat => (x : Int))) =
      listProdInt ((nzRange p).map (fun x : Nat => (x : Int))) :=
    listProdInt_perm (hperm.map (fun x : Nat => (x : Int)))
  have hprod_cong :
      listProdInt (((nzRange p).map (fun x => (r * x) % p)).map (fun x : Nat => (x : Int))) ≡
      listProdInt ((nzRange p).map (fun x : Nat => a * (x : Int))) [MOD p] := by
    rw [List.map_map]
    apply cong_listProdInt
    intro x _
    dsimp only [Function.comp_def]
    have h1 := cong_natMod p (r * x)
    have h2 : (r : Int) ≡ a [MOD p] := by
      rw [cong_iff_emod_eq hp_pos, hr_eq, Int.emod_emod]
    rw [Int.natCast_mul] at h1
    exact cong_trans h1 (cong_mul h2 (cong_refl p (x : Int)))
  have hprod_mul :
      listProdInt ((nzRange p).map (fun x : Nat => a * (x : Int))) =
      a ^ (p - 1) * listProdInt ((nzRange p).map (fun x : Nat => (x : Int))) := by
    rw [listProdInt_map_mul, listProdInt_map_const, length_nzRange]
  have hmain : a ^ (p - 1) * (fact (p - 1) : Int) ≡ 1 * (fact (p - 1) : Int) [MOD p] := by
    rw [fact_eq_listProdInt (p - 1), Int.one_mul]
    change a ^ (p - 1) * listProdInt ((nzRange p).map (fun x : Nat => (x : Int))) ≡
           listProdInt ((nzRange p).map (fun x : Nat => (x : Int))) [MOD p]
    rw [← hprod_mul, ← hprod_eq]
    exact cong_symm hprod_cong
  exact cong_cancel_right hp (prime_not_dvd_fact hp (by have := hp.1; omega)) hmain

/-- In `1..p-1`, the only elements with `x^2 ≡ 1 [MOD p]` are `1` and `p - 1`. -/
theorem sq_cong_one_iff {p x : Nat} (hp : IsPrime p) (hx1 : 1 ≤ x) (hx2 : x ≤ p - 1) :
    ((x : Int) ^ 2 ≡ 1 [MOD p]) ↔ x = 1 ∨ x = p - 1 := by
  constructor
  · intro h
    have hfac : (p : Int) ∣ ((x : Int) - 1) * ((x : Int) + 1) := by
      have : ((x : Int) - 1) * ((x : Int) + 1) = (x : Int) ^ 2 - 1 := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add]; simp [Int.pow_succ]; omega
      rw [this]; exact h
    rcases prime_dvd_mul_int hp hfac with h1 | h2
    · left
      have hcast : ((x - 1 : Nat) : Int) = (x : Int) - 1 := by omega
      have hd := (dvd_int_ofNat_iff p (x - 1)).mp (hcast ▸ h1)
      rcases hd with ⟨m, hm⟩
      cases m with
      | zero => omega
      | succ m' =>
        have : p * (m' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos m')
        omega
    · right
      have hcast : ((x + 1 : Nat) : Int) = (x : Int) + 1 := by omega
      have hd := (dvd_int_ofNat_iff p (x + 1)).mp (hcast ▸ h2)
      rcases hd with ⟨m, hm⟩
      cases m with
      | zero => omega
      | succ m' =>
        cases m' with
        | zero => omega
        | succ m'' =>
          have hge : p * (m'' + 2) ≥ p * 2 := Nat.mul_le_mul_left p (by omega)
          have hlt : x + 1 < p * 2 := by have := hp.1; omega
          have hm' : x + 1 = p * (m'' + 2) := hm
          omega
  · rintro (rfl | rfl)
    · exact cong_refl p 1
    · refine ⟨(p : Int) - 2, ?_⟩
      have hp2 := hp.1
      have h1 : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
      rw [h1, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul,
          Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      simp; omega

def invMod (p x : Nat) : Nat :=
  (x ^ (p - 2)) % p

theorem invMod_mem_nzRange {p x : Nat} (hp : IsPrime p) (hx : x ∈ nzRange p) :
    invMod p x ∈ nzRange p := by
  have hp_pos : p > 0 := by have := hp.1; omega
  rw [mem_nzRange] at hx ⊢
  have hlt : x ^ (p - 2) % p < p := Nat.mod_lt (x ^ (p - 2)) hp_pos
  unfold invMod
  refine ⟨?_, by omega⟩
  by_cases h0 : x ^ (p - 2) % p = 0
  · exfalso
    have hdvd : (p : Int) ∣ (x : Int) ^ (p - 2) := by
      rw [← Int.natCast_pow]
      exact (dvd_int_ofNat_iff p _).mpr (Nat.dvd_of_mod_eq_zero h0)
    exact prime_not_dvd_pow hp (prime_not_dvd_of_lt hx.1 (by omega)) (p - 2) hdvd
  · omega

theorem invMod_mul_cong_one {p x : Nat} (hp : IsPrime p) (hx : x ∈ nzRange p) :
    ((x : Int) * (invMod p x : Int)) ≡ 1 [MOD p] := by
  have hp2 := hp.1
  rw [mem_nzRange] at hx
  have h1 : (invMod p x : Int) ≡ (x : Int) ^ (p - 2) [MOD p] := by
    unfold invMod
    simpa [Int.natCast_pow] using cong_natMod p (x ^ (p - 2))
  have h2 : (x : Int) * (x : Int) ^ (p - 2) = (x : Int) ^ (p - 1) := by
    have : p - 1 = (p - 2) + 1 := by omega
    rw [this, Int.pow_succ, Int.mul_comm]
  exact cong_trans (cong_mul (cong_refl p (x : Int)) h1)
    (h2 ▸ fermat_little hp (prime_not_dvd_of_lt hx.1 (by omega)))

theorem invMod_invol {p x : Nat} (hp : IsPrime p) (hx : x ∈ nzRange p) :
    invMod p (invMod p x) = x := by
  have hp_pos : p > 0 := by have := hp.1; omega
  have hy := invMod_mem_nzRange hp hx
  have h1 := invMod_mul_cong_one hp hx
  have h2 := invMod_mul_cong_one hp hy
  rw [Int.mul_comm] at h1
  have h3 : (invMod p x : Int) * (invMod p (invMod p x) : Int) ≡
            (invMod p x : Int) * (x : Int) [MOD p] :=
    cong_trans h2 (cong_symm h1)
  rw [mem_nzRange] at hx hy
  have h4 := cong_cancel_left hp (prime_not_dvd_of_lt hy.1 (by omega)) h3
  have hz := mem_nzRange.mp (invMod_mem_nzRange hp (mem_nzRange.mpr hy))
  rw [cong_nat_iff hp_pos, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h4
  exact h4

/-- Pairing lemma: if `f` is a fixed-point-free involution on a `Nodup` list `L`
    with `x * f x ≡ 1 [MOD p]` for all `x ∈ L`, then `∏ L ≡ 1 [MOD p]`. -/
theorem prod_involution_cong_one {p : Nat} (L : List Nat) (f : Nat → Nat)
    (hnodup : L.Nodup)
    (hclosed : ∀ x ∈ L, f x ∈ L)
    (hinvol : ∀ x ∈ L, f (f x) = x)
    (hno_fix : ∀ x ∈ L, f x ≠ x)
    (hmul : ∀ x ∈ L, (x : Int) * (f x : Int) ≡ 1 [MOD p]) :
    listProdInt (L.map (fun x : Nat => (x : Int))) ≡ 1 [MOD p] := by
  match L with
  | [] => exact cong_refl p 1
  | x :: xs =>
    have hx_not : x ∉ xs := (List.nodup_cons.mp hnodup).1
    have hxs_nodup : xs.Nodup := (List.nodup_cons.mp hnodup).2
    have hfx_mem : f x ∈ x :: xs := hclosed x (by simp)
    have hfx_ne : f x ≠ x := hno_fix x (by simp)
    have hfx_xs : f x ∈ xs := by
      rcases List.mem_cons.mp hfx_mem with h | h
      · exact absurd h hfx_ne
      · exact h
    have hperm_xs : xs.Perm (f x :: xs.erase (f x)) := List.perm_cons_erase hfx_xs
    let rest := xs.erase (f x)
    have hperm_all : (x :: xs).Perm (x :: f x :: rest) := List.Perm.cons x hperm_xs
    have hrest_nodup : rest.Nodup :=
      (List.nodup_cons.mp (hperm_xs.nodup_iff.mp hxs_nodup)).2
    have hfx_not_rest : f x ∉ rest :=
      (List.nodup_cons.mp (hperm_xs.nodup_iff.mp hxs_nodup)).1
    have hrest_sub : ∀ y ∈ rest, y ∈ x :: xs := fun y hy =>
      List.mem_cons_of_mem x (hperm_xs.symm.subset (List.mem_cons_of_mem (f x) hy))
    have hrest_closed : ∀ y ∈ rest, f y ∈ rest := by
      intro y hy
      have hy_all := hrest_sub y hy
      have hfy_all := hclosed y hy_all
      have hfy_ne_x : f y ≠ x := by
        intro heq
        have : y = f x := by rw [← hinvol y hy_all, heq]
        exact hfx_not_rest (this ▸ hy)
      have hfy_ne_fx : f y ≠ f x := by
        intro heq
        have hyx : y = x := by rw [← hinvol y hy_all, heq, hinvol x (by simp)]
        have hy_xs : y ∈ xs := hperm_xs.symm.subset (List.mem_cons_of_mem (f x) hy)
        exact hx_not (hyx ▸ hy_xs)
      have hfy_xs : f y ∈ xs := by
        rcases List.mem_cons.mp hfy_all with h | h
        · exact absurd h hfy_ne_x
        · exact h
      have hfy_perm : f y ∈ f x :: rest := hperm_xs.subset hfy_xs
      rcases List.mem_cons.mp hfy_perm with h | h
      · exact absurd h hfy_ne_fx
      · exact h
    have ih := prod_involution_cong_one rest f hrest_nodup hrest_closed
      (fun y hy => hinvol y (hrest_sub y hy))
      (fun y hy => hno_fix y (hrest_sub y hy))
      (fun y hy => hmul y (hrest_sub y hy))
    rw [listProdInt_perm (hperm_all.map (fun z : Nat => (z : Int)))]
    simp only [List.map_cons, listProdInt_cons, ← Int.mul_assoc]
    have hpair := hmul x (by simp)
    simpa using cong_mul hpair ih
termination_by L.length
decreasing_by
  have hlen : xs.length = (xs.erase (f x)).length + 1 := by
    simpa using hperm_xs.length_eq
  simp only [List.length_cons]
  omega

/-- Wilson's Theorem: `(p - 1)! ≡ -1 [MOD p]` for every prime `p`. -/
theorem wilson {p : Nat} (hp : IsPrime p) :
    (fact (p - 1) : Int) ≡ -1 [MOD p] := by
  by_cases hp2 : p = 2
  · subst hp2; exact ⟨1, by decide⟩
  · have hp3 : p ≥ 3 := by have := hp.1; omega
    let mid : List Nat := (nzRange p).filter (fun x => decide (x ≠ 1 ∧ x ≠ p - 1))
    have hmid_nodup : mid.Nodup := (nodup_nzRange p).filter _
    have hmid_mem : ∀ x, x ∈ mid ↔ 2 ≤ x ∧ x ≤ p - 2 := by
      intro x
      simp only [mid, List.mem_filter, mem_nzRange, decide_eq_true_eq]
      omega
    have hmid_closed : ∀ x ∈ mid, invMod p x ∈ mid := by
      intro x hx
      have hx_nz : x ∈ nzRange p := (List.mem_filter.mp hx).1
      have hfx_nz := invMod_mem_nzRange hp hx_nz
      rw [hmid_mem] at hx ⊢
      have hfx_bounds := mem_nzRange.mp hfx_nz
      refine ⟨?_, ?_⟩
      · by_cases h1 : invMod p x = 1
        · exfalso
          have hx1 := invMod_invol hp hx_nz
          rw [h1] at hx1
          have h1inv : invMod p 1 = 1 := by
            unfold invMod; rw [Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
          omega
        · omega
      · by_cases h1 : invMod p x = p - 1
        · exfalso
          have hx1 := invMod_invol hp hx_nz
          rw [h1] at hx1
          have hpm1 : ((p - 1 : Nat) : Int) * (invMod p (p - 1) : Int) ≡ 1 [MOD p] :=
            invMod_mul_cong_one hp (mem_nzRange.mpr ⟨by omega, by omega⟩)
          have hpm2 : ((p - 1 : Nat) : Int) * ((p - 1 : Nat) : Int) ≡ 1 [MOD p] := by
            have := (sq_cong_one_iff hp (by omega) (by omega)).mpr (Or.inr rfl)
            simpa [Int.pow_succ] using this
          have hcancel := cong_cancel_left hp (prime_not_dvd_of_lt (by omega) (by omega))
            (cong_trans hpm1 (cong_symm hpm2))
          have hinv_b : 1 ≤ invMod p (p - 1) ∧ invMod p (p - 1) ≤ p - 1 :=
            mem_nzRange.mp (invMod_mem_nzRange hp (x := p - 1) (mem_nzRange.mpr ⟨by omega, by omega⟩))
          rw [cong_nat_iff (show p > 0 by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcancel
          have : invMod p (p - 1) = p - 1 := hcancel
          omega
        · omega
    have hmid_nofix : ∀ x ∈ mid, invMod p x ≠ x := by
      intro x hx hfix
      have hx_nz : x ∈ nzRange p := (List.mem_filter.mp hx).1
      have hsq : (x : Int) ^ 2 ≡ 1 [MOD p] := by
        have := invMod_mul_cong_one hp hx_nz
        rw [hfix] at this
        simpa [Int.pow_succ] using this
      rw [hmid_mem] at hx
      rcases (sq_cong_one_iff hp (by omega) (by omega)).mp hsq with h | h <;> omega
    have hmid_prod : listProdInt (mid.map (fun x : Nat => (x : Int))) ≡ 1 [MOD p] :=
      prod_involution_cong_one mid (invMod p) hmid_nodup hmid_closed
        (fun x hx => invMod_invol hp (List.mem_filter.mp hx).1)
        hmid_nofix
        (fun x hx => invMod_mul_cong_one hp (List.mem_filter.mp hx).1)
    have hperm : (nzRange p).Perm (1 :: (p - 1) :: mid) := by
      apply perm_of_nodup_mem_iff (nodup_nzRange p)
      · rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, hmid_nodup⟩
        · simp only [List.mem_cons, hmid_mem]; omega
        · simp only [hmid_mem]; omega
      · intro x
        simp only [mem_nzRange, List.mem_cons, hmid_mem]
        omega
    rw [fact_eq_listProdInt (p - 1)]
    change listProdInt ((nzRange p).map (fun x : Nat => (x : Int))) ≡ -1 [MOD p]
    rw [listProdInt_perm (hperm.map (fun x : Nat => (x : Int)))]
    simp only [List.map_cons, listProdInt_cons]
    have hpm1 : ((p - 1 : Nat) : Int) ≡ -1 [MOD p] := ⟨1, by omega⟩
    simpa using cong_mul hpm1 hmid_prod

/-- `(m!)^2 ≡ (-1)^(m+1) [MOD p]` for odd prime `p = 2m + 1`. -/
theorem half_fact_sq {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    ((fact ((p - 1) / 2) : Int) ^ 2) ≡ (-1 : Int) ^ ((p - 1) / 2 + 1) [MOD p] := by
  let m := (p - 1) / 2
  have hp3 : p ≥ 3 := by have := hp.1; omega
  have hperm : (nzRange p).Perm (halfRange p ++ (halfRange p).map (fun x => p - x)) := by
    apply perm_of_nodup_mem_iff (nodup_nzRange p)
    · rw [List.nodup_append]
      refine ⟨nodup_halfRange p, ?_, ?_⟩
      · apply nodup_map_of_injOn (nodup_halfRange p)
        intro a ha b hb h
        rw [mem_halfRange] at ha hb; omega
      · intro x hx1 y hy1 hxy
        rcases List.mem_map.mp hy1 with ⟨z, hz, rfl⟩
        rw [mem_halfRange] at hx1 hz; omega
    · intro x
      simp only [mem_nzRange, List.mem_append, mem_halfRange, List.mem_map]
      constructor
      · intro hx
        by_cases hle : x ≤ m
        · exact Or.inl ⟨hx.1, hle⟩
        · exact Or.inr ⟨p - x, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨h1, h2⟩ | ⟨y, ⟨h1, h2⟩, rfl⟩) <;> omega
  have hwil := wilson hp
  rw [fact_eq_listProdInt (p - 1)] at hwil
  change listProdInt ((nzRange p).map (fun x : Nat => (x : Int))) ≡ -1 [MOD p] at hwil
  rw [listProdInt_perm (hperm.map (fun x : Nat => (x : Int))), List.map_append, listProdInt_append] at hwil
  have hsecond :
      listProdInt (((halfRange p).map (fun x => p - x)).map (fun x : Nat => (x : Int))) ≡
      (-1 : Int) ^ m * listProdInt ((halfRange p).map (fun x : Nat => (x : Int))) [MOD p] := by
    rw [List.map_map]
    have h1 : listProdInt ((halfRange p).map (fun x => ((p - x : Nat) : Int))) ≡
              listProdInt ((halfRange p).map (fun x : Nat => (-1 : Int) * (x : Int))) [MOD p] := by
      apply cong_listProdInt
      intro x hx
      rw [mem_halfRange] at hx
      exact ⟨1, by omega⟩
    rw [listProdInt_map_mul, listProdInt_map_const, length_halfRange] at h1
    exact h1
  have hfact_m : listProdInt ((halfRange p).map (fun x : Nat => (x : Int))) = (fact m : Int) :=
    (fact_eq_listProdInt m).symm
  rw [hfact_m] at hwil hsecond
  have hcomb : (fact m : Int) * ((-1 : Int) ^ m * (fact m : Int)) ≡ -1 [MOD p] :=
    cong_trans (cong_symm (cong_mul (cong_refl p _) hsecond)) hwil
  have hrearr : (fact m : Int) * ((-1 : Int) ^ m * (fact m : Int)) =
                (-1 : Int) ^ m * (fact m : Int) ^ 2 := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_left_comm]
  rw [hrearr] at hcomb
  have hmul := cong_mul (cong_refl p ((-1 : Int) ^ m)) hcomb
  have hsq1 : (-1 : Int) ^ m * ((-1 : Int) ^ m * (fact m : Int) ^ 2) = (fact m : Int) ^ 2 := by
    rw [← Int.mul_assoc, ← Int.pow_add, show m + m = 2 * m by omega,
        neg_one_pow_two_mul, Int.one_mul]
  have hrhs : (-1 : Int) ^ m * (-1 : Int) = (-1 : Int) ^ (m + 1) := by
    rw [Int.pow_succ]
  rw [hsq1, hrhs] at hmul
  exact hmul

/-- For `p ≡ 1 (mod 4)`, `(m!)^2 ≡ -1 [MOD p]`. -/
theorem half_fact_sq_mod4_eq1 {p : Nat} (hp : IsPrime p) (hp4 : p % 4 = 1) :
    ((fact ((p - 1) / 2) : Int) ^ 2) ≡ -1 [MOD p] := by
  have h := half_fact_sq hp (by omega)
  have hpow : (-1 : Int) ^ ((p - 1) / 2 + 1) = -1 := by
    rw [show (p - 1) / 2 + 1 = 2 * ((p - 1) / 4) + 1 by omega, neg_one_pow_two_mul_add_one]
  rw [hpow] at h
  exact h

/-! ### Section 6: Polynomial Roots Mod `p` and Existence of Primitive Roots -/

def polyEvalInt : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * polyEvalInt cs x

def polyScaleInt (a : Int) : List Int → List Int
  | [] => []
  | c :: cs => (a * c) :: polyScaleInt a cs

def polyAddInt : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAddInt ps qs

theorem polyEvalInt_scale (a : Int) (P : List Int) (x : Int) :
    polyEvalInt (polyScaleInt a P) x = a * polyEvalInt P x := by
  induction P with
  | nil => simp [polyScaleInt, polyEvalInt]
  | cons c cs ih =>
    simp only [polyScaleInt, polyEvalInt, ih, Int.mul_add]
    rw [Int.mul_left_comm]

theorem polyEvalInt_add (P Q : List Int) (x : Int) :
    polyEvalInt (polyAddInt P Q) x = polyEvalInt P x + polyEvalInt Q x := by
  induction P generalizing Q with
  | nil => simp [polyAddInt, polyEvalInt]
  | cons a ps ih =>
    cases Q with
    | nil => simp [polyAddInt, polyEvalInt]
    | cons b qs =>
      simp only [polyAddInt, polyEvalInt, ih, Int.mul_add]
      omega

theorem polyScaleInt_length (a : Int) (P : List Int) :
    (polyScaleInt a P).length = P.length := by
  induction P with
  | nil => rfl
  | cons _ _ ih => simp [polyScaleInt, ih]

theorem polyAddInt_length (P Q : List Int) :
    (polyAddInt P Q).length = max P.length Q.length := by
  induction P generalizing Q with
  | nil => simp [polyAddInt]
  | cons a ps ih =>
    cases Q with
    | nil => simp [polyAddInt]
    | cons b qs => simp [polyAddInt, ih]

theorem polyAddInt_getLast_of_lt {P Q : List Int} (hP : P ≠ []) (hQ : Q.length < P.length) :
    (polyAddInt P Q).getLast (by
      intro h; have := congrArg List.length h; rw [polyAddInt_length] at this
      cases P with
      | nil => exact hP rfl
      | cons _ _ => simp at this) =
    P.getLast hP := by
  induction P generalizing Q with
  | nil => exact absurd rfl hP
  | cons a ps ih =>
    cases Q with
    | nil => rfl
    | cons b qs =>
      cases ps with
      | nil => simp at hQ
      | cons a' ps' =>
        have hne : polyAddInt (a' :: ps') qs ≠ [] := by
          intro h; have := congrArg List.length h; rw [polyAddInt_length] at this; simp at this
        simp only [polyAddInt]
        rw [List.getLast_cons hne, List.getLast_cons (by simp)]
        exact ih (by simp) (by simp at hQ; omega)

/-- Exact Horner division: for any `P` and `r : Int`,
    `P(x) - P(r) = (x - r) * Q(x)` with `Q.length + 1 = max P.length 1`,
    preserving the leading coefficient whenever `P.length ≥ 2`. -/
theorem poly_sub_eval_factor (P : List Int) (r : Int) :
    ∃ Q : List Int,
      Q.length + 1 = max P.length 1 ∧
      (∀ (hP : P.length ≥ 2) (hQ : Q ≠ []),
        Q.getLast hQ = P.getLast (by intro h; subst h; simp at hP)) ∧
      ∀ x : Int, polyEvalInt P x - polyEvalInt P r = (x - r) * polyEvalInt Q x := by
  induction P with
  | nil =>
    exact ⟨[], rfl, fun h _ => by simp at h, fun x => by simp [polyEvalInt]⟩
  | cons c cs ih =>
    cases cs with
    | nil =>
      exact ⟨[], rfl, fun h _ => by simp at h, fun x => by simp [polyEvalInt]⟩
    | cons c1 cs1 =>
      rcases ih with ⟨Q', hQ'len, _, hQ'eq⟩
      let Q := polyAddInt (c1 :: cs1) (polyScaleInt r Q')
      have hlen_scale : (polyScaleInt r Q').length = cs1.length := by
        rw [polyScaleInt_length]; simp at hQ'len; omega
      have hQlen : Q.length = cs1.length + 1 := by
        dsimp [Q]; rw [polyAddInt_length, hlen_scale]; simp
      refine ⟨Q, ?_, ?_, ?_⟩
      · simp [hQlen]
      · intro _ hQne
        have hlt : (polyScaleInt r Q').length < (c1 :: cs1).length := by
          rw [hlen_scale]; simp
        have hgl := polyAddInt_getLast_of_lt (P := c1 :: cs1) (Q := polyScaleInt r Q') (by simp) hlt
        simpa [Q, List.getLast_cons_cons] using hgl
      · intro x
        dsimp [Q]
        rw [polyEvalInt_add, polyEvalInt_scale]
        have hstep := hQ'eq x
        have h1 : polyEvalInt (c :: c1 :: cs1) x = c + x * polyEvalInt (c1 :: cs1) x := rfl
        have h2 : polyEvalInt (c :: c1 :: cs1) r = c + r * polyEvalInt (c1 :: cs1) r := rfl
        rw [h1, h2, Int.mul_add, Int.mul_left_comm (x - r) r (polyEvalInt Q' x), ← hstep,
            Int.sub_mul, Int.mul_sub]
        omega

/-- Lagrange's Theorem: a monic polynomial of degree `d` has at most `d` roots in `nzRange p`. -/
theorem monic_poly_roots_le {p : Nat} (hp : IsPrime p) (d : Nat) :
    ∀ (P : List Int) (hlen : P.length = d + 1),
      P.getLast (by intro h; subst h; simp at hlen) = 1 →
      ∀ (L : List Nat), L.Nodup → (∀ x ∈ L, x ∈ nzRange p) →
        (∀ x ∈ L, polyEvalInt P (x : Int) ≡ 0 [MOD p]) →
        L.length ≤ d := by
  induction d with
  | zero =>
    intro P hlen hlast L hnodup hsub hroots
    cases L with
    | nil => simp
    | cons x xs =>
      exfalso
      cases P with
      | nil => simp at hlen
      | cons c cs =>
        cases cs with
        | nil =>
          simp at hlast
          subst hlast
          have hr := hroots x (by simp)
          simp only [polyEvalInt, Int.mul_zero, Int.add_zero] at hr
          rw [cong_zero_iff_dvd] at hr
          have hp2 := hp.1
          exact prime_not_dvd_of_lt (p := p) (x := 1) (by omega) (by omega) hr
        | cons _ _ => simp at hlen
  | succ k ih =>
    intro P hlen hlast L hnodup hsub hroots
    cases L with
    | nil => simp
    | cons r rs =>
      have hr_not : r ∉ rs := (List.nodup_cons.mp hnodup).1
      have hrs_nodup : rs.Nodup := (List.nodup_cons.mp hnodup).2
      have hr_root := hroots r (by simp)
      rcases poly_sub_eval_factor P (r : Int) with ⟨Q, hQlen, hQlast, hQeq⟩
      have hQlen' : Q.length = k + 1 := by omega
      have hQlast' : Q.getLast (by intro h; subst h; simp at hQlen') = 1 := by
        have := hQlast (by omega) (by intro h; subst h; simp at hQlen')
        simpa [hlast] using this
      have hrs_roots : ∀ x ∈ rs, polyEvalInt Q (x : Int) ≡ 0 [MOD p] := by
        intro x hx
        have hx_root := hroots x (by simp [hx])
        have hdiff : polyEvalInt P (x : Int) - polyEvalInt P (r : Int) ≡ 0 [MOD p] := by
          simpa using cong_sub hx_root hr_root
        rw [hQeq (x : Int)] at hdiff
        rw [cong_zero_iff_dvd] at hdiff ⊢
        rcases prime_dvd_mul_int hp hdiff with hxr | hQx
        · exfalso
          have hx_nz := mem_nzRange.mp (hsub x (by simp [hx]))
          have hr_nz := mem_nzRange.mp (hsub r (by simp))
          have hceq : (x : Int) ≡ (r : Int) [MOD p] := hxr
          rw [cong_nat_iff (by have := hp.1; omega),
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hceq
          exact hr_not (hceq ▸ hx)
        · exact hQx
      have hle := ih Q hQlen' hQlast' rs hrs_nodup
        (fun x hx => hsub x (by simp [hx])) hrs_roots
      simp only [List.length_cons]
      omega

def polyXPowSubOne (k : Nat) : List Int :=
  (-1) :: (List.replicate (k - 1) 0 ++ [1])

theorem polyXPowSubOne_length {k : Nat} (hk : k ≥ 1) :
    (polyXPowSubOne k).length = k + 1 := by
  simp [polyXPowSubOne]; omega

theorem polyXPowSubOne_getLast {k : Nat} :
    (polyXPowSubOne k).getLast (by simp [polyXPowSubOne]) = 1 := by
  unfold polyXPowSubOne
  rw [List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (by simp)]
  rfl

theorem polyEvalInt_replicate_zero (n : Nat) (x : Int) :
    polyEvalInt (List.replicate n 0 ++ [1]) x = x ^ n := by
  induction n with
  | zero => simp [polyEvalInt]
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, polyEvalInt, Int.zero_add, ih,
      Int.pow_succ, Int.mul_comm]

theorem polyEvalInt_XPowSubOne {k : Nat} (hk : k ≥ 1) (x : Int) :
    polyEvalInt (polyXPowSubOne k) x = x ^ k - 1 := by
  unfold polyXPowSubOne
  simp only [polyEvalInt, polyEvalInt_replicate_zero]
  have hk1 : x ^ k = x * x ^ (k - 1) := by
    have heq : k = (k - 1) + 1 := by omega
    calc x ^ k = x ^ ((k - 1) + 1) := by rw [← heq]
      _ = x ^ (k - 1) * x := Int.pow_succ _ _
      _ = x * x ^ (k - 1) := Int.mul_comm _ _
  rw [hk1]; omega

/-- Number of solutions to `x^k ≡ 1 [MOD p]` in `nzRange p` is at most `k`. -/
theorem card_pow_eq_one_le {p k : Nat} (hp : IsPrime p) (hk : k ≥ 1) :
    ((nzRange p).filter (fun x => decide (x ^ k % p = 1))).length ≤ k := by
  have hp_gt1 : p > 1 := by have := hp.1; omega
  apply monic_poly_roots_le hp k (polyXPowSubOne k)
    (polyXPowSubOne_length hk) polyXPowSubOne_getLast
    ((nzRange p).filter (fun x => decide (x ^ k % p = 1)))
    ((nodup_nzRange p).filter _)
    (fun x hx => (List.mem_filter.mp hx).1)
  intro x hx
  have hcond : x ^ k % p = 1 := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
  rw [polyEvalInt_XPowSubOne hk]
  have h1 : ((x : Int) ^ k) ≡ (1 : Int) [MOD p] := by
    rw [← Int.natCast_pow, cong_nat_one_iff hp_gt1]
    exact hcond
  exact cong_sub h1 (cong_refl p 1) |> fun h => by simpa using h

/-- If `1 ≤ k < p - 1`, there exists `x ∈ nzRange p` with `x^k % p ≠ 1`. -/
theorem exists_pow_ne_one {p k : Nat} (hp : IsPrime p) (hk1 : k ≥ 1) (hk2 : k < p - 1) :
    ∃ x ∈ nzRange p, x ^ k % p ≠ 1 := by
  by_cases hall : ∀ x ∈ nzRange p, x ^ k % p = 1
  · exfalso
    have hfilt : (nzRange p).filter (fun x => decide (x ^ k % p = 1)) = nzRange p := by
      rw [List.filter_eq_self]
      intro x hx
      exact decide_eq_true (hall x hx)
    have hle := card_pow_eq_one_le hp hk1
    rw [hfilt, length_nzRange] at hle
    omega
  · -- Extract witness constructively from decidable filter
    let bad := (nzRange p).filter (fun x => decide (x ^ k % p ≠ 1))
    cases hbad : bad with
    | nil =>
      exfalso
      apply hall
      intro x hx
      by_cases heq : x ^ k % p = 1
      · exact heq
      · exfalso
        have : x ∈ bad := List.mem_filter.mpr ⟨hx, decide_eq_true heq⟩
        rw [hbad] at this; simp at this
    | cons x xs =>
      have hx_mem : x ∈ bad := by rw [hbad]; simp
      exact ⟨x, (List.mem_filter.mp hx_mem).1, decide_eq_true_eq.mp (List.mem_filter.mp hx_mem).2⟩

theorem pow_cong_one_of_dvd {p d e : Nat} {a : Int} (hd : d ∣ e)
    (h : a ^ d ≡ 1 [MOD p]) : a ^ e ≡ 1 [MOD p] := by
  rcases hd with ⟨q, rfl⟩
  rw [Int.pow_mul]
  simpa [Int.one_pow] using cong_pow h q

def HasOrder (p : Nat) (a : Int) (n : Nat) : Prop :=
  n ≥ 1 ∧ (a ^ n ≡ 1 [MOD p]) ∧ ∀ k, 1 ≤ k → k < n → ¬ (a ^ k ≡ 1 [MOD p])

theorem order_dvd_of_pow_cong_one {p n e : Nat} {a : Int}
    (hord : HasOrder p a n) (he : a ^ e ≡ 1 [MOD p]) : n ∣ e := by
  have hr : e % n < n := Nat.mod_lt e hord.1
  have hdiv : n * (e / n) + e % n = e := Nat.div_add_mod e n
  have h1 : a ^ (n * (e / n)) ≡ 1 [MOD p] := pow_cong_one_of_dvd (Nat.dvd_mul_right n (e / n)) hord.2.1
  have h2 : a ^ (n * (e / n)) * a ^ (e % n) = a ^ e := by
    rw [← Int.pow_add, hdiv]
  have h3 : 1 * a ^ (e % n) ≡ 1 [MOD p] :=
    cong_trans (cong_mul (cong_symm h1) (cong_refl p _)) (h2 ▸ he)
  simp only [Int.one_mul] at h3
  by_cases hr0 : e % n = 0
  · exact Nat.dvd_of_mod_eq_zero hr0
  · exfalso
    exact hord.2.2 (e % n) (by omega) hr h3

theorem dvd_of_coprime_dvd_mul {a b c : Nat} (hcop : Nat.gcd a b = 1) (hd : a ∣ c * b) :
    a ∣ c := by
  have hbez := extGcd_spec a b
  rw [hcop] at hbez
  dsimp only at hbez
  rcases hd with ⟨q, hq⟩
  have hi : (a : Int) ∣ (c : Int) := by
    refine ⟨(c : Int) * (extGcd a b).1 + (q : Int) * (extGcd a b).2, ?_⟩
    have hc1 : (c : Int) = (c : Int) * ((a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2) := by
      rw [hbez]; simp
    have hq' : (c : Int) * (b : Int) = (a : Int) * (q : Int) := by
      rw [← Int.natCast_mul, ← Int.natCast_mul, hq]
    calc (c : Int)
      _ = (c : Int) * ((a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2) := hc1
      _ = (c : Int) * ((a : Int) * (extGcd a b).1) + (c : Int) * ((b : Int) * (extGcd a b).2) := Int.mul_add _ _ _
      _ = (a : Int) * ((c : Int) * (extGcd a b).1) + ((c : Int) * (b : Int)) * (extGcd a b).2 := by
          rw [Int.mul_left_comm, Int.mul_assoc]
      _ = (a : Int) * ((c : Int) * (extGcd a b).1) + (a : Int) * ((q : Int) * (extGcd a b).2) := by
          rw [hq', Int.mul_assoc]
      _ = (a : Int) * ((c : Int) * (extGcd a b).1 + (q : Int) * (extGcd a b).2) := (Int.mul_add _ _ _).symm
  exact (dvd_int_ofNat_iff a c).mp hi

theorem hasOrder_mul_coprime {p n1 n2 : Nat} {a1 a2 : Int}
    (h1 : HasOrder p a1 n1) (h2 : HasOrder p a2 n2) (hcop : Nat.gcd n1 n2 = 1) :
    HasOrder p (a1 * a2) (n1 * n2) := by
  refine ⟨Nat.mul_pos h1.1 h2.1, ?_, ?_⟩
  · rw [Int.mul_pow]
    have ha1 := pow_cong_one_of_dvd (Nat.dvd_mul_right n1 n2) h1.2.1
    have ha2 := pow_cong_one_of_dvd (Nat.dvd_mul_left n2 n1) h2.2.1
    simpa using cong_mul ha1 ha2
  · intro k hk1 hk2 hpow
    have hkn2 : (a1 * a2) ^ (k * n2) ≡ 1 [MOD p] := pow_cong_one_of_dvd (Nat.dvd_mul_right k n2) hpow
    rw [Int.mul_pow] at hkn2
    have ha2_kn2 : a2 ^ (k * n2) ≡ 1 [MOD p] := pow_cong_one_of_dvd (Nat.dvd_mul_left n2 k) h2.2.1
    have ha1_kn2 : a1 ^ (k * n2) ≡ 1 [MOD p] := by
      have := cong_trans (cong_symm (cong_mul (cong_refl p (a1 ^ (k * n2))) ha2_kn2)) hkn2
      simpa using this
    have hd1 : n1 ∣ k := dvd_of_coprime_dvd_mul hcop (order_dvd_of_pow_cong_one h1 ha1_kn2)
    have hkn1 : (a1 * a2) ^ (k * n1) ≡ 1 [MOD p] := pow_cong_one_of_dvd (Nat.dvd_mul_right k n1) hpow
    rw [Int.mul_pow] at hkn1
    have ha1_kn1 : a1 ^ (k * n1) ≡ 1 [MOD p] := pow_cong_one_of_dvd (Nat.dvd_mul_left n1 k) h1.2.1
    have ha2_kn1 : a2 ^ (k * n1) ≡ 1 [MOD p] := by
      have := cong_trans (cong_symm (cong_mul ha1_kn1 (cong_refl p (a2 ^ (k * n1))))) hkn1
      simpa using this
    have hd2 : n2 ∣ k := dvd_of_coprime_dvd_mul (by rw [Nat.gcd_comm]; exact hcop)
      (order_dvd_of_pow_cong_one h2 ha2_kn1)
    rcases hd1 with ⟨q1, rfl⟩
    have hd2' : n2 ∣ q1 := dvd_of_coprime_dvd_mul (by rw [Nat.gcd_comm]; exact hcop)
      (by rw [Nat.mul_comm]; exact hd2)
    rcases hd2' with ⟨q3, rfl⟩
    cases q3 with
    | zero => simp at hk1
    | succ q3' =>
      have : n1 * (n2 * (q3' + 1)) ≥ n1 * n2 := by
        rw [← Nat.mul_assoc]
        exact Nat.le_mul_of_pos_right (n1 * n2) (Nat.succ_pos q3')
      omega

theorem exists_order_prime_pow {p q a : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (ha : a ≥ 1) (hdvd : q ^ a ∣ p - 1) :
    ∃ b : Int, ¬ ((p : Int) ∣ b) ∧ HasOrder p b (q ^ a) := by
  have hp_pos : p > 0 := by have := hp.1; omega
  have hq2 := hq.1
  have hqa_pos : q ^ a ≥ 1 := Nat.one_le_pow a q (by omega)
  have hq_dvd_qa : q ∣ q ^ a := by
    have : a = (a - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left q _
  have hq_dvd_pm1 : q ∣ p - 1 := Nat.dvd_trans hq_dvd_qa hdvd
  let e := (p - 1) / q
  have he_mul : e * q = p - 1 := Nat.div_mul_cancel hq_dvd_pm1
  have he1 : e ≥ 1 := by
    have hp2 := hp.1
    cases he0 : e with
    | zero => rw [he0] at he_mul; simp at he_mul; omega
    | succ _ => omega
  have he2 : e < p - 1 := by
    have : e * 2 ≤ e * q := Nat.mul_le_mul_left e hq2
    omega
  rcases exists_pow_ne_one hp he1 he2 with ⟨x, hx_nz, hx_ne⟩
  have hx_b := mem_nzRange.mp hx_nz
  have hx_nd : ¬ ((p : Int) ∣ (x : Int)) := prime_not_dvd_of_lt hx_b.1 (by omega)
  let c := (p - 1) / (q ^ a)
  have hc_mul : c * q ^ a = p - 1 := Nat.div_mul_cancel hdvd
  let b : Int := (x : Int) ^ c
  refine ⟨b, prime_not_dvd_pow hp hx_nd c, hqa_pos, ?_, ?_⟩
  · dsimp [b]; rw [← Int.pow_mul, hc_mul]; exact fermat_little hp hx_nd
  · intro k hk1 hk2 hpow
    have hba : b ^ (q ^ a) ≡ 1 [MOD p] := by
      dsimp [b]; rw [← Int.pow_mul, hc_mul]; exact fermat_little hp hx_nd
    let g := Nat.gcd k (q ^ a)
    have hg_lt : g < q ^ a := Nat.lt_of_le_of_lt (Nat.gcd_le_left (q ^ a) hk1) hk2
    have hg_dvd_qa : g ∣ q ^ a := Nat.gcd_dvd_right k (q ^ a)
    have hg_dvd_prev : g ∣ q ^ (a - 1) := by
      have hdiv_pp : ∀ n d, d ∣ q ^ n → d < q ^ n → d ∣ q ^ (n - 1) := by
        intro n
        induction n with
        | zero => intro d _ hlt; simp at hlt; omega
        | succ m ih =>
          intro d hd hlt
          by_cases hqd : q ∣ d
          · rcases hqd with ⟨d', rfl⟩
            have hd' : d' ∣ q ^ m := by
              rw [Nat.pow_succ] at hd
              have hd2 : d' * q ∣ q ^ m * q := by rw [Nat.mul_comm d' q]; exact hd
              exact Nat.dvd_of_mul_dvd_mul_right (by omega) hd2
            cases m with
            | zero =>
              have hd1 : d' = 1 := Nat.dvd_one.mp (by simpa using hd')
              subst hd1; simp at hlt
            | succ m' =>
              have hlt' : d' < q ^ (m' + 1) := by
                rw [Nat.pow_succ] at hlt
                have hlt2 : d' * q < q ^ (m' + 1) * q := by rw [Nat.mul_comm d' q]; exact hlt
                exact Nat.lt_of_mul_lt_mul_right hlt2
              have hstep := ih d' hd' hlt'
              have : q * d' ∣ q * q ^ m' := Nat.mul_dvd_mul_left q hstep
              simpa [Nat.pow_succ, Nat.mul_comm] using this
          · have hd1 : d = 1 := by
              have hnodvd : ∀ t, d ∣ q ^ t → d = 1 := by
                intro t
                induction t with
                | zero => intro h; exact Nat.dvd_one.mp h
                | succ s ihs =>
                  intro h; rw [Nat.pow_succ] at h
                  have hcop : Nat.gcd d q = 1 := by
                    rw [Nat.gcd_comm]; exact coprime_of_prime_not_dvd hq hqd
                  exact ihs (dvd_of_coprime_dvd_mul hcop h)
              exact hnodvd (m + 1) hd
            subst hd1; exact Nat.one_dvd _
      exact hdiv_pp a g hg_dvd_qa hg_lt
    have hbg : b ^ g ≡ 1 [MOD p] := by
      have hbez := extGcd_spec k (q ^ a)
      dsimp only at hbez
      let u := (extGcd k (q ^ a)).1
      let v := (extGcd k (q ^ a)).2
      let up := u.toNat
      let um := (-u).toNat
      let vp := v.toNat
      let vm := (-v).toNat
      have hu : (up : Int) - (um : Int) = u := by omega
      have hv : (vp : Int) - (vm : Int) = v := by omega
      have hpos_int : (k : Int) * (up : Int) + ((q ^ a : Nat) : Int) * (vp : Int) =
          (g : Int) + (k : Int) * (um : Int) + ((q ^ a : Nat) : Int) * (vm : Int) := by
        have hku : (k : Int) * u = (k : Int) * (up : Int) - (k : Int) * (um : Int) := by
          rw [← Int.mul_sub, hu]
        have hqv : ((q ^ a : Nat) : Int) * v =
            ((q ^ a : Nat) : Int) * (vp : Int) - ((q ^ a : Nat) : Int) * (vm : Int) := by
          rw [← Int.mul_sub, hv]
        have hbez' : (k : Int) * u + ((q ^ a : Nat) : Int) * v = (g : Int) := hbez
        omega
      have hpos_eq : k * up + q ^ a * vp = g + k * um + q ^ a * vm := by
        have : ((k * up + q ^ a * vp : Nat) : Int) = ((g + k * um + q ^ a * vm : Nat) : Int) := by
          simpa [Int.natCast_add, Int.natCast_mul] using hpos_int
        exact Int.ofNat.inj this
      have h1 : b ^ (k * up + q ^ a * vp) ≡ 1 [MOD p] := by
        rw [Int.pow_add]
        have hp1 := pow_cong_one_of_dvd (Nat.dvd_mul_right k up) hpow
        have hp2 := pow_cong_one_of_dvd (Nat.dvd_mul_right (q ^ a) vp) hba
        simpa using cong_mul hp1 hp2
      have h2 : b ^ (g + k * um + q ^ a * vm) ≡ b ^ g [MOD p] := by
        rw [Int.pow_add, Int.pow_add]
        have hm1 := pow_cong_one_of_dvd (Nat.dvd_mul_right k um) hpow
        have hm2 := pow_cong_one_of_dvd (Nat.dvd_mul_right (q ^ a) vm) hba
        have := cong_mul (cong_mul (cong_refl p (b ^ g)) hm1) hm2
        simpa using this
      rw [hpos_eq] at h1
      exact cong_trans (cong_symm h2) h1
    have hb_prev : b ^ (q ^ (a - 1)) ≡ 1 [MOD p] := pow_cong_one_of_dvd hg_dvd_prev hbg
    have hexp : c * q ^ (a - 1) = e := by
      have hmulq : c * q ^ (a - 1) * q = e * q := by
        calc c * q ^ (a - 1) * q
          _ = c * (q ^ (a - 1) * q) := Nat.mul_assoc _ _ _
          _ = c * q ^ ((a - 1) + 1) := by rw [Nat.pow_succ]
          _ = c * q ^ a := by rw [show a - 1 + 1 = a by omega]
          _ = p - 1 := hc_mul
          _ = e * q := he_mul.symm
      exact Nat.eq_of_mul_eq_mul_right (by omega) hmulq
    dsimp [b] at hb_prev
    rw [← Int.pow_mul, hexp, ← Int.natCast_pow, cong_nat_one_iff (by have := hp.1; omega)] at hb_prev
    exact hx_ne hb_prev

def findMinDiv (n k : Nat) (hk : 2 ≤ k) (_hle : k ≤ n) : Nat :=
  if n % k = 0 then k
  else if h : k + 1 ≤ n then findMinDiv n (k + 1) (by omega) h
  else n
termination_by n - k

theorem findMinDiv_spec (n k : Nat) (hk : 2 ≤ k) (hle : k ≤ n)
    (hnone : ∀ d, 2 ≤ d → d < k → ¬ (d ∣ n)) :
    let r := findMinDiv n k hk hle
    2 ≤ r ∧ r ∣ n ∧ ∀ d, 2 ≤ d → d < r → ¬ (d ∣ n) := by
  unfold findMinDiv
  split
  · rename_i hmod
    exact ⟨hk, Nat.dvd_of_mod_eq_zero hmod, hnone⟩
  · rename_i hmod
    split
    · rename_i hnext
      apply findMinDiv_spec n (k + 1) (by omega) hnext
      intro d hd1 hd2
      by_cases hdk : d = k
      · subst hdk; intro hdvd; exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
      · exact hnone d hd1 (by omega)
    · rename_i hnotnext
      have hkn : k = n := by omega
      subst hkn
      exact ⟨hk, Nat.dvd_refl k, hnone⟩
termination_by n - k

theorem exists_prime_dvd {n : Nat} (hn : n ≥ 2) : ∃ q, IsPrime q ∧ q ∣ n := by
  have hq := findMinDiv_spec n 2 (by omega) hn (fun d hd1 hd2 => by omega)
  dsimp only at hq
  refine ⟨findMinDiv n 2 (by omega) hn, ⟨hq.1, ?_⟩, hq.2.1⟩
  intro d hd
  have hd_pos : d ≥ 1 := by
    rcases hd with ⟨m, hm⟩
    cases d with
    | zero => simp at hm; omega
    | succ _ => omega
  have hd_le : d ≤ findMinDiv n 2 (by omega) hn := Nat.le_of_dvd (by omega) hd
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases h2 : d = findMinDiv n 2 (by omega) hn
    · exact Or.inr h2
    · exfalso
      exact hq.2.2 d (by omega) (by omega) (Nat.dvd_trans hd hq.2.1)

def maxPowDiv (q n : Nat) (hq : q ≥ 2) (hn : n ≥ 1) : Nat × Nat :=
  if h : n % q = 0 then
    let res := maxPowDiv q (n / q) hq (by
      have : q ∣ n := Nat.dvd_of_mod_eq_zero h
      rcases this with ⟨m, rfl⟩
      cases m with
      | zero => simp at hn
      | succ m' => rw [Nat.mul_div_cancel_left _ (by omega)]; omega)
    (res.1 + 1, res.2)
  else (0, n)
termination_by n
decreasing_by exact Nat.div_lt_self hn hq

theorem maxPowDiv_spec (q n : Nat) (hq : q ≥ 2) (hn : n ≥ 1) :
    let res := maxPowDiv q n hq hn
    q ^ res.1 * res.2 = n ∧ res.2 ≥ 1 ∧ ¬ (q ∣ res.2) := by
  unfold maxPowDiv
  by_cases hmod : n % q = 0
  · simp only [hmod, dite_true]
    have hdiv_pos : n / q ≥ 1 := by
      have : q ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases this with ⟨m, rfl⟩
      cases m with
      | zero => simp at hn
      | succ m' => rw [Nat.mul_div_cancel_left _ (by omega)]; omega
    have ih := maxPowDiv_spec q (n / q) hq hdiv_pos
    dsimp only at ih ⊢
    refine ⟨?_, ih.2.1, ih.2.2⟩
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm q (maxPowDiv q (n / q) hq hdiv_pos).2,
        ← Nat.mul_assoc, ih.1]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
  · simp only [hmod, dite_false]
    exact ⟨by simp, hn, fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)⟩
termination_by n
decreasing_by exact Nat.div_lt_self hn hq

/-- For any divisor `e ≥ 1` of `p - 1` (prime `p`), there exists an element of exact order `e` mod `p`. -/
theorem exists_order_of_dvd {p : Nat} (hp : IsPrime p) :
    ∀ e, e ≥ 1 → e ∣ p - 1 → ∃ g : Int, ¬ ((p : Int) ∣ g) ∧ HasOrder p g e := by
  intro e
  suffices hstrong : ∀ N e, e ≤ N → e ≥ 1 → e ∣ p - 1 →
      ∃ g : Int, ¬ ((p : Int) ∣ g) ∧ HasOrder p g e from
    fun he1 hed => hstrong e e (Nat.le_refl e) he1 hed
  intro N
  induction N with
  | zero => intro e hle he1; omega
  | succ M ih =>
    intro e hle he1 hed
    by_cases he_eq1 : e = 1
    · subst he_eq1
      have hp2 := hp.1
      exact ⟨1, prime_not_dvd_of_lt (p := p) (x := 1) (by omega) (by omega),
        ⟨by omega, cong_refl p 1, fun k hk1 hk2 => by omega⟩⟩
    · rcases exists_prime_dvd (show e ≥ 2 by omega) with ⟨q, hq, hq_dvd⟩
      have hsp := maxPowDiv_spec q e hq.1 he1
      dsimp only at hsp
      let a := (maxPowDiv q e hq.1 he1).1
      let r := (maxPowDiv q e hq.1 he1).2
      have hsp' : q ^ a * r = e ∧ r ≥ 1 ∧ ¬ (q ∣ r) := hsp
      have ha1 : a ≥ 1 := by
        by_cases ha0 : a = 0
        · rw [ha0] at hsp'; simp at hsp'; exact absurd (hsp'.1 ▸ hq_dvd) hsp'.2.2
        · omega
      have hqa_dvd : q ^ a ∣ p - 1 := Nat.dvd_trans ⟨r, hsp'.1.symm⟩ hed
      have hr_dvd : r ∣ p - 1 := Nat.dvd_trans ⟨q ^ a, by rw [Nat.mul_comm]; exact hsp'.1.symm⟩ hed
      have hqa_gt1 : q ^ a ≥ 2 := by
        have hq2 := hq.1
        have : a = (a - 1) + 1 := by omega
        rw [this, Nat.pow_succ]
        have := Nat.one_le_pow (a - 1) q (by omega)
        have : q ^ (a - 1) * q ≥ 1 * 2 := Nat.mul_le_mul this hq2
        omega
      have hr_lt : r < e := by
        have : 2 * r ≤ q ^ a * r := Nat.mul_le_mul_right r hqa_gt1
        omega
      rcases exists_order_prime_pow hp hq ha1 hqa_dvd with ⟨g1, hg1_nd, hg1_ord⟩
      rcases ih r (by omega) hsp'.2.1 hr_dvd with ⟨g2, hg2_nd, hg2_ord⟩
      have hcop : Nat.gcd (q ^ a) r = 1 := by
        have hg_pos : Nat.gcd (q ^ a) r ≥ 1 := Nat.gcd_pos_of_pos_right (q ^ a) hsp'.2.1
        by_cases h1 : Nat.gcd (q ^ a) r = 1
        · exact h1
        · exfalso
          rcases exists_prime_dvd (show Nat.gcd (q ^ a) r ≥ 2 by omega) with ⟨l, hl, hl_dvd⟩
          have hl_qa : l ∣ q ^ a := Nat.dvd_trans hl_dvd (Nat.gcd_dvd_left _ _)
          have hl_r : l ∣ r := Nat.dvd_trans hl_dvd (Nat.gcd_dvd_right _ _)
          have hl_q : l ∣ q := by
            have hdvd_pow : ∀ t, l ∣ q ^ t → l ∣ q := by
              intro t
              induction t with
              | zero => intro h; have := Nat.dvd_one.mp h; have := hl.1; omega
              | succ s ihs =>
                intro h; rw [Nat.pow_succ] at h
                rcases prime_dvd_mul_nat hl h with h1 | h2
                · exact ihs h1
                · exact h2
            exact hdvd_pow a hl_qa
          rcases hq.2 l hl_q with h1' | h2'
          · have := hl.1; omega
          · subst h2'; exact hsp'.2.2 hl_r
      refine ⟨g1 * g2, ?_, ?_⟩
      · intro hd
        rcases prime_dvd_mul_int hp hd with h1 | h2
        · exact hg1_nd h1
        · exact hg2_nd h2
      · rw [← hsp'.1]
        exact hasOrder_mul_coprime hg1_ord hg2_ord hcop

theorem exists_primitive_root {p : Nat} (hp : IsPrime p) :
    ∃ g : Int, ¬ ((p : Int) ∣ g) ∧ HasOrder p g (p - 1) :=
  exists_order_of_dvd hp (p - 1) (by have := hp.1; omega) (Nat.dvd_refl _)

/-! ### Section 7: Euler's Criterion, Gauss's Lemma, and Second Supplement -/

def halfBar (p x : Nat) : Nat :=
  let r := x % p
  if r ≤ (p - 1) / 2 then r else p - r

theorem halfBar_mem_halfRange {p x : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    (hnd : ¬ (p ∣ x)) : halfBar p x ∈ halfRange p := by
  have hp_pos : p > 0 := by have := hp.1; omega
  have hr_pos : x % p ≥ 1 := by
    by_cases h0 : x % p = 0
    · exfalso; exact hnd (Nat.dvd_of_mod_eq_zero h0)
    · omega
  have hr_lt : x % p < p := Nat.mod_lt x hp_pos
  rw [mem_halfRange]
  unfold halfBar
  dsimp only
  split <;> omega

theorem halfBar_cong_pm {p x : Nat} (hp_pos : p > 0) :
    (if x % p ≤ (p - 1) / 2 then (halfBar p x : Int) ≡ (x : Int) [MOD p]
     else (halfBar p x : Int) ≡ -(x : Int) [MOD p]) := by
  unfold halfBar
  dsimp only
  split
  · exact cong_natMod p x
  · have h1 := cong_natMod p x
    have hr_lt : x % p < p := Nat.mod_lt x hp_pos
    have h2 : ((p - x % p : Nat) : Int) ≡ -((x % p : Nat) : Int) [MOD p] := ⟨1, by omega⟩
    exact cong_trans h2 (cong_neg h1)

theorem halfBar_sq_cong {p x : Nat} (hp_pos : p > 0) :
    ((halfBar p x : Int) ^ 2) ≡ (x : Int) ^ 2 [MOD p] := by
  have h := halfBar_cong_pm (x := x) hp_pos
  split at h
  · exact cong_pow h 2
  · have h2 := cong_pow h 2
    have hneg : (-(x : Int)) ^ 2 = (x : Int) ^ 2 := by
      simp [Int.pow_succ, Int.neg_mul_neg]
    rw [hneg] at h2
    exact h2

def gaussNegCount (p a : Nat) : Nat :=
  ((halfRange p).filter (fun x => decide ((a * x) % p > (p - 1) / 2))).length

/-- Gauss's Lemma: for odd prime `p` and `p ∤ a`,
    `a^((p-1)/2) ≡ (-1)^(gaussNegCount p a) [MOD p]`. -/
theorem gauss_lemma {p a : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hnd : ¬ (p ∣ a)) :
    ((a : Int) ^ ((p - 1) / 2)) ≡ (-1 : Int) ^ (gaussNegCount p a) [MOD p] := by
  have hp_pos : p > 0 := by have := hp.1; omega
  let m := (p - 1) / 2
  have ha_nd : ¬ ((p : Int) ∣ (a : Int)) := fun h => hnd ((dvd_int_ofNat_iff p a).mp h)
  have hmaps : ∀ x ∈ halfRange p, halfBar p (a * x) ∈ halfRange p := by
    intro x hx
    apply halfBar_mem_halfRange hp hodd
    intro hdvd
    rcases prime_dvd_mul_nat hp hdvd with h1 | h2
    · exact hnd h1
    · rw [mem_halfRange] at hx
      exact prime_not_dvd_of_lt hx.1 (by omega) ((dvd_int_ofNat_iff p x).mpr h2)
  have hinj : ∀ x ∈ halfRange p, ∀ y ∈ halfRange p,
      halfBar p (a * x) = halfBar p (a * y) → x = y := by
    intro x hx y hy hxy
    have hsq1 := halfBar_sq_cong (x := a * x) hp_pos
    have hsq2 := halfBar_sq_cong (x := a * y) hp_pos
    rw [hxy] at hsq1
    have hsq : ((a * x : Nat) : Int) ^ 2 ≡ ((a * y : Nat) : Int) ^ 2 [MOD p] :=
      cong_trans (cong_symm hsq1) hsq2
    rw [Int.natCast_mul, Int.natCast_mul, Int.mul_pow, Int.mul_pow] at hsq
    have hxy_sq := cong_cancel_left hp (prime_not_dvd_pow hp ha_nd 2) hsq
    have hfac : (p : Int) ∣ ((x : Int) - (y : Int)) * ((x : Int) + (y : Int)) := by
      have : ((x : Int) - (y : Int)) * ((x : Int) + (y : Int)) = (x : Int) ^ 2 - (y : Int) ^ 2 := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (y : Int) (x : Int)]
        simp [Int.pow_succ]; omega
      rw [this]; exact hxy_sq
    rw [mem_halfRange] at hx hy
    rcases prime_dvd_mul_int hp hfac with hsub | hadd
    · have hceq : (x : Int) ≡ (y : Int) [MOD p] := hsub
      rw [cong_nat_iff hp_pos, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hceq
      exact hceq
    · exfalso
      have hcast : ((x + y : Nat) : Int) = (x : Int) + (y : Int) := by omega
      exact prime_not_dvd_of_lt (show 1 ≤ x + y by omega) (by omega) (hcast ▸ hadd)
  have hperm : ((halfRange p).map (fun x => halfBar p (a * x))).Perm (halfRange p) :=
    perm_map_of_bij (nodup_halfRange p) (nodup_halfRange p) hmaps hinj rfl
  let sgn (x : Nat) : Int := if (a * x) % p ≤ m then 1 else -1
  have hterm : ∀ x ∈ halfRange p, (halfBar p (a * x) : Int) ≡ sgn x * ((a : Int) * (x : Int)) [MOD p] := by
    intro x _
    have h := halfBar_cong_pm (x := a * x) hp_pos
    dsimp only [sgn, m] at h ⊢
    by_cases hc : (a * x) % p ≤ (p - 1) / 2
    · simp only [hc, ite_true] at h ⊢
      rw [Int.one_mul]; simpa [Int.natCast_mul] using h
    · simp only [hc, ite_false] at h ⊢
      simpa [Int.natCast_mul] using h
  have hfact_half : listProdInt ((halfRange p).map (fun x : Nat => (x : Int))) = (fact m : Int) := by
    unfold halfRange; exact (fact_eq_listProdInt m).symm
  have hprod_eq :
      listProdInt (((halfRange p).map (fun x => halfBar p (a * x))).map (fun x : Nat => (x : Int))) =
      (fact m : Int) := by
    rw [listProdInt_perm (hperm.map (fun x : Nat => (x : Int))), hfact_half]
  have hprod_cong :
      (fact m : Int) ≡
      listProdInt ((halfRange p).map sgn) * ((a : Int) ^ m * (fact m : Int)) [MOD p] := by
    have h1 := cong_listProdInt (halfRange p) (fun x => (halfBar p (a * x) : Int))
      (fun x => sgn x * ((a : Int) * (x : Int))) hterm
    rw [listProdInt_map_mul, listProdInt_map_mul, listProdInt_map_const, length_halfRange] at h1
    change listProdInt ((halfRange p).map (fun x => (halfBar p (a * x) : Int))) ≡
      listProdInt ((halfRange p).map sgn) * ((a : Int) ^ m * listProdInt ((halfRange p).map (fun x : Nat => (x : Int)))) [MOD p] at h1
    rw [hfact_half] at h1
    have h1_lhs : listProdInt ((halfRange p).map (fun x => (halfBar p (a * x) : Int))) = (fact m : Int) := by
      rw [← hprod_eq, List.map_map]; rfl
    rw [h1_lhs] at h1
    exact h1
  have hsgn_prod : ∀ L : List Nat,
      listProdInt (L.map sgn) = (-1 : Int) ^ (L.filter (fun x => decide ((a * x) % p > m))).length := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, listProdInt_cons, ih, List.filter_cons]
      dsimp only [sgn]
      by_cases hc : (a * x) % p ≤ m
      · have hgt : decide ((a * x) % p > m) = false := by
          rw [decide_eq_false_iff_not]; omega
        simp only [hc, ite_true, hgt]; simp
      · have hgt : decide ((a * x) % p > m) = true := by
          rw [decide_eq_true_eq]; omega
        simp only [hc, ite_false, hgt]; simp [Int.pow_succ, Int.mul_comm]
  rw [hsgn_prod (halfRange p)] at hprod_cong
  change (fact m : Int) ≡ (-1 : Int) ^ (gaussNegCount p a) * ((a : Int) ^ m * (fact m : Int)) [MOD p] at hprod_cong
  rw [← Int.mul_assoc] at hprod_cong
  have hcancel : 1 ≡ (-1 : Int) ^ (gaussNegCount p a) * (a : Int) ^ m [MOD p] := by
    have h1 : 1 * (fact m : Int) ≡ ((-1 : Int) ^ (gaussNegCount p a) * (a : Int) ^ m) * (fact m : Int) [MOD p] := by
      simpa using hprod_cong
    exact cong_cancel_right hp (prime_not_dvd_fact hp (by omega)) h1
  have hmul := cong_mul (cong_refl p ((-1 : Int) ^ (gaussNegCount p a))) hcancel
  have hsq : (-1 : Int) ^ (gaussNegCount p a) * ((-1 : Int) ^ (gaussNegCount p a) * (a : Int) ^ m) = (a : Int) ^ m := by
    rw [← Int.mul_assoc, ← Int.pow_add,
        show gaussNegCount p a + gaussNegCount p a = 2 * gaussNegCount p a by omega,
        neg_one_pow_two_mul, Int.one_mul]
  rw [hsq, Int.mul_one] at hmul
  exact cong_symm hmul

/-- Euler's Criterion: for odd prime `p` and `p ∤ a`,
    `a^((p-1)/2) ≡ 1 [MOD p]` iff `a` is a quadratic residue mod `p`. -/
theorem euler_criterion {p a : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (hnd : ¬ (p ∣ a)) :
    ((a : Int) ^ ((p - 1) / 2) ≡ 1 [MOD p]) ↔ IsQR p a := by
  have hp_pos : p > 0 := by have := hp.1; omega
  have h2m : 2 * ((p - 1) / 2) = p - 1 := by omega
  have ha_mod : a % p ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  constructor
  · intro hpow
    rcases exists_primitive_root hp with ⟨g, hg_nd, hg_ord⟩
    let pows := (List.range (p - 1)).map (fun k => ((g ^ k) % (p : Int)).toNat)
    have hmaps : ∀ k ∈ List.range (p - 1), ((g ^ k) % (p : Int)).toNat ∈ nzRange p := by
      intro k _
      rw [mem_nzRange]
      have hnn : 0 ≤ (g ^ k) % (p : Int) := Int.emod_nonneg _ (by omega)
      have hlt : (g ^ k) % (p : Int) < (p : Int) := Int.emod_lt_of_pos _ (by omega)
      refine ⟨?_, by omega⟩
      by_cases h0 : ((g ^ k) % (p : Int)).toNat = 0
      · exfalso
        exact prime_not_dvd_pow hp hg_nd k (Int.dvd_of_emod_eq_zero (by omega))
      · omega
    have hinj : ∀ k1 ∈ List.range (p - 1), ∀ k2 ∈ List.range (p - 1),
        ((g ^ k1) % (p : Int)).toNat = ((g ^ k2) % (p : Int)).toNat → k1 = k2 := by
      intro k1 hk1 k2 hk2 heq
      rw [List.mem_range] at hk1 hk2
      have hnn1 : 0 ≤ (g ^ k1) % (p : Int) := Int.emod_nonneg _ (by omega)
      have hnn2 : 0 ≤ (g ^ k2) % (p : Int) := Int.emod_nonneg _ (by omega)
      have hc : g ^ k1 ≡ g ^ k2 [MOD p] := by
        rw [cong_iff_emod_eq hp_pos]; omega
      by_cases hle : k1 ≤ k2
      · by_cases hlt : k1 < k2
        · exfalso
          have hsplit : g ^ k2 = g ^ k1 * g ^ (k2 - k1) := by
            rw [← Int.pow_add]; congr 1; omega
          have h1 : g ^ k1 * 1 ≡ g ^ k1 * g ^ (k2 - k1) [MOD p] := by
            simpa [hsplit] using hc
          have h2 := cong_cancel_left hp (prime_not_dvd_pow hp hg_nd k1) h1
          exact hg_ord.2.2 (k2 - k1) (by omega) (by omega) (cong_symm h2)
        · omega
      · exfalso
        have hsplit : g ^ k1 = g ^ k2 * g ^ (k1 - k2) := by
          rw [← Int.pow_add]; congr 1; omega
        have h1 : g ^ k2 * g ^ (k1 - k2) ≡ g ^ k2 * 1 [MOD p] := by
          simpa [hsplit] using hc
        have h2 := cong_cancel_left hp (prime_not_dvd_pow hp hg_nd k2) h1
        exact hg_ord.2.2 (k1 - k2) (by omega) (by omega) h2
    have hperm : pows.Perm (nzRange p) :=
      perm_map_of_bij List.nodup_range (nodup_nzRange p) hmaps hinj (by simp [length_nzRange])
    have ha_mem : a % p ∈ nzRange p := by
      rw [mem_nzRange]; have := Nat.mod_lt a hp_pos; omega
    have ha_in_pows : a % p ∈ pows := hperm.symm.subset ha_mem
    rcases List.mem_map.mp ha_in_pows with ⟨k, hk, hkeq⟩
    have ha_cong_gk : (a : Int) ≡ g ^ k [MOD p] := by
      have hnn : 0 ≤ (g ^ k) % (p : Int) := Int.emod_nonneg _ (by omega)
      rw [cong_iff_emod_eq hp_pos]; omega
    have hgk_m : g ^ (k * ((p - 1) / 2)) ≡ 1 [MOD p] := by
      rw [Int.pow_mul]
      exact cong_trans (cong_pow (cong_symm ha_cong_gk) ((p - 1) / 2)) hpow
    have hdvd : (p - 1) ∣ k * ((p - 1) / 2) := order_dvd_of_pow_cong_one hg_ord hgk_m
    have hkeven : 2 ∣ k := by
      rcases hdvd with ⟨q, hq⟩
      have hm_pos : (p - 1) / 2 > 0 := by have := hp.1; omega
      have h1 : k * ((p - 1) / 2) = (2 * q) * ((p - 1) / 2) := by
        rw [Nat.mul_right_comm, h2m]; exact hq
      exact ⟨q, Nat.eq_of_mul_eq_mul_right hm_pos h1⟩
    rcases hkeven with ⟨j, rfl⟩
    let x := ((g ^ j) % (p : Int)).toNat
    have hx_nn : 0 ≤ (g ^ j) % (p : Int) := Int.emod_nonneg _ (by omega)
    have hx_eq : (x : Int) = (g ^ j) % (p : Int) := Int.toNat_of_nonneg hx_nn
    have hx_lt : x < p := by
      have := Int.emod_lt_of_pos (g ^ j) (show (0 : Int) < (p : Int) by omega)
      omega
    refine ⟨ha_mod, x, hx_lt, ?_⟩
    have hx_cong : (x : Int) ≡ g ^ j [MOD p] := by
      rw [cong_iff_emod_eq hp_pos, hx_eq, Int.emod_emod]
    have hsq : ((x * x : Nat) : Int) ≡ (a : Int) [MOD p] := by
      rw [Int.natCast_mul]
      have h1 := cong_mul hx_cong hx_cong
      have h2 : g ^ j * g ^ j = g ^ (2 * j) := by
        rw [← Int.pow_add]; congr 1; omega
      exact cong_trans (h2 ▸ h1) (cong_symm ha_cong_gk)
    exact (cong_nat_iff hp_pos (x * x) a).mp hsq
  · rintro ⟨_, x, _, hx_eq⟩
    have hx_nd : ¬ ((p : Int) ∣ (x : Int)) := by
      intro hd
      have h0 : x % p = 0 := Nat.mod_eq_zero_of_dvd ((dvd_int_ofNat_iff p x).mp hd)
      have : (x * x) % p = 0 := by rw [Nat.mul_mod, h0]; simp
      omega
    have hx_cong : (a : Int) ≡ (x : Int) ^ 2 [MOD p] := by
      have : ((x * x : Nat) : Int) ≡ (a : Int) [MOD p] :=
        (cong_nat_iff hp_pos (x * x) a).mpr hx_eq
      rw [Int.natCast_mul] at this
      simpa [Int.pow_succ] using cong_symm this
    have h1 := cong_pow hx_cong ((p - 1) / 2)
    rw [← Int.pow_mul, h2m] at h1
    exact cong_trans h1 (fermat_little hp hx_nd)

/-- Second supplement of quadratic reciprocity. -/
theorem two_legendre_mod8 {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) :
    ((2 : Int) ^ ((p - 1) / 2)) ≡ (-1 : Int) ^ (((p - 1) / 2) - ((p - 1) / 4)) [MOD p] := by
  have hp3 : p ≥ 3 := by have := hp.1; omega
  have h2nd : ¬ (p ∣ 2) := by
    rintro ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k' =>
      have : p * (k' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos k')
      omega
  have hg := gauss_lemma hp hodd h2nd
  have hcnt : gaussNegCount p 2 = (p - 1) / 2 - (p - 1) / 4 := by
    unfold gaussNegCount
    have hfilt : (halfRange p).filter (fun x => decide ((2 * x) % p > (p - 1) / 2)) =
                 (halfRange p).filter (fun x => decide (x > (p - 1) / 4)) := by
      apply List.filter_congr
      intro x hx
      rw [mem_halfRange] at hx
      rw [Nat.mod_eq_of_lt (by omega)]
      simp only [decide_eq_decide]
      omega
    rw [hfilt]
    have hpart : ∀ n k, k ≤ n →
        (((List.range n).map (· + 1)).filter (fun x => decide (x > k))).length = n - k := by
      intro n
      induction n with
      | zero => intro k _; simp
      | succ m ih =>
        intro k hk
        rw [List.range_succ, List.map_append, List.filter_append, List.length_append]
        simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil]
        by_cases hkm : k ≤ m
        · have hgt : decide (m + 1 > k) = true := decide_eq_true (by omega)
          rw [hgt, ih k hkm]; simp; omega
        · have hkeq : k = m + 1 := by omega
          subst hkeq
          have hgt : decide (m + 1 > m + 1) = false := decide_eq_false (by omega)
          rw [hgt]
          have h0 : ((List.range m).map (· + 1)).filter (fun x => decide (x > m + 1)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx
            rw [mem_range_map_succ] at hx
            simp only [decide_eq_true_eq]; omega
          simp [h0]
    exact hpart ((p - 1) / 2) ((p - 1) / 4) (by omega)
  rw [hcnt] at hg
  exact hg

theorem two_legendre_mod8_eq1 {p : Nat} (hp : IsPrime p) (hp8 : p % 8 = 1) :
    ((2 : Int) ^ ((p - 1) / 2)) ≡ 1 [MOD p] := by
  have h := two_legendre_mod8 hp (by omega)
  have h1 : (-1 : Int) ^ (((p - 1) / 2) - ((p - 1) / 4)) = 1 := by
    rw [show ((p - 1) / 2) - ((p - 1) / 4) = 2 * ((((p - 1) / 2) - ((p - 1) / 4)) / 2) by omega,
        neg_one_pow_two_mul]
  rw [h1] at h; exact h

theorem two_legendre_mod8_eq5 {p : Nat} (hp : IsPrime p) (hp8 : p % 8 = 5) :
    ((2 : Int) ^ ((p - 1) / 2)) ≡ -1 [MOD p] := by
  have h := two_legendre_mod8 hp (by omega)
  have h1 : (-1 : Int) ^ (((p - 1) / 2) - ((p - 1) / 4)) = -1 := by
    rw [show ((p - 1) / 2) - ((p - 1) / 4) = 2 * ((((p - 1) / 2) - ((p - 1) / 4)) / 2) + 1 by omega,
        neg_one_pow_two_mul_add_one]
  rw [h1] at h; exact h

end A309012
