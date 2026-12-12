import Std
namespace PentagonRadix

def encode (b : Int) : List Int → Int
  | [] => 0
  | x :: xs => x + b * encode b xs

def Bounded (k : Int) (xs : List Int) : Prop :=
  ∀ x ∈ xs, -k ≤ x ∧ x ≤ k

theorem smallMultiple (b z : Int) (hb : 0 < b) (hz : -b < z ∧ z < b)
    (hd : b ∣ z) : z = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  omega

theorem encode_injective_of_bounded {b k : Int} (hb : 0 < b) (hgap : 2*k < b)
    {xs ys : List Int} (hx : Bounded k xs) (hy : Bounded k ys)
    (hlen : xs.length = ys.length) (heq : encode b xs = encode b ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hx0 := hx x (by simp)
      have hy0 := hy y (by simp)
      have hxy : x - y = 0 := by
        apply smallMultiple b (x-y) hb
        · omega
        · refine ⟨encode b ys - encode b xs, ?_⟩
          rw [Int.mul_sub]
          simp only [encode] at heq
          omega
      have hhead : x = y := by omega
      subst y
      have htail : encode b xs = encode b ys := by
        apply Int.eq_of_mul_eq_mul_left (by omega : b ≠ 0)
        simp only [encode] at heq
        omega
      simp only [List.cons.injEq, true_and]
      exact ih (fun a ha => hx a (by simp [ha]))
        (fun a ha => hy a (by simp [ha])) (by simpa using hlen) htail

theorem encode_zeros (b : Int) (n : Nat) : encode b (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, encode, ih]

theorem encode_eq_zero_iff {b k : Int} (hb : 0 < b) (hk : 0 ≤ k)
    (hgap : 2*k < b) {xs : List Int} (hx : Bounded k xs) :
    encode b xs = 0 ↔ xs = List.replicate xs.length 0 := by
  constructor
  · intro heq
    apply encode_injective_of_bounded hb hgap hx (ys := List.replicate xs.length 0)
    · intro a ha
      have hza : a = 0 := List.eq_of_mem_replicate ha
      subst a
      omega
    · simp
    · simpa [encode_zeros] using heq
  · intro heq
    rw [heq, encode_zeros]

theorem encode_zip_add (b : Int) (xs ys : List Int)
    (hlen : xs.length = ys.length) :
    encode b (xs.zipWith (·+·) ys) = encode b xs + encode b ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.zipWith_cons_cons, encode, ih ys (by simpa using hlen), Int.mul_add]
      omega

theorem bounded_zip_add {k l : Int} {xs ys : List Int}
    (hx : Bounded k xs) (hy : Bounded l ys) :
    Bounded (k+l) (xs.zipWith (·+·) ys) := by
  induction xs generalizing ys with
  | nil => intro a ha; simp at ha
  | cons x xs ih =>
    cases ys with
    | nil => intro a ha; simp at ha
    | cons y ys =>
      intro a ha
      simp only [List.zipWith_cons_cons, List.mem_cons] at ha
      rcases ha with h | h
      · subst a
        have hx0 := hx x (by simp)
        have hy0 := hy y (by simp)
        omega
      · exact ih (fun t ht => hx t (by simp [ht])) (fun t ht => hy t (by simp [ht])) a h

def vectorSum (n : Nat) (rows : List (List Int)) : List Int :=
  rows.foldr (List.zipWith (·+·)) (List.replicate n 0)

theorem vectorSum_length (n : Nat) {rows : List (List Int)}
    (hlen : ∀ row ∈ rows, row.length = n) :
    (vectorSum n rows).length = n := by
  induction rows with
  | nil => simp [vectorSum]
  | cons row rows ih =>
    have h0 := hlen row (by simp)
    have hr := ih (fun r h => hlen r (by simp [h]))
    change (List.zipWith (·+·) row (vectorSum n rows)).length = n
    simp [h0, hr]

theorem encode_sum (b : Int) (n : Nat) {rows : List (List Int)}
    (hlen : ∀ row ∈ rows, row.length = n) :
    encode b (vectorSum n rows) = (rows.map (encode b)).sum := by
  induction rows with
  | nil => simp [vectorSum, encode_zeros]
  | cons row rows ih =>
    have h0 := hlen row (by simp)
    have hrest : ∀ r ∈ rows, List.length r = n := fun r hr => hlen r (by simp [hr])
    have hr := vectorSum_length n hrest
    change encode b (List.zipWith (·+·) row (vectorSum n rows)) =
      encode b row + (rows.map (encode b)).sum
    rw [encode_zip_add b row (vectorSum n rows) (h0.trans hr.symm), ih hrest]

theorem vectorSum_bound (n : Nat) (k : Int) {rows : List (List Int)}
    (hbound : ∀ row ∈ rows, Bounded k row) :
    Bounded (k * (rows.length : Int)) (vectorSum n rows) := by
  induction rows with
  | nil =>
    intro b hb
    have hz : b = 0 := List.eq_of_mem_replicate hb
    simp [hz]
  | cons row rows ih =>
    have h0 := hbound row (by simp)
    have ht := ih (fun r hr => hbound r (by simp [hr]))
    have h := bounded_zip_add h0 ht
    have hcoef : k * ((row :: rows).length : Int) = k + k * (rows.length : Int) := by
      simp only [List.length_cons, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
      omega
    rw [hcoef]
    exact h

theorem encode_sum_zero_iff (b k : Int) (n : Nat) (rows : List (List Int))
    (hb : 0 < b) (hk : 0 ≤ k) (hgap : 2*(k*(rows.length : Int)) < b)
    (hlen : ∀ row ∈ rows, row.length = n) (hbound : ∀ row ∈ rows, Bounded k row) :
    (rows.map (encode b)).sum = 0 ↔ vectorSum n rows = List.replicate n 0 := by
  rw [← encode_sum b n hlen]
  have hnon := Int.mul_nonneg hk (Int.natCast_nonneg rows.length)
  rw [encode_eq_zero_iff hb hnon hgap (vectorSum_bound n k hbound), vectorSum_length n hlen]

def step20 (r : List Int) : List Int :=
  let phi : List Int := [1,0,-1,0,1,0,-1,0]
  (0 :: r.take 7).zipWith (fun a b => a - r.getLast! * b) phi
def basis20 : List Int := [1,0,0,0,0,0,0,0]
def powers20 : List (List Int) :=
  (List.range 20).map fun i => Nat.rec basis20 (fun _ r => step20 r) i

theorem powers20_bounded :
    ∀ i : Fin 20,
      let row := powers20[i.val]!
      row.length = 8 ∧ ∀ j : Fin 8, -1 ≤ row[j.val]! ∧ row[j.val]! ≤ 1 := by
  decide

theorem checked_encode_20 (rows : List (List Int)) (hn : rows.length ≤ 10)
    (hlen : ∀ row ∈ rows, row.length = 8) (hb : ∀ row ∈ rows, Bounded 1 row) :
    (rows.map (encode 128)).sum = 0 ↔ vectorSum 8 rows = List.replicate 8 0 := by
  apply encode_sum_zero_iff 128 1 8 rows (by decide) (by decide)
  · omega
  · exact hlen
  · exact hb

end PentagonRadix
