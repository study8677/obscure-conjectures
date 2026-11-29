/-
  A309012/PolyRing.lean
  =====================
  Standalone integer polynomial ring `ℤ[X]` (coefficient lists), monic Euclidean
  division, Gauss's Lemma, Eisenstein irreducibility and primality of the
  `p`-th cyclotomic polynomial `Φ_p(X) = 1 + X + ... + X^(p-1)`, and the
  `T^N`-cancellation lemma modulo `Ψ_p(T) = Φ_p(1 - T)`.
-/
import A309012.Basic

namespace A309012

/-! ### Section 1: Polynomial Ring `ℤ[X]` via Coefficient Access -/

/-- `k`-th coefficient of a polynomial `P : List Int` (0 beyond end of list). -/
def coeff (P : List Int) (k : Nat) : Int :=
  P.getD k 0

@[simp] theorem coeff_nil (k : Nat) : coeff [] k = 0 := rfl

@[simp] theorem coeff_cons_zero (a : Int) (ps : List Int) : coeff (a :: ps) 0 = a := rfl

@[simp] theorem coeff_cons_succ (a : Int) (ps : List Int) (k : Nat) :
    coeff (a :: ps) (k + 1) = coeff ps k := rfl

theorem coeff_eq_zero_of_ge {P : List Int} {k : Nat} (h : P.length ≤ k) : coeff P k = 0 := by
  induction P generalizing k with
  | nil => rfl
  | cons a ps ih =>
    cases k with
    | zero => simp at h
    | succ k' => exact ih (by simp at h; omega)

/-- Extensional equality of polynomials (ignoring trailing zeros). -/
def PolyEq (P Q : List Int) : Prop :=
  ∀ k : Nat, coeff P k = coeff Q k

theorem polyEq_refl (P : List Int) : PolyEq P P := fun _ => rfl

theorem polyEq_symm {P Q : List Int} (h : PolyEq P Q) : PolyEq Q P := fun k => (h k).symm

theorem polyEq_trans {P Q R : List Int} (h1 : PolyEq P Q) (h2 : PolyEq Q R) : PolyEq P R :=
  fun k => (h1 k).trans (h2 k)

/-- Zero polynomial predicate. -/
def PolyZero (P : List Int) : Prop :=
  ∀ k : Nat, coeff P k = 0

/-- Polynomial negation, subtraction, multiplication, power, monomial, and list product. -/
def polyNeg (P : List Int) : List Int :=
  polyScaleInt (-1) P

def polySub (P Q : List Int) : List Int :=
  polyAddInt P (polyNeg Q)

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: ps, Q => polyAddInt (polyScaleInt a Q) (0 :: polyMul ps Q)

def polyPow (P : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => polyMul (polyPow P n) P

def polyListProd : List (List Int) → List Int
  | [] => [1]
  | P :: Ps => polyMul P (polyListProd Ps)

def polyMonomial (c : Int) (n : Nat) : List Int :=
  List.replicate n 0 ++ [c]

theorem coeff_add (P Q : List Int) (k : Nat) :
    coeff (polyAddInt P Q) k = coeff P k + coeff Q k := by
  induction P generalizing Q k with
  | nil => simp [polyAddInt]
  | cons a ps ih =>
    cases Q with
    | nil => simp [polyAddInt]
    | cons b qs =>
      cases k with
      | zero => rfl
      | succ k' => exact ih qs k'

theorem coeff_scale (c : Int) (P : List Int) (k : Nat) :
    coeff (polyScaleInt c P) k = c * coeff P k := by
  induction P generalizing k with
  | nil => simp [polyScaleInt]
  | cons a ps ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

theorem coeff_neg (P : List Int) (k : Nat) : coeff (polyNeg P) k = -coeff P k := by
  unfold polyNeg; rw [coeff_scale]; omega

theorem coeff_sub (P Q : List Int) (k : Nat) :
    coeff (polySub P Q) k = coeff P k - coeff Q k := by
  unfold polySub; rw [coeff_add, coeff_neg]; omega

theorem coeff_monomial (c : Int) (n k : Nat) :
    coeff (polyMonomial c n) k = if k = n then c else 0 := by
  induction n generalizing k with
  | zero =>
    unfold polyMonomial
    cases k with
    | zero => simp
    | succ k' => simp
  | succ m ih =>
    unfold polyMonomial at ih ⊢
    cases k with
    | zero => simp [List.replicate]
    | succ k' =>
      simp only [List.replicate, List.cons_append, coeff_cons_succ]
      rw [ih k']
      by_cases h : k' = m
      · subst h; simp
      · simp [h]

/-- Exact convolution formula for coefficients of `polyMul`. -/
theorem coeff_mul (P Q : List Int) (k : Nat) :
    coeff (polyMul P Q) k =
      listSumInt ((List.range (k + 1)).map (fun i => coeff P i * coeff Q (k - i))) := by
  induction P generalizing k with
  | nil =>
    simp only [polyMul, coeff_nil]
    have h0 : ∀ (L : List Nat), listSumInt (L.map (fun _ => (0 : Int))) = 0 := by
      intro L
      induction L with
      | nil => rfl
      | cons _ xs ihL => simp [ihL]
    have h1 : (List.range (k + 1)).map (fun i => (0 : Int) * coeff Q (k - i)) =
        (List.range (k + 1)).map (fun _ => (0 : Int)) := by
      apply List.map_congr_left; intro _ _; exact Int.zero_mul _
    rw [h1, h0]
  | cons a ps ih =>
    simp only [polyMul, coeff_add, coeff_scale]
    cases k with
    | zero => simp [List.range_succ]
    | succ k' =>
      rw [coeff_cons_succ, ih k']
      have hr : List.range (k' + 2) = 0 :: (List.range (k' + 1)).map (· + 1) := List.range_succ_eq_map
      rw [hr, List.map_cons, listSumInt_cons, List.map_map]
      simp only [coeff_cons_zero, Nat.sub_zero]
      congr 1
      apply congrArg listSumInt
      apply List.map_congr_left
      intro i _; simp [Function.comp]

theorem polyMul_comm (P Q : List Int) : PolyEq (polyMul P Q) (polyMul Q P) := by
  intro k
  rw [coeff_mul, coeff_mul]
  have hperm : ((List.range (k + 1)).map (fun i => k - i)).Perm (List.range (k + 1)) := by
    apply perm_of_nodup_mem_iff
    · apply nodup_map_of_injOn List.nodup_range
      intro a ha b hb heq
      rw [List.mem_range] at ha hb; omega
    · exact List.nodup_range
    · intro x
      rw [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; rw [List.mem_range] at hi; omega
      · intro hx; exact ⟨k - x, List.mem_range.mpr (by omega), by omega⟩
  have h1 := listSumInt_perm (hperm.map (fun i => coeff Q i * coeff P (k - i)))
  rw [List.map_map] at h1
  rw [← h1]
  apply congrArg listSumInt
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  simp only [Function.comp, show k - (k - i) = i by omega, Int.mul_comm]

theorem polyAdd_comm (P Q : List Int) : PolyEq (polyAddInt P Q) (polyAddInt Q P) := by
  intro k; rw [coeff_add, coeff_add, Int.add_comm]

theorem polyAdd_assoc (P Q R : List Int) :
    PolyEq (polyAddInt (polyAddInt P Q) R) (polyAddInt P (polyAddInt Q R)) := by
  intro k; simp only [coeff_add]; omega

theorem polyAdd_congr {P1 P2 Q1 Q2 : List Int} (hP : PolyEq P1 P2) (hQ : PolyEq Q1 Q2) :
    PolyEq (polyAddInt P1 Q1) (polyAddInt P2 Q2) := by
  intro k; rw [coeff_add, coeff_add, hP k, hQ k]

theorem polySub_congr {P1 P2 Q1 Q2 : List Int} (hP : PolyEq P1 P2) (hQ : PolyEq Q1 Q2) :
    PolyEq (polySub P1 Q1) (polySub P2 Q2) := by
  intro k; rw [coeff_sub, coeff_sub, hP k, hQ k]

theorem polyScale_congr {P1 P2 : List Int} (c : Int) (hP : PolyEq P1 P2) :
    PolyEq (polyScaleInt c P1) (polyScaleInt c P2) := by
  intro k; rw [coeff_scale, coeff_scale, hP k]

theorem polyMul_congr {P1 P2 Q1 Q2 : List Int} (hP : PolyEq P1 P2) (hQ : PolyEq Q1 Q2) :
    PolyEq (polyMul P1 Q1) (polyMul P2 Q2) := by
  intro k; rw [coeff_mul, coeff_mul]
  apply congrArg listSumInt
  apply List.map_congr_left
  intro i _; rw [hP i, hQ (k - i)]

theorem polyMul_add_left (P Q R : List Int) :
    PolyEq (polyMul P (polyAddInt Q R)) (polyAddInt (polyMul P Q) (polyMul P R)) := by
  intro k
  rw [coeff_add, coeff_mul, coeff_mul, coeff_mul, ← listSumInt_map_add]
  apply congrArg listSumInt
  apply List.map_congr_left
  intro i _; rw [coeff_add, Int.mul_add]

theorem polyMul_add_right (P Q R : List Int) :
    PolyEq (polyMul (polyAddInt P Q) R) (polyAddInt (polyMul P R) (polyMul Q R)) :=
  polyEq_trans (polyMul_comm _ _)
    (polyEq_trans (polyMul_add_left R P Q) (polyAdd_congr (polyMul_comm R P) (polyMul_comm R Q)))

theorem polyMul_sub_left (P Q R : List Int) :
    PolyEq (polyMul P (polySub Q R)) (polySub (polyMul P Q) (polyMul P R)) := by
  intro k
  rw [coeff_sub, coeff_mul, coeff_mul, coeff_mul]
  have hsub : ∀ (L : List Nat) (f g : Nat → Int),
      listSumInt (L.map (fun i => f i - g i)) = listSumInt (L.map f) - listSumInt (L.map g) := by
    intro L f g
    induction L with
    | nil => simp
    | cons x xs ih => simp [ih]; omega
  rw [← hsub]
  apply congrArg listSumInt
  apply List.map_congr_left
  intro i _; rw [coeff_sub, Int.mul_sub]

theorem polyMul_sub_right (P Q R : List Int) :
    PolyEq (polyMul (polySub P Q) R) (polySub (polyMul P R) (polyMul Q R)) :=
  polyEq_trans (polyMul_comm _ _)
    (polyEq_trans (polyMul_sub_left R P Q) (polySub_congr (polyMul_comm R P) (polyMul_comm R Q)))

theorem polyMul_scale_left (c : Int) (P Q : List Int) :
    PolyEq (polyMul (polyScaleInt c P) Q) (polyScaleInt c (polyMul P Q)) := by
  intro k
  rw [coeff_scale, coeff_mul, coeff_mul]
  have hsc : ∀ (L : List Nat) (f : Nat → Int),
      listSumInt (L.map (fun i => c * f i)) = c * listSumInt (L.map f) := by
    intro L f
    induction L with
    | nil => simp
    | cons x xs ih => simp [ih, Int.mul_add]
  rw [← hsc]
  apply congrArg listSumInt
  apply List.map_congr_left
  intro i _; rw [coeff_scale, Int.mul_assoc]

theorem polyMul_scale_right (c : Int) (P Q : List Int) :
    PolyEq (polyMul P (polyScaleInt c Q)) (polyScaleInt c (polyMul P Q)) :=
  polyEq_trans (polyMul_comm _ _)
    (polyEq_trans (polyMul_scale_left c Q P) (polyScale_congr c (polyMul_comm Q P)))

theorem polyMul_one_left (P : List Int) : PolyEq (polyMul [1] P) P := by
  intro k; simp only [polyMul, coeff_add, coeff_scale]
  cases k with
  | zero => simp
  | succ k' => simp

theorem polyMul_one_right (P : List Int) : PolyEq (polyMul P [1]) P :=
  polyEq_trans (polyMul_comm P [1]) (polyMul_one_left P)

theorem polyMul_zero_left (P : List Int) : PolyEq (polyMul [] P) [] := fun _ => rfl

theorem polyMul_zero_right (P : List Int) : PolyEq (polyMul P []) [] :=
  polyEq_trans (polyMul_comm P []) (polyMul_zero_left P)

theorem polyMul_cons_zero (P Q : List Int) : PolyEq (polyMul (0 :: P) Q) (0 :: polyMul P Q) := by
  intro k
  simp only [polyMul, coeff_add, coeff_scale, Int.zero_mul, Int.zero_add]

theorem polyMul_assoc (P Q R : List Int) :
    PolyEq (polyMul (polyMul P Q) R) (polyMul P (polyMul Q R)) := by
  induction P with
  | nil => exact polyEq_refl []
  | cons a ps ih =>
    simp only [polyMul]
    have h1 := polyMul_add_right (polyScaleInt a Q) (0 :: polyMul ps Q) R
    have h2 : PolyEq (polyAddInt (polyMul (polyScaleInt a Q) R) (polyMul (0 :: polyMul ps Q) R))
        (polyAddInt (polyScaleInt a (polyMul Q R)) (0 :: polyMul ps (polyMul Q R))) :=
      polyAdd_congr (polyMul_scale_left a Q R)
        (polyEq_trans (polyMul_cons_zero (polyMul ps Q) R)
          (show PolyEq (0 :: polyMul (polyMul ps Q) R) (0 :: polyMul ps (polyMul Q R)) from fun k => by
            cases k with | zero => rfl | succ k' => exact ih k'))
    exact polyEq_trans h1 h2

theorem polyPow_congr {P Q : List Int} (h : PolyEq P Q) (n : Nat) :
    PolyEq (polyPow P n) (polyPow Q n) := by
  induction n with
  | zero => exact polyEq_refl [1]
  | succ k ih => exact polyMul_congr ih h

theorem polyPow_add (P : List Int) (m n : Nat) :
    PolyEq (polyPow P (m + n)) (polyMul (polyPow P m) (polyPow P n)) := by
  induction n with
  | zero => exact polyEq_symm (polyMul_one_right _)
  | succ k ih =>
    rw [show m + (k + 1) = (m + k) + 1 by omega]
    simp only [polyPow]
    exact polyEq_trans (polyMul_congr ih (polyEq_refl P)) (polyMul_assoc _ _ _)

/-- Multiplication by a monomial shifts and scales coefficients. -/
theorem coeff_mul_monomial (M : List Int) (c : Int) (m j : Nat) :
    coeff (polyMul M (polyMonomial c m)) j = if j ≥ m then coeff M (j - m) * c else 0 := by
  rw [polyMul_comm M (polyMonomial c m) j]
  induction m generalizing j with
  | zero =>
    unfold polyMonomial
    simp only [List.replicate, List.nil_append, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    simp only [polyMul, coeff_add, coeff_scale]
    cases j with
    | zero => simp [Int.mul_comm]
    | succ j' => simp [Int.mul_comm]
  | succ m' ih =>
    have hm : polyMonomial c (m' + 1) = 0 :: polyMonomial c m' := rfl
    rw [hm, polyMul_cons_zero]
    cases j with
    | zero => simp
    | succ j' =>
      simp only [coeff_cons_succ, ih j']
      by_cases h : j' ≥ m'
      · have h1 : j' + 1 ≥ m' + 1 := by omega
        have hsub : j' + 1 - (m' + 1) = j' - m' := by omega
        simp [h, h1, hsub]
      · have h1 : ¬ (j' + 1 ≥ m' + 1) := by omega
        simp [h, h1]

theorem polyMonomial_mul (c1 c2 : Int) (n1 n2 : Nat) :
    PolyEq (polyMul (polyMonomial c1 n1) (polyMonomial c2 n2)) (polyMonomial (c1 * c2) (n1 + n2)) := by
  intro k
  rw [coeff_mul_monomial, coeff_monomial, coeff_monomial]
  by_cases hk : k = n1 + n2
  · simp [hk]
  · by_cases hge : k ≥ n2
    · have hne : k - n2 ≠ n1 := by omega
      simp [hk, hge, hne]
    · simp [hk, hge]

theorem polyPow_monomial_one (n : Nat) :
    PolyEq (polyPow [0, 1] n) (polyMonomial 1 n) := by
  induction n with
  | zero => intro k; cases k <;> simp [polyPow, polyMonomial]
  | succ k ih =>
    simp only [polyPow]
    have h1 : PolyEq [0, 1] (polyMonomial 1 1) := fun _ => rfl
    have h2 := polyMul_congr ih h1
    have h3 := polyMonomial_mul 1 1 k 1
    simpa [Int.one_mul] using polyEq_trans h2 h3

/-! ### Section 2: Evaluation Homomorphisms -/

theorem polyEvalInt_congr {P Q : List Int} (h : PolyEq P Q) (x : Int) :
    polyEvalInt P x = polyEvalInt Q x := by
  have hgen : ∀ (n : Nat) (A B : List Int), A.length ≤ n → B.length ≤ n → PolyEq A B →
      polyEvalInt A x = polyEvalInt B x := by
    intro n
    induction n with
    | zero =>
      intro A B hA hB _
      cases A with
      | nil => cases B with | nil => rfl | cons _ _ => simp at hB
      | cons _ _ => simp at hA
    | succ k ih =>
      intro A B hA hB hab
      cases A with
      | nil =>
        cases B with
        | nil => rfl
        | cons b bs =>
          have hb0 : b = 0 := (hab 0).symm
          have hbs : PolyEq [] bs := fun j => hab (j + 1)
          simp only [polyEvalInt, hb0, Int.zero_add, ← ih [] bs (by simp) (by simp at hB; omega) hbs,
                     Int.mul_zero]
      | cons a as =>
        cases B with
        | nil =>
          have ha0 : a = 0 := hab 0
          have has : PolyEq as [] := fun j => hab (j + 1)
          simp only [polyEvalInt, ha0, Int.zero_add, ih as [] (by simp at hA; omega) (by simp) has,
                     Int.mul_zero]
        | cons b bs =>
          have h0 : a = b := hab 0
          have hs : PolyEq as bs := fun j => hab (j + 1)
          simp only [polyEvalInt, h0, ih as bs (by simp at hA; omega) (by simp at hB; omega) hs]
  exact hgen (max P.length Q.length) P Q (Nat.le_max_left _ _) (Nat.le_max_right _ _) h

theorem polyEvalInt_neg (P : List Int) (x : Int) :
    polyEvalInt (polyNeg P) x = -polyEvalInt P x := by
  unfold polyNeg; rw [polyEvalInt_scale]; omega

theorem polyEvalInt_sub (P Q : List Int) (x : Int) :
    polyEvalInt (polySub P Q) x = polyEvalInt P x - polyEvalInt Q x := by
  unfold polySub; rw [polyEvalInt_add, polyEvalInt_neg]; omega

theorem polyEvalInt_mul (P Q : List Int) (x : Int) :
    polyEvalInt (polyMul P Q) x = polyEvalInt P x * polyEvalInt Q x := by
  induction P with
  | nil => simp [polyMul, polyEvalInt]
  | cons a ps ih =>
    simp only [polyMul, polyEvalInt_add, polyEvalInt_scale, polyEvalInt, ih, Int.zero_add, Int.add_mul]
    rw [Int.mul_assoc]

theorem polyEvalInt_pow (P : List Int) (n : Nat) (x : Int) :
    polyEvalInt (polyPow P n) x = (polyEvalInt P x) ^ n := by
  induction n with
  | zero => simp [polyPow, polyEvalInt]
  | succ k ih => simp [polyPow, polyEvalInt_mul, ih, Int.pow_succ]

theorem polyEvalInt_listProd (Ps : List (List Int)) (x : Int) :
    polyEvalInt (polyListProd Ps) x = listProdInt (Ps.map (fun P => polyEvalInt P x)) := by
  induction Ps with
  | nil => simp [polyListProd, polyEvalInt]
  | cons P Ps ih => simp [polyListProd, polyEvalInt_mul, ih]

theorem polyEvalInt_monomial (c : Int) (n : Nat) (x : Int) :
    polyEvalInt (polyMonomial c n) x = c * x ^ n := by
  induction n with
  | zero => simp [polyMonomial, polyEvalInt]
  | succ k ih =>
    unfold polyMonomial at ih ⊢
    simp only [List.replicate, List.cons_append, polyEvalInt, Int.zero_add, ih, Int.pow_succ]
    rw [← Int.mul_assoc, Int.mul_comm x c, Int.mul_assoc, Int.mul_comm x (x ^ k)]

/-! ### Section 3: Degree, Trimming, Leading Coefficient, and Divisibility -/

/-- Strip trailing zeros from a polynomial. -/
def polyTrim : List Int → List Int
  | [] => []
  | a :: ps =>
    let ts := polyTrim ps
    if ts = [] ∧ a = 0 then [] else a :: ts

theorem polyTrim_eq (P : List Int) : PolyEq (polyTrim P) P := by
  induction P with
  | nil => exact polyEq_refl []
  | cons a ps ih =>
    simp only [polyTrim]
    split
    · rename_i h
      intro k
      cases k with
      | zero => exact h.2.symm
      | succ k' =>
        have h1 := ih k'
        rw [h.1] at h1; exact h1
    · intro k
      cases k with
      | zero => rfl
      | succ k' => exact ih k'

theorem polyTrim_length_le (P : List Int) : (polyTrim P).length ≤ P.length := by
  induction P with
  | nil => simp [polyTrim]
  | cons a ps ih =>
    simp only [polyTrim]
    split <;> simp <;> omega

theorem polyTrim_getLast_ne_zero (P : List Int) (h : polyTrim P ≠ []) :
    (polyTrim P).getLast h ≠ 0 := by
  induction P with
  | nil => exact absurd rfl h
  | cons a ps ih =>
    simp only [polyTrim] at h ⊢
    split at h
    · exact absurd rfl h
    · rename_i hnot
      simp only [hnot, ↓reduceIte]
      have hgl : ∀ (L : List Int) (hL : a :: L ≠ []),
          (a :: L).getLast hL = if h0 : L = [] then a else L.getLast h0 := by
        intro L; cases L with
        | nil => intro _; simp
        | cons b bs => intro _; simp
      rw [hgl (polyTrim ps)]
      split
      · rename_i hts; intro ha0; exact hnot ⟨hts, ha0⟩
      · rename_i hts; exact ih hts

theorem polyTrim_eq_nil_iff (P : List Int) : polyTrim P = [] ↔ PolyZero P := by
  constructor
  · intro h k
    rw [← polyTrim_eq P k, h]; rfl
  · intro hz
    by_cases h : polyTrim P = []
    · exact h
    · exfalso
      have hne := polyTrim_getLast_ne_zero P h
      have hlast_eq : (polyTrim P).getLast h = coeff (polyTrim P) ((polyTrim P).length - 1) := by
        have hgen : ∀ (L : List Int) (hL : L ≠ []), L.getLast hL = coeff L (L.length - 1) := by
          intro L hL
          induction L with
          | nil => exact absurd rfl hL
          | cons a rest ihL =>
            cases rest with
            | nil => rfl
            | cons b rest' =>
              simp only [List.getLast_cons (show b :: rest' ≠ [] by simp), List.length_cons, Nat.add_sub_cancel]
              exact ihL (by simp)
        exact hgen (polyTrim P) h
      rw [hlast_eq, polyTrim_eq P] at hne
      exact hne (hz _)

/-- Degree of a polynomial (0 for zero/constant polynomials). -/
def polyDeg (P : List Int) : Nat :=
  (polyTrim P).length - 1

/-- Leading coefficient of `P`. -/
def polyLead (P : List Int) : Int :=
  coeff P (polyDeg P)

theorem coeff_eq_zero_of_gt_deg {P : List Int} {k : Nat} (hk : k > polyDeg P) : coeff P k = 0 := by
  rw [← polyTrim_eq P k]
  apply coeff_eq_zero_of_ge
  unfold polyDeg at hk
  cases h : polyTrim P with
  | nil => simp
  | cons _ _ => simp [h] at hk ⊢; omega

theorem polyLead_ne_zero {P : List Int} (hnz : ¬ PolyZero P) : polyLead P ≠ 0 := by
  have hne : polyTrim P ≠ [] := fun h => hnz ((polyTrim_eq_nil_iff P).mp h)
  have hlast := polyTrim_getLast_ne_zero P hne
  have hgen : ∀ (L : List Int) (hL : L ≠ []), L.getLast hL = coeff L (L.length - 1) := by
    intro L hL
    induction L with
    | nil => exact absurd rfl hL
    | cons a rest ihL =>
      cases rest with
      | nil => rfl
      | cons b rest' =>
        simp only [List.getLast_cons (show b :: rest' ≠ [] by simp), List.length_cons, Nat.add_sub_cancel]
        exact ihL (by simp)
  unfold polyLead polyDeg
  rw [← polyTrim_eq P, ← hgen (polyTrim P) hne]
  exact hlast

theorem polyDeg_eq_of_coeff {P : List Int} {d : Nat}
    (hd : coeff P d ≠ 0) (hgt : ∀ k, k > d → coeff P k = 0) :
    ¬ PolyZero P ∧ polyDeg P = d ∧ polyLead P = coeff P d := by
  have hnz : ¬ PolyZero P := fun h => hd (h d)
  have hle1 : d ≤ polyDeg P := by
    by_cases h : d ≤ polyDeg P
    · exact h
    · exfalso; exact hd (coeff_eq_zero_of_gt_deg (by omega))
  have hle2 : polyDeg P ≤ d := by
    by_cases h : polyDeg P ≤ d
    · exact h
    · exfalso; exact polyLead_ne_zero hnz (hgt (polyDeg P) (by omega))
  have hdeq : polyDeg P = d := by omega
  exact ⟨hnz, hdeq, by unfold polyLead; rw [hdeq]⟩

theorem polyDeg_congr {P Q : List Int} (h : PolyEq P Q) :
    (PolyZero P ↔ PolyZero Q) ∧ polyDeg P = polyDeg Q ∧ polyLead P = polyLead Q := by
  have hz : PolyZero P ↔ PolyZero Q := ⟨fun hp k => (h k).symm.trans (hp k), fun hq k => (h k).trans (hq k)⟩
  by_cases hp : PolyZero P
  · have hq : PolyZero Q := hz.mp hp
    have htP : polyTrim P = [] := (polyTrim_eq_nil_iff P).mpr hp
    have htQ : polyTrim Q = [] := (polyTrim_eq_nil_iff Q).mpr hq
    exact ⟨hz, by unfold polyDeg; rw [htP, htQ], by unfold polyLead; rw [hp, hq]⟩
  · have hq : ¬ PolyZero Q := fun h' => hp (hz.mpr h')
    have hP := polyDeg_eq_of_coeff (P := Q) (d := polyDeg P)
      (by rw [← h]; exact polyLead_ne_zero hp)
      (fun k hk => by rw [← h]; exact coeff_eq_zero_of_gt_deg hk)
    exact ⟨hz, hP.2.1.symm, by unfold polyLead; rw [hP.2.1, h]⟩

theorem polyDeg_mul {A B : List Int} (hA : ¬ PolyZero A) (hB : ¬ PolyZero B) :
    ¬ PolyZero (polyMul A B) ∧
    polyDeg (polyMul A B) = polyDeg A + polyDeg B ∧
    polyLead (polyMul A B) = polyLead A * polyLead B := by
  let dA := polyDeg A
  let dB := polyDeg B
  have hlead_mul : coeff (polyMul A B) (dA + dB) = polyLead A * polyLead B := by
    rw [coeff_mul]
    have hsum : ∀ (L : List Nat), L.Nodup →
        listSumInt (L.map (fun i => coeff A i * coeff B (dA + dB - i))) =
        if dA ∈ L then coeff A dA * coeff B dB else 0 := by
      intro L hnd
      induction L with
      | nil => simp
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, listSumInt_cons, ih hnd.2]
        by_cases hx : x = dA
        · subst hx
          simp only [hnd.1, ↓reduceIte, Int.add_zero, List.mem_cons, true_or, Nat.add_sub_cancel_left]
        · have hterm : coeff A x * coeff B (dA + dB - x) = 0 := by
            by_cases hgt : x > dA
            · rw [coeff_eq_zero_of_gt_deg hgt, Int.zero_mul]
            · rw [coeff_eq_zero_of_gt_deg (P := B) (by omega), Int.mul_zero]
          rw [hterm, Int.zero_add]
          simp [Ne.symm hx]
    rw [hsum (List.range (dA + dB + 1)) List.nodup_range]
    have hin : dA ∈ List.range (dA + dB + 1) := List.mem_range.mpr (by omega)
    simp [hin, polyLead, dA, dB]
  have hgt_zero : ∀ k, k > dA + dB → coeff (polyMul A B) k = 0 := by
    intro k hk
    rw [coeff_mul]
    have h0 : ∀ (L : List Nat),
        listSumInt (L.map (fun i => coeff A i * coeff B (k - i))) = 0 := by
      intro L
      induction L with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, listSumInt_cons, ih, Int.add_zero]
        by_cases hx : x > dA
        · rw [coeff_eq_zero_of_gt_deg hx, Int.zero_mul]
        · rw [coeff_eq_zero_of_gt_deg (P := B) (by omega), Int.mul_zero]
    exact h0 _
  have hne : polyLead A * polyLead B ≠ 0 := by
    intro h0
    rcases Int.mul_eq_zero.mp h0 with h1 | h2
    · exact polyLead_ne_zero hA h1
    · exact polyLead_ne_zero hB h2
  have h := polyDeg_eq_of_coeff (P := polyMul A B) (d := dA + dB)
    (by rw [hlead_mul]; exact hne) hgt_zero
  exact ⟨h.1, h.2.1, h.2.2.trans hlead_mul⟩

/-- Polynomial divisibility and congruence in `ℤ[X]`. -/
def PolyDvd (F A : List Int) : Prop :=
  ∃ Q : List Int, PolyEq A (polyMul F Q)

def PolyMod (F A B : List Int) : Prop :=
  PolyDvd F (polySub A B)

theorem polyDvd_congr {F A B : List Int} (h : PolyEq A B) (hd : PolyDvd F A) : PolyDvd F B := by
  rcases hd with ⟨Q, hQ⟩
  exact ⟨Q, polyEq_trans (polyEq_symm h) hQ⟩

theorem polyDvd_refl (F : List Int) : PolyDvd F F :=
  ⟨[1], polyEq_symm (polyMul_one_right F)⟩

theorem polyDvd_trans {F G H : List Int} (h1 : PolyDvd F G) (h2 : PolyDvd G H) : PolyDvd F H := by
  rcases h1 with ⟨Q1, hQ1⟩
  rcases h2 with ⟨Q2, hQ2⟩
  exact ⟨polyMul Q1 Q2, polyEq_trans hQ2 (polyEq_trans (polyMul_congr hQ1 (polyEq_refl Q2)) (polyMul_assoc F Q1 Q2))⟩

theorem polyDvd_zero (F : List Int) : PolyDvd F [] :=
  ⟨[], polyEq_symm (polyMul_zero_right F)⟩

theorem polyDvd_add {F A B : List Int} (hA : PolyDvd F A) (hB : PolyDvd F B) :
    PolyDvd F (polyAddInt A B) := by
  rcases hA with ⟨Q1, hQ1⟩
  rcases hB with ⟨Q2, hQ2⟩
  exact ⟨polyAddInt Q1 Q2, polyEq_trans (polyAdd_congr hQ1 hQ2) (polyEq_symm (polyMul_add_left F Q1 Q2))⟩

theorem polyDvd_sub {F A B : List Int} (hA : PolyDvd F A) (hB : PolyDvd F B) :
    PolyDvd F (polySub A B) := by
  rcases hA with ⟨Q1, hQ1⟩
  rcases hB with ⟨Q2, hQ2⟩
  exact ⟨polySub Q1 Q2, polyEq_trans (polySub_congr hQ1 hQ2) (polyEq_symm (polyMul_sub_left F Q1 Q2))⟩

theorem polyDvd_mul_right {F A : List Int} (h : PolyDvd F A) (B : List Int) :
    PolyDvd F (polyMul A B) := by
  rcases h with ⟨Q, hQ⟩
  exact ⟨polyMul Q B, polyEq_trans (polyMul_congr hQ (polyEq_refl B)) (polyMul_assoc F Q B)⟩

theorem polyDvd_mul_left {F B : List Int} (A : List Int) (h : PolyDvd F B) :
    PolyDvd F (polyMul A B) :=
  polyDvd_congr (polyMul_comm B A) (polyDvd_mul_right h A)

theorem polyDvd_scale {F A : List Int} (c : Int) (h : PolyDvd F A) :
    PolyDvd F (polyScaleInt c A) := by
  rcases h with ⟨Q, hQ⟩
  exact ⟨polyScaleInt c Q, polyEq_trans (polyScale_congr c hQ) (polyEq_symm (polyMul_scale_right c F Q))⟩

theorem polyMod_refl (F A : List Int) : PolyMod F A A :=
  polyDvd_congr (show PolyEq [] (polySub A A) from fun k => by rw [coeff_sub]; simp) (polyDvd_zero F)

theorem polyMod_of_polyEq {F A B : List Int} (h : PolyEq A B) : PolyMod F A B :=
  polyDvd_congr (show PolyEq [] (polySub A B) from fun k => by rw [coeff_sub, h k]; simp) (polyDvd_zero F)

theorem polyMod_symm {F A B : List Int} (h : PolyMod F A B) : PolyMod F B A :=
  polyDvd_congr (show PolyEq (polyNeg (polySub A B)) (polySub B A) from fun k => by
    rw [coeff_neg, coeff_sub, coeff_sub]; omega) (polyDvd_scale (-1) h)

theorem polyMod_trans {F A B C : List Int} (h1 : PolyMod F A B) (h2 : PolyMod F B C) :
    PolyMod F A C :=
  polyDvd_congr (show PolyEq (polyAddInt (polySub A B) (polySub B C)) (polySub A C) from fun k => by
    rw [coeff_add, coeff_sub, coeff_sub, coeff_sub]; omega) (polyDvd_add h1 h2)

theorem polyMod_add {F A B C D : List Int} (h1 : PolyMod F A B) (h2 : PolyMod F C D) :
    PolyMod F (polyAddInt A C) (polyAddInt B D) :=
  polyDvd_congr (show PolyEq (polyAddInt (polySub A B) (polySub C D))
    (polySub (polyAddInt A C) (polyAddInt B D)) from fun k => by
    simp only [coeff_add, coeff_sub]; omega) (polyDvd_add h1 h2)

theorem polyMod_sub {F A B C D : List Int} (h1 : PolyMod F A B) (h2 : PolyMod F C D) :
    PolyMod F (polySub A C) (polySub B D) :=
  polyDvd_congr (show PolyEq (polySub (polySub A B) (polySub C D))
    (polySub (polySub A C) (polySub B D)) from fun k => by
    simp only [coeff_sub]; omega) (polyDvd_sub h1 h2)

theorem polyMod_mul {F A B C D : List Int} (h1 : PolyMod F A B) (h2 : PolyMod F C D) :
    PolyMod F (polyMul A C) (polyMul B D) := by
  have hd1 := polyDvd_mul_right h1 C
  have hd2 := polyDvd_mul_left B h2
  have hsum := polyDvd_add hd1 hd2
  apply polyDvd_congr _ hsum
  have heq1 := polyMul_sub_right A B C
  have heq2 := polyMul_sub_left B C D
  intro k
  rw [coeff_add, heq1 k, heq2 k, coeff_sub, coeff_sub, coeff_sub]; omega

theorem polyMod_pow {F A B : List Int} (h : PolyMod F A B) (n : Nat) :
    PolyMod F (polyPow A n) (polyPow B n) := by
  induction n with
  | zero => exact polyMod_refl F [1]
  | succ k ih => exact polyMod_mul ih h

theorem polyMod_listProd {α : Type} {F : List Int} (L : List α) (f g : α → List Int)
    (h : ∀ x ∈ L, PolyMod F (f x) (g x)) :
    PolyMod F (polyListProd (L.map f)) (polyListProd (L.map g)) := by
  induction L with
  | nil => exact polyMod_refl F [1]
  | cons x xs ih =>
    simp only [List.map_cons, polyListProd]
    exact polyMod_mul (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem polyListProd_append (L1 L2 : List (List Int)) :
    PolyEq (polyListProd (L1 ++ L2)) (polyMul (polyListProd L1) (polyListProd L2)) := by
  induction L1 with
  | nil => exact polyEq_symm (polyMul_one_left _)
  | cons P Ps ih =>
    simp only [List.cons_append, polyListProd]
    exact polyEq_trans (polyMul_congr (polyEq_refl P) ih) (polyEq_symm (polyMul_assoc P _ _))

theorem polyListProd_perm {L1 L2 : List (List Int)} (h : L1.Perm L2) :
    PolyEq (polyListProd L1) (polyListProd L2) := by
  induction h with
  | nil => exact polyEq_refl [1]
  | cons x _ ih => exact polyMul_congr (polyEq_refl x) ih
  | swap x y l =>
    simp only [polyListProd]
    exact polyEq_trans (polyEq_symm (polyMul_assoc y x _))
      (polyEq_trans (polyMul_congr (polyMul_comm y x) (polyEq_refl _)) (polyMul_assoc x y _))
  | trans _ _ ih1 ih2 => exact polyEq_trans ih1 ih2

theorem polyListProd_map_mul {α : Type} (L : List α) (f g : α → List Int) :
    PolyEq (polyListProd (L.map (fun x => polyMul (f x) (g x))))
      (polyMul (polyListProd (L.map f)) (polyListProd (L.map g))) := by
  induction L with
  | nil => exact polyEq_symm (polyMul_one_left [1])
  | cons x xs ih =>
    simp only [List.map_cons, polyListProd]
    have h1 := polyMul_congr (polyEq_refl (polyMul (f x) (g x))) ih
    have h2 : PolyEq (polyMul (polyMul (f x) (g x)) (polyMul (polyListProd (xs.map f)) (polyListProd (xs.map g))))
        (polyMul (polyMul (f x) (polyListProd (xs.map f))) (polyMul (g x) (polyListProd (xs.map g)))) := by
      let a := f x; let b := g x; let c := polyListProd (xs.map f); let d := polyListProd (xs.map g)
      have s1 := polyMul_assoc a b (polyMul c d)
      have s2 := polyEq_trans (polyEq_symm (polyMul_assoc b c d))
        (polyEq_trans (polyMul_congr (polyMul_comm b c) (polyEq_refl d)) (polyMul_assoc c b d))
      exact polyEq_trans s1 (polyEq_trans (polyMul_congr (polyEq_refl a) s2) (polyEq_symm (polyMul_assoc a c (polyMul b d))))
    exact polyEq_trans h1 h2

theorem polyListProd_map_const {α : Type} (L : List α) (P : List Int) :
    PolyEq (polyListProd (L.map (fun _ => P))) (polyPow P L.length) := by
  induction L with
  | nil => exact polyEq_refl [1]
  | cons x xs ih =>
    simp only [List.map_cons, polyListProd, List.length_cons, polyPow]
    exact polyEq_trans (polyMul_congr (polyEq_refl P) ih) (polyMul_comm P (polyPow P xs.length))

/-! ### Section 4: Monic Division, Pseudo-Division, and Gauss's Lemma -/

/-- Monic Euclidean division in `ℤ[X]`. -/
theorem monic_div_mod (M : List Int) (_hM_nz : ¬ PolyZero M) (hM_monic : polyLead M = 1) :
    ∀ A : List Int, ∃ Q R : List Int,
      PolyEq A (polyAddInt (polyMul M Q) R) ∧ (PolyZero R ∨ polyDeg R < polyDeg M) := by
  suffices h : ∀ (n : Nat) (A : List Int), (polyTrim A).length ≤ n →
      ∃ Q R : List Int,
        PolyEq A (polyAddInt (polyMul M Q) R) ∧ (PolyZero R ∨ polyDeg R < polyDeg M) by
    intro A; exact h (polyTrim A).length A (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro A hlen
    have hnil : polyTrim A = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hAz : PolyZero A := (polyTrim_eq_nil_iff A).mp hnil
    exact ⟨[], A, fun k => by rw [coeff_add, polyMul_zero_right M k, coeff_nil, Int.zero_add], Or.inl hAz⟩
  | succ k ih =>
    intro A hlen
    by_cases hAz : PolyZero A
    · exact ⟨[], A, fun k => by rw [coeff_add, polyMul_zero_right M k, coeff_nil, Int.zero_add], Or.inl hAz⟩
    · by_cases hlt : polyDeg A < polyDeg M
      · exact ⟨[], A, fun k => by rw [coeff_add, polyMul_zero_right M k, coeff_nil, Int.zero_add], Or.inr hlt⟩
      · let dA := polyDeg A
        let dM := polyDeg M
        let c := polyLead A
        let term := polyMonomial c (dA - dM)
        let A' := polySub A (polyMul M term)
        -- Show (polyTrim A').length ≤ k (because coeff A' j = 0 for all j ≥ dA!)
        have hA'_zero : ∀ j, j ≥ dA → coeff A' j = 0 := by
          intro j hj
          dsimp [A', term]
          rw [coeff_sub, coeff_mul_monomial]
          have hjge : j ≥ dA - dM := by omega
          simp only [hjge, ↓reduceIte]
          by_cases hjeq : j = dA
          · subst hjeq
            have hsub : dA - (dA - dM) = dM := by omega
            rw [hsub]
            change coeff A dA - polyLead M * polyLead A = 0
            rw [hM_monic, Int.one_mul]; unfold polyLead; dsimp [dA]; omega
          · have hjgt : j > dA := by omega
            rw [coeff_eq_zero_of_gt_deg hjgt, coeff_eq_zero_of_gt_deg (P := M) (by omega), Int.zero_mul]; rfl
        have hlen' : (polyTrim A').length ≤ k := by
          have hA_ne : polyTrim A ≠ [] := fun h => hAz ((polyTrim_eq_nil_iff A).mp h)
          have hdA_lt : dA < k + 1 := by
            unfold dA polyDeg
            cases h : polyTrim A with
            | nil => exact absurd h hA_ne
            | cons _ _ => rw [h] at hlen; simp at hlen ⊢; omega
          by_cases hA'z : PolyZero A'
          · rw [(polyTrim_eq_nil_iff A').mpr hA'z]; simp
          · have hA'_deg : polyDeg A' < dA := by
              by_cases hlt' : polyDeg A' < dA
              · exact hlt'
              · exfalso; exact polyLead_ne_zero hA'z (hA'_zero (polyDeg A') (by omega))
            have hA'_ne : polyTrim A' ≠ [] := fun h => hA'z ((polyTrim_eq_nil_iff A').mp h)
            cases h : polyTrim A' with
            | nil => exact absurd h hA'_ne
            | cons _ _ => unfold polyDeg at hA'_deg; rw [h] at hA'_deg; simp at hA'_deg ⊢; omega
        rcases ih A' hlen' with ⟨Q', R, hQ', hR⟩
        refine ⟨polyAddInt term Q', R, ?_, hR⟩
        have hmul := polyMul_add_left M term Q'
        intro j
        rw [coeff_add, hmul j, coeff_add]
        have h1 := hQ' j
        dsimp [A'] at h1
        rw [coeff_sub, coeff_add] at h1
        omega

/-- Pseudo-division in `ℤ[X]` by any nonzero polynomial `D`. -/
theorem pseudo_div (D : List Int) (hD_nz : ¬ PolyZero D) :
    ∀ A : List Int, ∃ (c : Int) (Q R : List Int), c ≠ 0 ∧
      PolyEq (polyScaleInt c A) (polyAddInt (polyMul D Q) R) ∧ (PolyZero R ∨ polyDeg R < polyDeg D) := by
  suffices h : ∀ (n : Nat) (A : List Int), (polyTrim A).length ≤ n →
      ∃ (c : Int) (Q R : List Int), c ≠ 0 ∧
        PolyEq (polyScaleInt c A) (polyAddInt (polyMul D Q) R) ∧ (PolyZero R ∨ polyDeg R < polyDeg D) by
    intro A; exact h (polyTrim A).length A (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro A hlen
    have hAz : PolyZero A := (polyTrim_eq_nil_iff A).mp (List.eq_nil_of_length_eq_zero (by omega))
    exact ⟨1, [], A, by omega, fun k => by rw [coeff_scale, coeff_add, polyMul_zero_right D k, coeff_nil]; omega, Or.inl hAz⟩
  | succ k ih =>
    intro A hlen
    by_cases hAz : PolyZero A
    · exact ⟨1, [], A, by omega, fun k => by rw [coeff_scale, coeff_add, polyMul_zero_right D k, coeff_nil]; omega, Or.inl hAz⟩
    · by_cases hlt : polyDeg A < polyDeg D
      · exact ⟨1, [], A, by omega, fun k => by rw [coeff_scale, coeff_add, polyMul_zero_right D k, coeff_nil]; omega, Or.inr hlt⟩
      · let dA := polyDeg A
        let dD := polyDeg D
        let lD := polyLead D
        let lA := polyLead A
        have hlD_ne : lD ≠ 0 := polyLead_ne_zero hD_nz
        let term := polyMonomial lA (dA - dD)
        let A' := polySub (polyScaleInt lD A) (polyMul D term)
        have hA'_zero : ∀ j, j ≥ dA → coeff A' j = 0 := by
          intro j hj
          dsimp [A', term]
          rw [coeff_sub, coeff_scale, coeff_mul_monomial]
          have hjge : j ≥ dA - dD := by omega
          simp only [hjge, ↓reduceIte]
          by_cases hjeq : j = dA
          · subst hjeq
            have hsub : dA - (dA - dD) = dD := by omega
            rw [hsub]
            change polyLead D * coeff A dA - polyLead D * polyLead A = 0
            unfold polyLead; dsimp [dA]; omega
          · rw [coeff_eq_zero_of_gt_deg (P := A) (by omega), coeff_eq_zero_of_gt_deg (P := D) (by omega)]
            simp
        have hlen' : (polyTrim A').length ≤ k := by
          have hA_ne : polyTrim A ≠ [] := fun h => hAz ((polyTrim_eq_nil_iff A).mp h)
          have hdA_lt : dA < k + 1 := by
            unfold dA polyDeg
            cases h : polyTrim A with
            | nil => exact absurd h hA_ne
            | cons _ _ => rw [h] at hlen; simp at hlen ⊢; omega
          by_cases hA'z : PolyZero A'
          · rw [(polyTrim_eq_nil_iff A').mpr hA'z]; simp
          · have hA'_deg : polyDeg A' < dA := by
              by_cases hlt' : polyDeg A' < dA
              · exact hlt'
              · exfalso; exact polyLead_ne_zero hA'z (hA'_zero (polyDeg A') (by omega))
            have hA'_ne : polyTrim A' ≠ [] := fun h => hA'z ((polyTrim_eq_nil_iff A').mp h)
            cases h : polyTrim A' with
            | nil => exact absurd h hA'_ne
            | cons _ _ => unfold polyDeg at hA'_deg; rw [h] at hA'_deg; simp at hA'_deg ⊢; omega
        rcases ih A' hlen' with ⟨c', Q', R, hc'_ne, hQ', hR⟩
        refine ⟨c' * lD, polyAddInt (polyScaleInt c' term) Q', R, ?_, ?_, hR⟩
        · intro h0
          rcases Int.mul_eq_zero.mp h0 with h1 | h2
          · exact hc'_ne h1
          · exact hlD_ne h2
        · intro j
          have h1 := hQ' j
          dsimp [A'] at h1
          rw [coeff_scale, coeff_sub, coeff_scale, coeff_add] at h1
          rw [coeff_scale, coeff_add, (polyMul_add_left D (polyScaleInt c' term) Q') j, coeff_add,
              (polyMul_scale_right c' D term) j, coeff_scale]
          rw [Int.mul_sub] at h1
          rw [Int.mul_assoc]
          omega

/-- Coefficient-wise divisibility by a prime `q`. -/
def PolyDvdInt (q : Nat) (P : List Int) : Prop :=
  ∀ k : Nat, (q : Int) ∣ coeff P k

/-- Find the least index `i < n` such that `P i` holds (using decidable `f : Nat → Bool`). -/
theorem exists_least_nat {P : Nat → Prop} [DecidablePred P] {n : Nat} (h : P n) :
    ∃ m ≤ n, P m ∧ ∀ j < m, ¬ P j := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl 0, h, fun j hj => by omega⟩
  | succ k ih =>
    by_cases hex : ∃ j ≤ k, P j
    · rcases hex with ⟨j, hj, hPj⟩
      -- Strong induction via well-ordering on Nat: just recurse by checking all j ≤ k
      have hgen : ∀ (m : Nat), (∃ j ≤ m, P j) → ∃ r ≤ m, P r ∧ ∀ i < r, ¬ P i := by
        intro m
        induction m with
        | zero =>
          rintro ⟨j, hj0, hPj0⟩
          have hj_eq : j = 0 := by omega
          subst hj_eq
          exact ⟨0, Nat.le_refl 0, hPj0, fun _ hi => by omega⟩
        | succ m' ihm =>
          intro hex'
          by_cases hex_prev : ∃ j ≤ m', P j
          · rcases ihm hex_prev with ⟨r, hr, hPr, hmin⟩
            exact ⟨r, by omega, hPr, hmin⟩
          · rcases hex' with ⟨j, hj', hPj'⟩
            have hjeq : j = m' + 1 := by
              by_cases hle : j ≤ m'
              · exact absurd ⟨j, hle, hPj'⟩ hex_prev
              · omega
            subst hjeq
            exact ⟨m' + 1, Nat.le_refl _, hPj', fun i hi hPi => hex_prev ⟨i, by omega, hPi⟩⟩
      rcases hgen k ⟨j, hj, hPj⟩ with ⟨r, hr, hPr, hmin⟩
      exact ⟨r, by omega, hPr, hmin⟩
    · exact ⟨k + 1, Nat.le_refl _, h, fun j hj hPj => hex ⟨j, by omega, hPj⟩⟩

/-- **Gauss's Lemma for prime `q`**: if `q ∣ A * B` coefficient-wise, then `q ∣ A` or `q ∣ B`. -/
theorem gauss_lemma_poly {q : Nat} (hq : IsPrime q) {A B : List Int}
    (hd : PolyDvdInt q (polyMul A B)) : PolyDvdInt q A ∨ PolyDvdInt q B := by
  by_cases hA : PolyDvdInt q A
  · exact Or.inl hA
  · by_cases hB : PolyDvdInt q B
    · exact Or.inr hB
    · exfalso
      -- Find least i with ¬ q ∣ coeff A i and least j with ¬ q ∣ coeff B j
      have hexA : ∃ i, ¬ ((q : Int) ∣ coeff A i) := by
        by_cases h : ∃ i, ¬ ((q : Int) ∣ coeff A i)
        · exact h
        · exfalso; apply hA; intro k
          by_cases hk : (q : Int) ∣ coeff A k
          · exact hk
          · exact absurd ⟨k, hk⟩ h
      have hexB : ∃ j, ¬ ((q : Int) ∣ coeff B j) := by
        by_cases h : ∃ j, ¬ ((q : Int) ∣ coeff B j)
        · exact h
        · exfalso; apply hB; intro k
          by_cases hk : (q : Int) ∣ coeff B k
          · exact hk
          · exact absurd ⟨k, hk⟩ h
      rcases hexA with ⟨i0, hi0⟩
      rcases hexB with ⟨j0, hj0⟩
      rcases exists_least_nat (P := fun i => ¬ ((q : Int) ∣ coeff A i)) hi0 with ⟨i, _, hi_nd, hi_min⟩
      rcases exists_least_nat (P := fun j => ¬ ((q : Int) ∣ coeff B j)) hj0 with ⟨j, _, hj_nd, hj_min⟩
      -- Look at coeff (polyMul A B) (i + j) mod q!
      have hAB := hd (i + j)
      rw [coeff_mul] at hAB
      have hcong : listSumInt ((List.range (i + j + 1)).map (fun r => coeff A r * coeff B (i + j - r))) ≡
          coeff A i * coeff B j [MOD q] := by
        have hsum : ∀ (L : List Nat), L.Nodup → (∀ r ∈ L, r ≤ i + j) →
            listSumInt (L.map (fun r => coeff A r * coeff B (i + j - r))) ≡
            if i ∈ L then coeff A i * coeff B j else 0 [MOD q] := by
          intro L hnd hle
          induction L with
          | nil => exact cong_refl q 0
          | cons x xs ihL =>
            rw [List.nodup_cons] at hnd
            have hxle := hle x (by simp)
            simp only [List.map_cons, listSumInt_cons]
            by_cases hx : x = i
            · subst hx
              have hrest := ihL hnd.2 (fun r hr => hle r (by simp [hr]))
              simp only [hnd.1, ↓reduceIte] at hrest
              simp only [List.mem_cons, true_or, ↓reduceIte, Nat.add_sub_cancel_left]
              simpa [Int.add_zero] using cong_add (cong_refl q (coeff A x * coeff B j)) hrest
            · have hx0 : coeff A x * coeff B (i + j - x) ≡ 0 [MOD q] := by
                rw [cong_zero_iff_dvd]
                by_cases hlt : x < i
                · have hdx : (q : Int) ∣ coeff A x := by
                    by_cases h : (q : Int) ∣ coeff A x
                    · exact h
                    · exact absurd h (hi_min x hlt)
                  rcases hdx with ⟨u, hu⟩; exact ⟨u * coeff B (i + j - x), by rw [hu, Int.mul_assoc]⟩
                · have hlt2 : i + j - x < j := by omega
                  have hdy : (q : Int) ∣ coeff B (i + j - x) := by
                    by_cases h : (q : Int) ∣ coeff B (i + j - x)
                    · exact h
                    · exact absurd h (hj_min _ hlt2)
                  rcases hdy with ⟨u, hu⟩
                  exact ⟨coeff A x * u, by rw [hu, Int.mul_left_comm]⟩
              have hmem : (i ∈ x :: xs) ↔ (i ∈ xs) := by simp [Ne.symm hx]
              simp only [hmem]
              simpa [Int.zero_add] using cong_add hx0 (ihL hnd.2 (fun r hr => hle r (by simp [hr])))
        have h := hsum (List.range (i + j + 1)) List.nodup_range (fun r hr => by rw [List.mem_range] at hr; omega)
        have hin : i ∈ List.range (i + j + 1) := List.mem_range.mpr (by omega)
        simp only [hin, ↓reduceIte] at h
        exact h
      have h0 : coeff A i * coeff B j ≡ 0 [MOD q] :=
        cong_trans (cong_symm hcong) ((cong_zero_iff_dvd _).mpr hAB)
      rw [cong_zero_iff_dvd] at h0
      rcases prime_dvd_mul_int hq h0 with h1 | h2
      · exact hi_nd h1
      · exact hj_nd h2

/-- A polynomial is primitive if no prime divides all its coefficients. -/
def PolyPrimitive (D : List Int) : Prop :=
  ∀ q : Nat, IsPrime q → ¬ PolyDvdInt q D

theorem monic_primitive {F : List Int} (hF : polyLead F = 1) : PolyPrimitive F := by
  intro q hq hd
  have h1 : (q : Int) ∣ 1 := hF ▸ hd (polyDeg F)
  have := (dvd_int_ofNat_iff q 1).mp h1
  rcases this with ⟨k, hk⟩
  have := hq.1
  cases k with
  | zero => omega
  | succ k' => have : q * (k' + 1) ≥ q := Nat.le_mul_of_pos_right q (Nat.succ_pos _); omega

/-- Dividing every coefficient of `P` by `d : Int`. -/
def polyDivInt (d : Int) (P : List Int) : List Int :=
  P.map (fun c => c / d)

theorem coeff_polyDivInt {d : Int} (hd : d ≠ 0) {P : List Int}
    (hdvd : ∀ k, d ∣ coeff P k) (k : Nat) :
    d * coeff (polyDivInt d P) k = coeff P k := by
  induction P generalizing k with
  | nil => simp [polyDivInt]
  | cons a ps ih =>
    cases k with
    | zero =>
      simp only [polyDivInt, List.map_cons, coeff_cons_zero]
      rcases hdvd 0 with ⟨u, hu⟩
      simp only [coeff_cons_zero] at hu
      rw [hu, Int.mul_ediv_cancel_left u hd]
    | succ k' =>
      simp only [polyDivInt, List.map_cons, coeff_cons_succ]
      exact ih (fun j => hdvd (j + 1)) k'

/-- Cancel a nonzero integer factor when the divisor is primitive! -/
theorem primitive_cancel_const {D : List Int} (hD : PolyPrimitive D) :
    ∀ (n : Nat) (c : Int) (H : List Int), c.natAbs = n → c ≠ 0 →
      PolyDvd D (polyScaleInt c H) → PolyDvd D H := by
  intro n
  -- Strong induction on n
  suffices hs : ∀ (m : Nat), ∀ (k : Nat), k ≤ m → ∀ (c : Int) (H : List Int),
      c.natAbs = k → c ≠ 0 → PolyDvd D (polyScaleInt c H) → PolyDvd D H by
    intro c H hc; exact hs n n (Nat.le_refl _) c H hc
  intro m
  induction m with
  | zero =>
    intro k hk c H hcn hcne _
    have : c.natAbs = 0 := by omega
    have : c = 0 := Int.natAbs_eq_zero.mp this
    exact absurd this hcne
  | succ m' ih =>
    intro k hk c H hcn hcne hdvd
    by_cases hk1 : k ≤ 1
    · have hcpm : c = 1 ∨ c = -1 := by omega
      rcases hdvd with ⟨Q, hQ⟩
      rcases hcpm with rfl | rfl
      · exact ⟨Q, fun j => by have := hQ j; rw [coeff_scale, Int.one_mul] at this; exact this⟩
      · exact ⟨polyScaleInt (-1) Q, fun j => by
          have := hQ j; rw [coeff_scale] at this
          rw [(polyMul_scale_right (-1) D Q) j, coeff_scale]; omega⟩
    · rcases exists_prime_dvd (show k ≥ 2 by omega) with ⟨q, hq, hq_dvd⟩
      have hq_pos : (q : Int) ≠ 0 := by have := hq.1; omega
      have hqc : (q : Int) ∣ c := by
        have h1 : (q : Int) ∣ (c.natAbs : Int) := (dvd_int_ofNat_iff q c.natAbs).mpr (hcn ▸ hq_dvd)
        rcases h1 with ⟨u, hu⟩
        by_cases hcn_nn : 0 ≤ c
        · have : (c.natAbs : Int) = c := Int.natAbs_of_nonneg hcn_nn
          exact ⟨u, by omega⟩
        · have : (c.natAbs : Int) = -c := by omega
          exact ⟨-u, by rw [Int.mul_neg]; omega⟩
      rcases hqc with ⟨c', hc'⟩
      rcases hdvd with ⟨Q, hQ⟩
      have hq_mul : PolyDvdInt q (polyMul D Q) := by
        intro j; rw [← hQ j, coeff_scale, hc', Int.mul_assoc]
        exact ⟨c' * coeff H j, rfl⟩
      have hq_Q : PolyDvdInt q Q := by
        rcases gauss_lemma_poly hq hq_mul with h1 | h2
        · exact absurd h1 (hD q hq)
        · exact h2
      let Q' := polyDivInt (q : Int) Q
      have hQ_eq : PolyEq Q (polyScaleInt (q : Int) Q') := fun j => by
        rw [coeff_scale]; exact (coeff_polyDivInt hq_pos hq_Q j).symm
      have hstep : PolyDvd D (polyScaleInt c' H) := by
        refine ⟨Q', fun j => ?_⟩
        have h1 := hQ j
        rw [coeff_scale, hc', Int.mul_assoc] at h1
        have h2 := (polyMul_congr (polyEq_refl D) hQ_eq) j
        rw [(polyMul_scale_right (q : Int) D Q') j, coeff_scale] at h2
        rw [h2] at h1
        rw [coeff_scale]
        exact Int.eq_of_mul_eq_mul_left hq_pos h1
      have hc'_ne : c' ≠ 0 := fun h0 => hcne (by rw [hc', h0, Int.mul_zero])
      have hc'_abs : c'.natAbs ≤ m' := by
        have habs : c.natAbs = q * c'.natAbs := by
          rw [hc', Int.natAbs_mul, Int.natAbs_natCast]
        have hq2 : q ≥ 2 := hq.1
        have hpos : c'.natAbs ≥ 1 := by
          by_cases h : c'.natAbs = 0
          · exact absurd (Int.natAbs_eq_zero.mp h) hc'_ne
          · omega
        have hge : q * c'.natAbs ≥ 2 * c'.natAbs := Nat.mul_le_mul_right _ hq2
        omega
      exact ih c'.natAbs hc'_abs c' H rfl hc'_ne hstep

/-- Content (GCD of all coefficients) of a polynomial. -/
def polyContent : List Int → Nat
  | [] => 0
  | c :: cs => Nat.gcd c.natAbs (polyContent cs)

theorem polyContent_dvd_coeff (P : List Int) (k : Nat) :
    (polyContent P : Int) ∣ coeff P k := by
  induction P generalizing k with
  | nil => simp [polyContent]
  | cons a ps ih =>
    cases k with
    | zero =>
      simp only [polyContent, coeff_cons_zero]
      have hd := Nat.gcd_dvd_left a.natAbs (polyContent ps)
      have h1 : (Nat.gcd a.natAbs (polyContent ps) : Int) ∣ (a.natAbs : Int) :=
        (dvd_int_ofNat_iff _ _).mpr hd
      rcases h1 with ⟨u, hu⟩
      by_cases ha : 0 ≤ a
      · have : (a.natAbs : Int) = a := Int.natAbs_of_nonneg ha
        exact ⟨u, by omega⟩
      · have : (a.natAbs : Int) = -a := by omega
        exact ⟨-u, by rw [Int.mul_neg]; omega⟩
    | succ k' =>
      simp only [polyContent, coeff_cons_succ]
      have hd : (Nat.gcd a.natAbs (polyContent ps) : Int) ∣ (polyContent ps : Int) :=
        (dvd_int_ofNat_iff _ _).mpr (Nat.gcd_dvd_right a.natAbs (polyContent ps))
      rcases hd with ⟨u, hu⟩
      rcases ih k' with ⟨v, hv⟩
      exact ⟨u * v, by rw [hv, hu, Int.mul_assoc]⟩

theorem dvd_polyContent_of_dvd_all {d : Nat} {P : List Int}
    (h : ∀ k, (d : Int) ∣ coeff P k) : d ∣ polyContent P := by
  induction P with
  | nil => simp [polyContent]
  | cons a ps ih =>
    simp only [polyContent]
    apply Nat.dvd_gcd
    · have ha := h 0
      simp only [coeff_cons_zero] at ha
      rcases ha with ⟨u, hu⟩
      have habs : a.natAbs = d * u.natAbs := by
        rw [hu, Int.natAbs_mul, Int.natAbs_natCast]
      exact ⟨u.natAbs, habs⟩
    · exact ih (fun j => h (j + 1))

/-- Every nonzero polynomial `D` factors as `g * D0` with `g ≥ 1` and `D0` primitive. -/
theorem primitive_part_of_nonzero {D : List Int} (hD : ¬ PolyZero D) :
    ∃ (g : Nat) (D0 : List Int), g ≥ 1 ∧ PolyPrimitive D0 ∧ PolyEq D (polyScaleInt (g : Int) D0) := by
  let g := polyContent D
  have hg_pos : g ≥ 1 := by
    by_cases h0 : g = 0
    · exfalso; apply hD; intro k
      have hd := polyContent_dvd_coeff D k
      rw [show (polyContent D : Int) = 0 by exact_mod_cast h0] at hd
      rcases hd with ⟨u, hu⟩; omega
    · omega
  let D0 := polyDivInt (g : Int) D
  have hDeq : PolyEq D (polyScaleInt (g : Int) D0) := fun k => by
    rw [coeff_scale]; exact (coeff_polyDivInt (by omega) (polyContent_dvd_coeff D) k).symm
  have hprim : PolyPrimitive D0 := by
    intro q hq hqd
    have hqg : ∀ k, ((q * g : Nat) : Int) ∣ coeff D k := by
      intro k
      rcases hqd k with ⟨u, hu⟩
      have h1 := hDeq k
      rw [coeff_scale, hu] at h1
      exact ⟨u, by rw [Int.natCast_mul]; rw [h1, Int.mul_left_comm, Int.mul_assoc]⟩
    have hdvd := dvd_polyContent_of_dvd_all hqg
    rcases hdvd with ⟨r, hr⟩
    have hq2 : q ≥ 2 := hq.1
    cases r with
    | zero => rw [Nat.mul_zero] at hr; omega
    | succ r' =>
      have h1 : q * g * (r' + 1) ≥ q * g := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have h2 : q * g ≥ 2 * g := Nat.mul_le_mul_right g hq2
      omega
  exact ⟨g, D0, hg_pos, hprim, hDeq⟩

/-! ### Section 5: Binomial Coefficients, Cyclotomic Polynomial `Φ_p`, and Eisenstein Primality -/

/-- Binomial coefficient `choose n k`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      have h1 : n' < k' := by omega
      have h2 : n' < k' + 1 := by omega
      simp [choose, ih h1, ih h2]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n' ih => simp [choose, ih, choose_eq_zero_of_lt (show n' < n' + 1 by omega)]

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n' ih => simp [choose, choose_zero_right, ih]; omega

theorem choose_mul_fact (n k : Nat) (h : k ≤ n) :
    fact k * fact (n - k) * choose n k = fact n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n' ih =>
    cases k with
    | zero => simp [fact, choose_zero_right]
    | succ k' =>
      by_cases hkn : k' = n'
      · subst hkn; simp [choose_self, fact]
      · have hk1 : k' ≤ n' := by omega
        have hk2 : k' + 1 ≤ n' := by omega
        have ih1 := ih k' hk1
        have ih2 := ih (k' + 1) hk2
        simp only [choose, Nat.mul_add]
        have hsub1 : n' + 1 - (k' + 1) = n' - k' := by omega
        have hsub2 : n' - k' = (n' - (k' + 1)) + 1 := by omega
        rw [hsub1]
        have term1 : fact (k' + 1) * fact (n' - k') * choose n' k' = (k' + 1) * fact n' := by
          rw [fact, Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc (fact k'), ih1]
        have term2 : fact (k' + 1) * fact (n' - k') * choose n' (k' + 1) = (n' - k') * fact n' := by
          rw [hsub2, fact]
          calc fact (k' + 1) * ((n' - (k' + 1) + 1) * fact (n' - (k' + 1))) * choose n' (k' + 1)
              = (n' - (k' + 1) + 1) * (fact (k' + 1) * fact (n' - (k' + 1)) * choose n' (k' + 1)) := by
                rw [Nat.mul_left_comm (fact (k' + 1)), Nat.mul_assoc]
            _ = (n' - (k' + 1) + 1) * fact n' := by rw [ih2]
        rw [term1, term2, ← Nat.add_mul, show (k' + 1) + (n' - k') = n' + 1 by omega]
        rfl

theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hk2 : k < p) :
    p ∣ choose p k := by
  have h := choose_mul_fact p k (by omega)
  have hpf : p ∣ fact p := by
    have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
    conv => rhs; rw [hp1]
    rw [fact, ← hp1]; exact ⟨fact (p - 1), rfl⟩
  rw [← h] at hpf
  rcases prime_dvd_mul_nat hp hpf with h1 | h2
  · exfalso
    rcases prime_dvd_mul_nat hp h1 with ha | hb
    · exact prime_not_dvd_fact hp hk2 ((dvd_int_ofNat_iff p _).mpr ha)
    · exact prime_not_dvd_fact hp (by omega) ((dvd_int_ofNat_iff p _).mpr hb)
  · exact h2

/-- Coefficients of `(1 - T)^n`. -/
theorem coeff_one_sub_pow (n k : Nat) :
    coeff (polyPow [1, -1] n) k = (-1 : Int) ^ k * (choose n k : Int) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [polyPow, choose]
    | succ k' => simp [polyPow, choose]
  | succ m ih =>
    simp only [polyPow]
    have hmul : PolyEq (polyMul (polyPow [1, -1] m) [1, -1]) (polyMul [1, -1] (polyPow [1, -1] m)) :=
      polyMul_comm _ _
    rw [hmul k]
    simp only [polyMul, coeff_add, coeff_scale, Int.one_mul]
    cases k with
    | zero =>
      simp only [coeff_cons_zero, Int.add_zero, ih 0, choose_zero_right]
    | succ k' =>
      simp only [coeff_cons_succ, coeff_add, coeff_scale, ih (k' + 1), ih k', choose, Int.natCast_add, Int.mul_add]
      have h0 : coeff [0] k' = 0 := by cases k' <;> rfl
      rw [h0, Int.add_zero]
      have hpow : (-1 : Int) ^ (k' + 1) = -((-1 : Int) ^ k') := by
        rw [Int.pow_succ]; omega
      rw [hpow, Int.neg_mul, Int.neg_mul, Int.neg_mul]
      omega

/-- Linear substitution `P(a + b * T)` via Horner's method. -/
def polyCompLinear (a b : Int) : List Int → List Int
  | [] => []
  | c :: cs => polyAddInt [c] (polyMul [a, b] (polyCompLinear a b cs))

theorem polyEvalInt_compLinear (a b : Int) (P : List Int) (t : Int) :
    polyEvalInt (polyCompLinear a b P) t = polyEvalInt P (a + b * t) := by
  induction P with
  | nil => simp [polyCompLinear, polyEvalInt]
  | cons c cs ih =>
    simp only [polyCompLinear, polyEvalInt_add, polyEvalInt_mul, polyEvalInt, ih]
    simp only [Int.mul_zero, Int.add_zero, Int.mul_comm b t]

theorem polyCompLinear_congr (a b : Int) {P Q : List Int} (h : PolyEq P Q) :
    PolyEq (polyCompLinear a b P) (polyCompLinear a b Q) := by
  have hgen : ∀ (n : Nat) (A B : List Int), A.length ≤ n → B.length ≤ n → PolyEq A B →
      PolyEq (polyCompLinear a b A) (polyCompLinear a b B) := by
    intro n
    induction n with
    | zero =>
      intro A B hA hB _
      cases A with
      | nil => cases B with | nil => exact polyEq_refl [] | cons _ _ => simp at hB
      | cons _ _ => simp at hA
    | succ k ih =>
      intro A B hA hB hab
      cases A with
      | nil =>
        cases B with
        | nil => exact polyEq_refl []
        | cons c cs =>
          have hc0 : c = 0 := (hab 0).symm
          have hcs := ih [] cs (by simp) (by simp at hB; omega) (fun j => hab (j + 1))
          simp only [polyCompLinear, hc0]
          intro j
          have hm : coeff (polyMul [a, b] (polyCompLinear a b cs)) j = 0 :=
            ((polyMul_congr (polyEq_refl [a, b]) (polyEq_symm hcs)) j).trans (polyMul_zero_right [a, b] j)
          rw [coeff_add, hm]; cases j <;> simp
      | cons c cs =>
        cases B with
        | nil =>
          have hc0 : c = 0 := hab 0
          have hcs := ih cs [] (by simp at hA; omega) (by simp) (fun j => hab (j + 1))
          simp only [polyCompLinear, hc0]
          intro j
          have hm : coeff (polyMul [a, b] (polyCompLinear a b cs)) j = 0 :=
            ((polyMul_congr (polyEq_refl [a, b]) hcs) j).trans (polyMul_zero_right [a, b] j)
          rw [coeff_add, hm]; cases j <;> simp
        | cons d ds =>
          have hcd : c = d := hab 0
          have hcs := ih cs ds (by simp at hA; omega) (by simp at hB; omega) (fun j => hab (j + 1))
          simp only [polyCompLinear, hcd]
          exact polyAdd_congr (polyEq_refl [d]) (polyMul_congr (polyEq_refl [a, b]) hcs)
  exact hgen (max P.length Q.length) P Q (Nat.le_max_left _ _) (Nat.le_max_right _ _) h

theorem polyCompLinear_add (a b : Int) (P Q : List Int) :
    PolyEq (polyCompLinear a b (polyAddInt P Q)) (polyAddInt (polyCompLinear a b P) (polyCompLinear a b Q)) := by
  induction P generalizing Q with
  | nil => intro k; simp [polyAddInt, polyCompLinear]
  | cons c ps ih =>
    cases Q with
    | nil => intro k; simp [polyAddInt, polyCompLinear, coeff_add]
    | cons d qs =>
      simp only [polyAddInt, polyCompLinear]
      have h1 := polyMul_congr (polyEq_refl [a, b]) (ih qs)
      have h2 := polyEq_trans h1 (polyMul_add_left [a, b] _ _)
      intro k
      rw [coeff_add, h2 k, coeff_add, coeff_add, coeff_add, coeff_add]
      cases k <;> simp <;> omega

theorem polyCompLinear_scale (a b c : Int) (P : List Int) :
    PolyEq (polyCompLinear a b (polyScaleInt c P)) (polyScaleInt c (polyCompLinear a b P)) := by
  induction P with
  | nil => intro k; simp [polyScaleInt, polyCompLinear]
  | cons d ps ih =>
    simp only [polyScaleInt, polyCompLinear]
    have h1 := polyEq_trans (polyMul_congr (polyEq_refl [a, b]) ih) (polyMul_scale_right c [a, b] _)
    intro k
    rw [coeff_add, h1 k, coeff_scale, coeff_scale, coeff_add]
    cases k <;> simp [Int.mul_add]

theorem polyCompLinear_mul (a b : Int) (P Q : List Int) :
    PolyEq (polyCompLinear a b (polyMul P Q)) (polyMul (polyCompLinear a b P) (polyCompLinear a b Q)) := by
  induction P with
  | nil => exact polyEq_refl []
  | cons c ps ih =>
    simp only [polyMul]
    have h1 := polyCompLinear_add a b (polyScaleInt c Q) (0 :: polyMul ps Q)
    have h2 := polyCompLinear_scale a b c Q
    have h3 : PolyEq (polyCompLinear a b (0 :: polyMul ps Q))
        (polyMul [a, b] (polyMul (polyCompLinear a b ps) (polyCompLinear a b Q))) := by
      simp only [polyCompLinear]
      have h3a := polyMul_congr (polyEq_refl [a, b]) ih
      intro k; rw [coeff_add, h3a k]; cases k <;> simp
    have h4 := polyAdd_congr h2 h3
    have h5 := polyEq_trans h1 h4
    -- Compare RHS: ([c] + [a, b] * comp ps) * comp Q = c * comp Q + [a, b] * (comp ps * comp Q)
    simp only [polyCompLinear]
    have hr := polyMul_add_right [c] (polyMul [a, b] (polyCompLinear a b ps)) (polyCompLinear a b Q)
    have hr1 : PolyEq (polyMul [c] (polyCompLinear a b Q)) (polyScaleInt c (polyCompLinear a b Q)) := by
      intro k; simp only [polyMul, coeff_add, coeff_scale]
      cases k <;> simp
    have hr2 := polyMul_assoc [a, b] (polyCompLinear a b ps) (polyCompLinear a b Q)
    exact polyEq_trans h5 (polyEq_symm (polyEq_trans hr (polyAdd_congr hr1 hr2)))

theorem polyCompLinear_pow (a b : Int) (P : List Int) (n : Nat) :
    PolyEq (polyCompLinear a b (polyPow P n)) (polyPow (polyCompLinear a b P) n) := by
  induction n with
  | zero =>
    intro k; simp only [polyPow, polyCompLinear, coeff_add]
    rw [polyMul_zero_right [a, b] k]; cases k <;> simp
  | succ k ih =>
    simp only [polyPow]
    exact polyEq_trans (polyCompLinear_mul a b _ P) (polyMul_congr ih (polyEq_refl _))

/-- Shift substitution `P(1 - T)`. -/
def polyShiftOneSub (P : List Int) : List Int :=
  polyCompLinear 1 (-1) P

theorem polyShiftOneSub_invol (P : List Int) :
    PolyEq (polyShiftOneSub (polyShiftOneSub P)) P := by
  induction P with
  | nil => exact polyEq_refl []
  | cons c ps ih =>
    unfold polyShiftOneSub
    simp only [polyCompLinear]
    have h1 := polyCompLinear_add 1 (-1) [c] (polyMul [1, -1] (polyCompLinear 1 (-1) ps))
    have h2 := polyCompLinear_mul 1 (-1) [1, -1] (polyCompLinear 1 (-1) ps)
    have hc : PolyEq (polyCompLinear 1 (-1) [c]) [c] := fun k => by
      simp only [polyCompLinear, coeff_add]; rw [polyMul_zero_right [1, -1] k]; cases k <;> simp
    have hlin : PolyEq (polyCompLinear 1 (-1) [1, -1]) [0, 1] := fun k => by
      simp only [polyCompLinear, polyMul, polyScaleInt, polyAddInt]
      cases k with
      | zero => rfl
      | succ k' => cases k' with | zero => rfl | succ k'' => cases k'' with | zero => rfl | succ _ => rfl
    have hstep := polyEq_trans h1 (polyAdd_congr hc (polyEq_trans h2 (polyMul_congr hlin ih)))
    intro k
    rw [hstep k, coeff_add]
    have hmul01 : ∀ (Q : List Int) (j : Nat), coeff (polyMul [0, 1] Q) j = coeff (0 :: Q) j := by
      intro Q j; simp only [polyMul, coeff_add, coeff_scale, Int.zero_mul, Int.zero_add]
      cases j with
      | zero => rfl
      | succ j' => simp only [coeff_cons_succ, coeff_add, coeff_scale, Int.one_mul]; cases j' <;> simp
    rw [hmul01 ps k]
    cases k <;> simp

/-- `p`-th cyclotomic polynomial `Φ_p(X) = 1 + X + ... + X^(p-1)`. -/
def phiP (p : Nat) : List Int :=
  List.replicate p 1

theorem coeff_phiP (p k : Nat) : coeff (phiP p) k = if k < p then 1 else 0 := by
  induction p generalizing k with
  | zero => simp [phiP]
  | succ m ih =>
    cases k with
    | zero => simp [phiP, List.replicate]
    | succ k' =>
      unfold phiP at ih ⊢
      simp only [List.replicate, coeff_cons_succ, ih k']
      by_cases h : k' < m
      · have h1 : k' + 1 < m + 1 := by omega
        simp [h, h1]
      · have h1 : ¬ (k' + 1 < m + 1) := by omega
        simp [h, h1]

theorem phiP_deg_lead {p : Nat} (hp : p ≥ 1) :
    ¬ PolyZero (phiP p) ∧ polyDeg (phiP p) = p - 1 ∧ polyLead (phiP p) = 1 := by
  have h := polyDeg_eq_of_coeff (P := phiP p) (d := p - 1)
    (by rw [coeff_phiP]; simp [show p - 1 < p by omega])
    (fun k hk => by rw [coeff_phiP]; simp [show ¬ (k < p) by omega])
  have h1 : coeff (phiP p) (p - 1) = 1 := by rw [coeff_phiP]; simp [show p - 1 < p by omega]
  exact ⟨h.1, h.2.1, h.2.2.trans h1⟩

theorem phiP_eval_one (p : Nat) : polyEvalInt (phiP p) 1 = (p : Int) := by
  induction p with
  | zero => simp [phiP, polyEvalInt]
  | succ m ih =>
    unfold phiP at ih ⊢
    simp only [List.replicate, polyEvalInt, Int.one_mul, ih]
    omega

/-- `(X - 1) * Φ_p(X) = X^p - 1`. -/
theorem phiP_mul_x_sub_one {p : Nat} (hp : p ≥ 1) :
    PolyEq (polyMul [-1, 1] (phiP p)) (polySub (polyMonomial 1 p) [1]) := by
  intro k
  simp only [polyMul, coeff_add, coeff_scale, coeff_sub, coeff_monomial]
  have hinner : ∀ j, coeff (polyMul [1] (phiP p)) j = coeff (phiP p) j := polyMul_one_left (phiP p)
  cases k with
  | zero =>
    rw [coeff_phiP]; simp [show 0 < p by omega, show 0 ≠ p by omega]
  | succ k' =>
    rw [coeff_cons_succ]
    change (-1 : Int) * coeff (phiP p) (k' + 1) + coeff (polyMul [1] (phiP p)) k' = _
    rw [hinner k', coeff_phiP, coeff_phiP]
    have h0 : coeff [1] (k' + 1) = 0 := rfl
    rw [h0]
    by_cases hlt : k' + 1 < p
    · have hlt' : k' < p := by omega
      have hne : k' + 1 ≠ p := by omega
      simp [hlt, hlt', hne]
    · by_cases heq : k' + 1 = p
      · have hlt' : k' < p := by omega
        simp [hlt', heq]
      · have hnot : ¬ (k' < p) := by omega
        simp [hlt, hnot, heq]

/-- `X^p ≡ 1 (mod Φ_p(X))`. -/
theorem phiP_dvd_x_pow_sub_one {p : Nat} (hp : p ≥ 1) :
    PolyMod (phiP p) (polyMonomial 1 p) [1] :=
  ⟨[-1, 1], polyEq_trans (polyEq_symm (phiP_mul_x_sub_one hp)) (polyMul_comm _ _)⟩

/-- `X^n ≡ X^(n % p) (mod Φ_p(X))` for any `n : Nat`. -/
theorem phiP_mod_x_pow {p : Nat} (hp : p ≥ 1) (n : Nat) :
    PolyMod (phiP p) (polyMonomial 1 n) (polyMonomial 1 (n % p)) := by
  have hdiv : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
  have h1 : PolyEq (polyMonomial 1 n)
      (polyMul (polyPow (polyMonomial 1 p) (n / p)) (polyMonomial 1 (n % p))) := by
    have hpow : ∀ q, PolyEq (polyPow (polyMonomial 1 p) q) (polyMonomial 1 (p * q)) := by
      intro q
      induction q with
      | zero => intro k; cases k <;> simp [polyPow, polyMonomial]
      | succ q' ihq =>
        simp only [polyPow]
        have := polyEq_trans (polyMul_congr ihq (polyEq_refl _)) (polyMonomial_mul 1 1 (p * q') p)
        simpa [Nat.mul_succ, Int.one_mul] using this
    have hm := polyEq_trans (polyMul_congr (hpow (n / p)) (polyEq_refl _))
      (polyMonomial_mul 1 1 (p * (n / p)) (n % p))
    rw [← hdiv, Int.one_mul] at hm
    exact polyEq_symm hm
  have h2 : PolyMod (phiP p) (polyPow (polyMonomial 1 p) (n / p)) [1] := by
    have h := polyMod_pow (phiP_dvd_x_pow_sub_one hp) (n / p)
    have h1pow : ∀ q, PolyEq (polyPow [1] q) [1] := by
      intro q; induction q with
      | zero => exact polyEq_refl [1]
      | succ q' ihq => exact polyEq_trans (polyMul_congr ihq (polyEq_refl [1])) (polyMul_one_right [1])
    exact polyMod_trans h (polyMod_of_polyEq (h1pow (n / p)))
  have h3 := polyMod_mul h2 (polyMod_refl (phiP p) (polyMonomial 1 (n % p)))
  exact polyMod_trans (polyMod_of_polyEq h1) (polyMod_trans h3 (polyMod_of_polyEq (polyMul_one_left _)))

/-- Shifted cyclotomic polynomial `Ψ_p(T) = Φ_p(1 - T)`. -/
def psiP (p : Nat) : List Int :=
  polyShiftOneSub (phiP p)

/-- Exact coefficient formula for `Ψ_p(T) = Φ_p(1 - T)`:
    `coeff (psiP p) k = (-1)^k * choose p (k + 1)`. -/
theorem coeff_psiP {p : Nat} (hp : p ≥ 1) (k : Nat) :
    coeff (psiP p) k = (-1 : Int) ^ k * (choose p (k + 1) : Int) := by
  -- Shift `(X - 1) * Φ_p(X) = X^p - 1` by `X = 1 - T`: `(-T) * Ψ_p(T) = (1 - T)^p - 1`!
  have hshift := polyCompLinear_congr 1 (-1) (phiP_mul_x_sub_one hp)
  have hlhs := polyCompLinear_mul 1 (-1) [-1, 1] (phiP p)
  have hlin : PolyEq (polyCompLinear 1 (-1) [-1, 1]) [0, -1] := fun j => by
    simp only [polyCompLinear, polyMul, polyScaleInt, polyAddInt]
    cases j with
    | zero => rfl
    | succ j' => cases j' with | zero => rfl | succ j'' => cases j'' with | zero => rfl | succ _ => rfl
  have hrhs1 : PolyEq (polySub (polyMonomial 1 p) [1]) (polyAddInt (polyPow [0, 1] p) [-1]) := by
    intro j; rw [coeff_sub, coeff_add, (polyPow_monomial_one p) j]
    cases j <;> simp <;> omega
  have hrhs_x : PolyEq (polyCompLinear 1 (-1) [0, 1]) [1, -1] := fun j => by
    simp only [polyCompLinear, polyMul, polyScaleInt, polyAddInt]
    cases j with
    | zero => rfl
    | succ j' => cases j' with | zero => rfl | succ j'' => cases j'' with | zero => rfl | succ _ => rfl
  have hrhs_c : PolyEq (polyCompLinear 1 (-1) [-1]) [-1] := fun j => by
    simp only [polyCompLinear, coeff_add]; rw [polyMul_zero_right [1, -1] j]; cases j <;> simp
  have hrhs := polyEq_trans (polyCompLinear_congr 1 (-1) hrhs1)
    (polyEq_trans (polyCompLinear_add 1 (-1) (polyPow [0, 1] p) [-1])
      (polyAdd_congr (polyEq_trans (polyCompLinear_pow 1 (-1) [0, 1] p) (polyPow_congr hrhs_x p)) hrhs_c))
  have hmain : PolyEq (polyMul [0, -1] (psiP p)) (polyAddInt (polyPow [1, -1] p) [-1]) :=
    polyEq_trans (polyMul_congr (polyEq_symm hlin) (polyEq_refl _))
      (polyEq_trans (polyEq_symm hlhs) (polyEq_trans hshift hrhs))
  have hk := hmain (k + 1)
  have hmul_negT : coeff (polyMul [0, -1] (psiP p)) (k + 1) = -coeff (psiP p) k := by
    simp only [polyMul, coeff_add, coeff_scale, Int.zero_mul, Int.zero_add, coeff_cons_succ]
    cases k with
    | zero => simp
    | succ k' => simp
  rw [hmul_negT, coeff_add, coeff_one_sub_pow] at hk
  have h0 : coeff [-1] (k + 1) = 0 := rfl
  rw [h0, Int.add_zero] at hk
  have hpow : (-1 : Int) ^ (k + 1) = -((-1 : Int) ^ k) := by rw [Int.pow_succ]; omega
  rw [hpow, Int.neg_mul] at hk
  omega

/-- **Eisenstein Irreducibility of `Ψ_p(T)`**: any factorization `Ψ_p = A * B` in `ℤ[T]`
    has `polyDeg A = 0 ∨ polyDeg B = 0`. -/
theorem psiP_irred {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) {A B : List Int}
    (h : PolyEq (psiP p) (polyMul A B)) : polyDeg A = 0 ∨ polyDeg B = 0 := by
  have hp1 : p ≥ 1 := by have := hp.1; omega
  have hpsi_lead : coeff (psiP p) (p - 1) = 1 := by
    rw [coeff_psiP hp1 (p - 1), show p - 1 + 1 = p by omega, choose_self]
    have heven : p - 1 = 2 * ((p - 1) / 2) := by omega
    rw [heven, neg_one_pow_two_mul]; rfl
  have hpsi_gt : ∀ k, k > p - 1 → coeff (psiP p) k = 0 := by
    intro k hk; rw [coeff_psiP hp1 k, choose_eq_zero_of_lt (by omega)]; simp
  have hpsi_deg := polyDeg_eq_of_coeff (P := psiP p) (d := p - 1) (by rw [hpsi_lead]; omega) hpsi_gt
  have hAnz : ¬ PolyZero A := by
    intro hAz; apply hpsi_deg.1; intro k
    have hA0 : PolyEq A [] := hAz
    rw [h k, (polyMul_congr hA0 (polyEq_refl B)) k]; rfl
  have hBnz : ¬ PolyZero B := by
    intro hBz; apply hpsi_deg.1; intro k
    have hB0 : PolyEq B [] := hBz
    rw [h k, (polyMul_congr (polyEq_refl A) hB0) k, polyMul_zero_right A k]; rfl
  have hmul_deg := polyDeg_mul hAnz hBnz
  have hcongr := polyDeg_congr h
  have hd_sum : polyDeg A + polyDeg B = p - 1 := by omega
  have hlead_prod : polyLead A * polyLead B = 1 := by
    rw [← hmul_deg.2.2, ← hcongr.2.2, hpsi_deg.2.2, hpsi_lead]
  by_cases hdA0 : polyDeg A = 0
  · exact Or.inl hdA0
  · by_cases hdB0 : polyDeg B = 0
    · exact Or.inr hdB0
    · exfalso
      -- Both polyDeg A ≥ 1 and polyDeg B ≥ 1; neither A nor B is divisible by p (leading coeffs are ±1)
      have hA_nd_lead : ¬ ((p : Int) ∣ coeff A (polyDeg A)) := by
        intro hd; rcases hd with ⟨u, hu⟩
        have h1 : (p : Int) ∣ 1 := ⟨u * polyLead B, by rw [← hlead_prod, ← Int.mul_assoc]; unfold polyLead; rw [hu]⟩
        have := (dvd_int_ofNat_iff p 1).mp h1
        rcases this with ⟨r, hr⟩; have := hp.1
        cases r with | zero => omega | succ r' => have : p * (r' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos _); omega
      have hB_nd_lead : ¬ ((p : Int) ∣ coeff B (polyDeg B)) := by
        intro hd; rcases hd with ⟨u, hu⟩
        have h1 : (p : Int) ∣ 1 := ⟨polyLead A * u, by rw [← hlead_prod, Int.mul_left_comm]; unfold polyLead; rw [hu]⟩
        have := (dvd_int_ofNat_iff p 1).mp h1
        rcases this with ⟨r, hr⟩; have := hp.1
        cases r with | zero => omega | succ r' => have : p * (r' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos _); omega
      rcases exists_least_nat (P := fun i => ¬ ((p : Int) ∣ coeff A i)) hA_nd_lead with ⟨i, hi_le, hi_nd, hi_min⟩
      rcases exists_least_nat (P := fun j => ¬ ((p : Int) ∣ coeff B j)) hB_nd_lead with ⟨j, hj_le, hj_nd, hj_min⟩
      -- p ∤ coeff (polyMul A B) (i + j) = coeff (psiP p) (i + j)
      have hij_nd : ¬ ((p : Int) ∣ coeff (psiP p) (i + j)) := by
        intro hd
        rw [h (i + j), coeff_mul] at hd
        have hcong : listSumInt ((List.range (i + j + 1)).map (fun r => coeff A r * coeff B (i + j - r))) ≡
            coeff A i * coeff B j [MOD p] := by
          have hsum : ∀ (L : List Nat), L.Nodup → (∀ r ∈ L, r ≤ i + j) →
              listSumInt (L.map (fun r => coeff A r * coeff B (i + j - r))) ≡
              if i ∈ L then coeff A i * coeff B j else 0 [MOD p] := by
            intro L hnd hle
            induction L with
            | nil => exact cong_refl p 0
            | cons x xs ihL =>
              rw [List.nodup_cons] at hnd
              have hxle := hle x (by simp)
              simp only [List.map_cons, listSumInt_cons]
              by_cases hx : x = i
              · subst hx
                have hrest := ihL hnd.2 (fun r hr => hle r (by simp [hr])); simp only [hnd.1, ↓reduceIte] at hrest
                simp only [List.mem_cons, true_or, ↓reduceIte, Nat.add_sub_cancel_left]
                simpa [Int.add_zero] using cong_add (cong_refl p (coeff A x * coeff B j)) hrest
              · have hx0 : coeff A x * coeff B (i + j - x) ≡ 0 [MOD p] := by
                  rw [cong_zero_iff_dvd]
                  by_cases hlt : x < i
                  · have hdx : (p : Int) ∣ coeff A x := by
                      by_cases hc : (p : Int) ∣ coeff A x
                      · exact hc
                      · exact absurd hc (hi_min x hlt)
                    rcases hdx with ⟨u, hu⟩; exact ⟨u * coeff B (i + j - x), by rw [hu, Int.mul_assoc]⟩
                  · have hlt2 : i + j - x < j := by omega
                    have hdy : (p : Int) ∣ coeff B (i + j - x) := by
                      by_cases hc : (p : Int) ∣ coeff B (i + j - x)
                      · exact hc
                      · exact absurd hc (hj_min _ hlt2)
                    rcases hdy with ⟨u, hu⟩; exact ⟨coeff A x * u, by rw [hu, Int.mul_left_comm]⟩
                have hmem : (i ∈ x :: xs) ↔ (i ∈ xs) := by simp [Ne.symm hx]
                simp only [hmem]
                simpa [Int.zero_add] using cong_add hx0 (ihL hnd.2 (fun r hr => hle r (by simp [hr])))
          have h1 := hsum (List.range (i + j + 1)) List.nodup_range (fun r hr => by rw [List.mem_range] at hr; omega)
          have hin : i ∈ List.range (i + j + 1) := List.mem_range.mpr (by omega)
          simp only [hin, ↓reduceIte] at h1; exact h1
        have h0 : (p : Int) ∣ coeff A i * coeff B j :=
          (cong_zero_iff_dvd _).mp (cong_trans (cong_symm hcong) ((cong_zero_iff_dvd _).mpr hd))
        rcases prime_dvd_mul_int hp h0 with h1 | h2
        · exact hi_nd h1
        · exact hj_nd h2
      -- Since p ∣ coeff (psiP p) k for all k < p - 1, we MUST have i + j = p - 1!
      have hij_eq : i + j = p - 1 := by
        by_cases hlt : i + j < p - 1
        · exfalso; apply hij_nd
          rw [coeff_psiP hp1 (i + j)]
          have hd := prime_dvd_choose (p := p) (k := i + j + 1) hp (by omega) (by omega)
          rcases (dvd_int_ofNat_iff p (choose p (i + j + 1))).mpr hd with ⟨u, hu⟩
          exact ⟨(-1 : Int) ^ (i + j) * u, by rw [hu, Int.mul_left_comm]⟩
        · omega
      -- Hence i = polyDeg A ≥ 1 and j = polyDeg B ≥ 1, so p ∣ coeff A 0 and p ∣ coeff B 0!
      have hi_pos : 0 < i := by omega
      have hj_pos : 0 < j := by omega
      have hA0 : (p : Int) ∣ coeff A 0 := by
        by_cases hc : (p : Int) ∣ coeff A 0
        · exact hc
        · exact absurd hc (hi_min 0 hi_pos)
      have hB0 : (p : Int) ∣ coeff B 0 := by
        by_cases hc : (p : Int) ∣ coeff B 0
        · exact hc
        · exact absurd hc (hj_min 0 hj_pos)
      have hpsi0 : coeff (psiP p) 0 = (p : Int) := by
        rw [coeff_psiP hp1 0, choose_one]; simp
      have h0eq : coeff (psiP p) 0 = coeff A 0 * coeff B 0 := by
        rw [h 0, coeff_mul]; simp [List.range_succ]
      rcases hA0 with ⟨u, hu⟩
      rcases hB0 with ⟨v, hv⟩
      rw [hpsi0, hu, hv] at h0eq
      have h1 : (p : Int) * 1 = (p : Int) * ((p : Int) * (u * v)) := by
        calc (p : Int) * 1 = (p : Int) := Int.mul_one _
          _ = (p : Int) * u * ((p : Int) * v) := h0eq
          _ = (p : Int) * (u * ((p : Int) * v)) := Int.mul_assoc _ _ _
          _ = (p : Int) * ((p : Int) * (u * v)) := by rw [Int.mul_left_comm u (p : Int) v]
      have hp_ne0 : (p : Int) ≠ 0 := by have := hp.1; omega
      have huv : (p : Int) * (u * v) = 1 := (Int.eq_of_mul_eq_mul_left hp_ne0 h1).symm
      have hd1 : (p : Int) ∣ 1 := ⟨u * v, huv.symm⟩
      rcases (dvd_int_ofNat_iff p 1).mp hd1 with ⟨r, hr⟩
      have := hp.1
      cases r with | zero => omega | succ r' => have : p * (r' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos _); omega

/-- Degree is preserved under `polyShiftOneSub` (for any nonzero polynomial). -/
theorem polyDeg_shiftOneSub_le (P : List Int) (n : Nat) (h : ∀ k, k > n → coeff P k = 0) :
    ∀ k, k > n → coeff (polyShiftOneSub P) k = 0 := by
  have hlen : ∀ (L : List Int), ∀ k, k ≥ L.length → coeff (polyCompLinear 1 (-1) L) k = 0 := by
    intro L
    induction L with
    | nil => intro k _; rfl
    | cons a ps ih =>
      intro k hk
      simp only [polyCompLinear, coeff_add, coeff_mul]
      have h0 : coeff [a] k = 0 := by
        cases k with | zero => simp at hk | succ _ => rfl
      rw [h0, Int.zero_add]
      have hsum0 : ∀ (M : List Nat),
          listSumInt (M.map (fun i => coeff [1, -1] i * coeff (polyCompLinear 1 (-1) ps) (k - i))) = 0 := by
        intro M
        induction M with
        | nil => rfl
        | cons x xs ihM =>
          simp only [List.map_cons, listSumInt_cons, ihM, Int.add_zero]
          cases x with
          | zero => rw [ih (k - 0) (by simp at hk; omega), Int.mul_zero]
          | succ x' =>
            cases x' with
            | zero => rw [ih (k - 1) (by simp at hk; omega), Int.mul_zero]
            | succ _ => simp
      exact hsum0 _
  have htr := polyCompLinear_congr 1 (-1) (polyTrim_eq P)
  intro k hk
  unfold polyShiftOneSub
  rw [← htr k]
  apply hlen (polyTrim P) k
  by_cases hz : PolyZero P
  · rw [(polyTrim_eq_nil_iff P).mpr hz]; simp
  · have hdle : polyDeg P ≤ n := by
      by_cases hle : polyDeg P ≤ n
      · exact hle
      · exfalso; exact polyLead_ne_zero hz (h (polyDeg P) (by omega))
    have hne : polyTrim P ≠ [] := fun h0 => hz ((polyTrim_eq_nil_iff P).mp h0)
    cases ht : polyTrim P with
    | nil => exact absurd ht hne
    | cons _ _ => unfold polyDeg at hdle; rw [ht] at hdle; simp at hdle ⊢; omega

theorem polyDeg_shiftOneSub (P : List Int) : polyDeg (polyShiftOneSub P) = polyDeg P := by
  by_cases hz : PolyZero P
  · have hsz : PolyZero (polyShiftOneSub P) := fun k => by
      have := (polyCompLinear_congr 1 (-1) (show PolyEq P [] from hz)) k
      exact this
    unfold polyDeg
    rw [(polyTrim_eq_nil_iff P).mpr hz, (polyTrim_eq_nil_iff _).mpr hsz]
  · have h1 : polyDeg (polyShiftOneSub P) ≤ polyDeg P := by
      by_cases hle : polyDeg (polyShiftOneSub P) ≤ polyDeg P
      · exact hle
      · exfalso
        have hsnz : ¬ PolyZero (polyShiftOneSub P) := by
          intro hsz; apply hz
          have hinv := polyShiftOneSub_invol P
          intro k; rw [← hinv k]
          exact (polyCompLinear_congr 1 (-1) (show PolyEq (polyShiftOneSub P) [] from hsz)) k
        exact polyLead_ne_zero hsnz (polyDeg_shiftOneSub_le P (polyDeg P) (fun k hk => coeff_eq_zero_of_gt_deg hk) _ (by omega))
    have h2 : polyDeg P ≤ polyDeg (polyShiftOneSub P) := by
      have hinv := (polyDeg_congr (polyShiftOneSub_invol P)).2.1
      rw [← hinv]
      by_cases hle : polyDeg (polyShiftOneSub (polyShiftOneSub P)) ≤ polyDeg (polyShiftOneSub P)
      · exact hle
      · exfalso
        have hnnz : ¬ PolyZero (polyShiftOneSub (polyShiftOneSub P)) :=
          fun h0 => hz ((polyDeg_congr (polyShiftOneSub_invol P)).1.mp h0)
        exact polyLead_ne_zero hnnz (polyDeg_shiftOneSub_le (polyShiftOneSub P) (polyDeg (polyShiftOneSub P))
          (fun k hk => coeff_eq_zero_of_gt_deg hk) _ (by omega))
    omega

/-- Irreducibility of `Φ_p(X)` in `ℤ[X]`. -/
theorem phiP_irred {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) {A B : List Int}
    (h : PolyEq (phiP p) (polyMul A B)) : polyDeg A = 0 ∨ polyDeg B = 0 := by
  have hs : PolyEq (psiP p) (polyMul (polyShiftOneSub A) (polyShiftOneSub B)) :=
    polyEq_trans (polyCompLinear_congr 1 (-1) h) (polyCompLinear_mul 1 (-1) A B)
  rcases psiP_irred hp hodd hs with h1 | h2
  · left; rwa [polyDeg_shiftOneSub] at h1
  · right; rwa [polyDeg_shiftOneSub] at h2

/-- **Primality of `Φ_p(X)` in `ℤ[X]`**: for any odd prime `p`,
    if `Φ_p(X) ∣ A(X) * B(X)` in `ℤ[X]`, then `Φ_p(X) ∣ A(X)` or `Φ_p(X) ∣ B(X)`. -/
theorem phiP_prime {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) {A B : List Int}
    (h : PolyDvd (phiP p) (polyMul A B)) : PolyDvd (phiP p) A ∨ PolyDvd (phiP p) B := by
  have hp1 : p ≥ 1 := by have := hp.1; omega
  have hphi_deg := phiP_deg_lead hp1
  have hphi_prim : PolyPrimitive (phiP p) := monic_primitive hphi_deg.2.2
  -- Ideal predicate: D is a nonzero linear combination S * Φ_p + T * A
  let InIdeal := fun (d : Nat) =>
    ∃ (S T : List Int), ¬ PolyZero (polyAddInt (polyMul S (phiP p)) (polyMul T A)) ∧
      polyDeg (polyAddInt (polyMul S (phiP p)) (polyMul T A)) = d
  -- Nonempty: Φ_p = [1] * Φ_p + [] * A has degree p - 1
  have hex : InIdeal (p - 1) := by
    refine ⟨[1], [], ?_, ?_⟩
    · intro hz; apply hphi_deg.1; intro k
      have := hz k; rw [coeff_add, polyMul_one_left (phiP p) k, polyMul_zero_left A k, coeff_nil] at this; omega
    · have heq : PolyEq (polyAddInt (polyMul [1] (phiP p)) (polyMul [] A)) (phiP p) := fun k => by
        rw [coeff_add, polyMul_one_left (phiP p) k, polyMul_zero_left A k, coeff_nil, Int.add_zero]
      rw [(polyDeg_congr heq).2.1, hphi_deg.2.1]
  -- Pick minimal degree d0 (using Classical.decPred)
  classical
  rcases exists_least_nat (P := InIdeal) hex with ⟨d0, _, ⟨S, T, hD_nz, hD_deg⟩, hd0_min⟩
  let D := polyAddInt (polyMul S (phiP p)) (polyMul T A)
  -- Any G in the ideal is pseudo-divisible by D with zero remainder!
  have hD_pseudo_dvd : ∀ (U V : List Int),
      let G := polyAddInt (polyMul U (phiP p)) (polyMul V A)
      ∃ c : Int, c ≠ 0 ∧ PolyDvd D (polyScaleInt c G) := by
    intro U V G
    rcases pseudo_div D hD_nz G with ⟨c, Q, R, hc_ne, hQR, hR⟩
    by_cases hRz : PolyZero R
    · refine ⟨c, hc_ne, Q, fun k => ?_⟩
      rw [hQR k, coeff_add, hRz k, Int.add_zero]
    · exfalso
      have hRlt : polyDeg R < polyDeg D := by
        rcases hR with h0 | hlt
        · exact absurd h0 hRz
        · exact hlt
      -- R = c * G - Q * D = (c*U - Q*S) * Φ_p + (c*V - Q*T) * A is ALSO in the ideal with deg < d0!
      let U' := polySub (polyScaleInt c U) (polyMul Q S)
      let V' := polySub (polyScaleInt c V) (polyMul Q T)
      have hReq : PolyEq R (polyAddInt (polyMul U' (phiP p)) (polyMul V' A)) := by
        have h1 : PolyEq (polyMul U' (phiP p))
            (polySub (polyScaleInt c (polyMul U (phiP p))) (polyMul Q (polyMul S (phiP p)))) :=
          polyEq_trans (polyMul_sub_right _ _ _)
            (polySub_congr (polyMul_scale_left c U (phiP p)) (polyMul_assoc Q S (phiP p)))
        have h2 : PolyEq (polyMul V' A)
            (polySub (polyScaleInt c (polyMul V A)) (polyMul Q (polyMul T A))) :=
          polyEq_trans (polyMul_sub_right _ _ _)
            (polySub_congr (polyMul_scale_left c V A) (polyMul_assoc Q T A))
        have hQD : PolyEq (polyMul D Q)
            (polyAddInt (polyMul Q (polyMul S (phiP p))) (polyMul Q (polyMul T A))) :=
          polyEq_trans (polyMul_comm D Q) (polyMul_add_left Q (polyMul S (phiP p)) (polyMul T A))
        intro k
        have hqk := hQR k
        rw [coeff_scale, coeff_add, coeff_add, hQD k, coeff_add] at hqk
        rw [coeff_add, h1 k, h2 k, coeff_sub, coeff_sub, coeff_scale, coeff_scale, Int.mul_add] at *
        omega
      have hRlt_d0 : polyDeg R < d0 := by dsimp [D] at hRlt; omega
      exact hd0_min (polyDeg R) hRlt_d0 ⟨U', V', fun h0 => hRz ((polyDeg_congr hReq).1.mpr h0),
        (polyDeg_congr hReq).2.1.symm⟩
  -- Apply to Φ_p = [1] * Φ_p + [] * A
  rcases hD_pseudo_dvd [1] [] with ⟨c1, hc1_ne, hD_phi⟩
  have hphi_eq1 : PolyEq (polyAddInt (polyMul [1] (phiP p)) (polyMul [] A)) (phiP p) := fun k => by
    rw [coeff_add, polyMul_one_left (phiP p) k, polyMul_zero_left A k, coeff_nil, Int.add_zero]
  have hD_phi' : PolyDvd D (polyScaleInt c1 (phiP p)) :=
    polyDvd_congr (polyScale_congr c1 hphi_eq1) hD_phi
  -- Extract primitive part D0 of D
  rcases primitive_part_of_nonzero hD_nz with ⟨g, D0, hg_pos, hD0_prim, hDeq⟩
  have hD0_dvd_cphi : PolyDvd D0 (polyScaleInt c1 (phiP p)) := by
    rcases hD_phi' with ⟨Q, hQ⟩
    refine ⟨polyScaleInt (g : Int) Q, fun k => ?_⟩
    rw [hQ k, (polyMul_congr hDeq (polyEq_refl Q)) k, (polyMul_scale_left (g : Int) D0 Q) k,
        (polyMul_scale_right (g : Int) D0 Q) k]
  have hD0_dvd_phi : PolyDvd D0 (phiP p) :=
    primitive_cancel_const hD0_prim c1.natAbs c1 (phiP p) rfl hc1_ne hD0_dvd_cphi
  rcases hD0_dvd_phi with ⟨U, hU⟩
  rcases phiP_irred hp hodd hU with hD0_deg0 | hU_deg0
  · -- Case 1: polyDeg D0 = 0 → D is a nonzero constant c0! So Φ_p ∣ B!
    right
    have hD0_nz : ¬ PolyZero D0 := fun h0 => hD_nz (fun k => by rw [hDeq k, coeff_scale, h0 k, Int.mul_zero])
    have hD_deg0 : polyDeg D = 0 := by
      have hsc : ∀ k, k > 0 → coeff D k = 0 := fun k hk => by
        rw [hDeq k, coeff_scale, coeff_eq_zero_of_gt_deg (P := D0) (by omega), Int.mul_zero]
      exact (polyDeg_eq_of_coeff (P := D) (d := 0) (by
        rw [hDeq 0, coeff_scale]
        intro h0
        rcases Int.mul_eq_zero.mp h0 with h1 | h2
        · omega
        · exact polyLead_ne_zero hD0_nz (by unfold polyLead; rw [hD0_deg0]; exact h2)) hsc).2.1
    let c0 := coeff D 0
    have hc0_ne : c0 ≠ 0 := by
      have := polyLead_ne_zero hD_nz; unfold polyLead at this; rw [hD_deg0] at this; exact this
    have hD_const : PolyEq D [c0] := fun k => by
      cases k with
      | zero => rfl
      | succ k' => exact coeff_eq_zero_of_gt_deg (by omega)
    -- c0 * B = (S * B) * Φ_p + T * (A * B), so Φ_p ∣ c0 * B, hence Φ_p ∣ B!
    have hphi_c0B : PolyDvd (phiP p) (polyScaleInt c0 B) := by
      have h1 : PolyDvd (phiP p) (polyMul (polyMul S (phiP p)) B) :=
        polyDvd_mul_right (polyDvd_mul_left S (polyDvd_refl (phiP p))) B
      have h2 : PolyDvd (phiP p) (polyMul (polyMul T A) B) :=
        polyDvd_congr (polyEq_symm (polyMul_assoc T A B)) (polyDvd_mul_left T h)
      have hsum := polyDvd_add h1 h2
      apply polyDvd_congr _ hsum
      have hmulD := polyEq_trans (polyEq_symm (polyMul_add_right (polyMul S (phiP p)) (polyMul T A) B))
        (polyMul_congr hD_const (polyEq_refl B))
      refine polyEq_trans hmulD (fun k => ?_)
      simp only [polyMul, coeff_add, coeff_scale]
      cases k <;> simp
    exact primitive_cancel_const hphi_prim c0.natAbs c0 B rfl hc0_ne hphi_c0B
  · -- Case 2: polyDeg U = 0 → U is ±1, so Φ_p ∣ D, and D ∣ c2 * A, so Φ_p ∣ A!
    left
    have hUnz : ¬ PolyZero U := fun h0 => hphi_deg.1 (fun k => by
      have hU0 : PolyEq U [] := h0
      rw [hU k, (polyMul_congr (polyEq_refl D0) hU0) k, polyMul_zero_right D0 k]; rfl)
    have hD0_nz : ¬ PolyZero D0 := fun h0 => hphi_deg.1 (fun k => by
      have hD00 : PolyEq D0 [] := h0
      rw [hU k, (polyMul_congr hD00 (polyEq_refl U)) k]; rfl)
    have hlead := (polyDeg_mul hD0_nz hUnz).2.2
    rw [← (polyDeg_congr hU).2.2, hphi_deg.2.2] at hlead
    let u0 := coeff U 0
    have hu0_pm : u0 = 1 ∨ u0 = -1 := by
      have hu0_eq : u0 = polyLead U := by unfold polyLead; rw [hU_deg0]
      rw [← hu0_eq] at hlead
      have : polyLead D0 * u0 = 1 := hlead.symm
      have habs : (polyLead D0).natAbs * u0.natAbs = 1 := by
        have := congrArg Int.natAbs this; rw [Int.natAbs_mul] at this; exact this
      have hu1 : u0.natAbs = 1 := Nat.eq_one_of_mul_eq_one_left habs
      omega
    have hU_const : PolyEq U [u0] := fun k => by
      cases k with | zero => rfl | succ k' => exact coeff_eq_zero_of_gt_deg (by omega)
    have hphi_dvd_D0 : PolyDvd (phiP p) D0 := by
      refine ⟨[u0], fun k => ?_⟩
      have h1 := (polyMul_congr hU (polyEq_refl [u0])) k
      rw [(polyMul_assoc D0 U [u0]) k] at h1
      have hU2 : PolyEq (polyMul U [u0]) [1] := by
        have hm := polyMul_congr hU_const (polyEq_refl [u0])
        intro j; rw [hm j]; simp only [polyMul, coeff_add, coeff_scale]
        cases j with
        | zero => rcases hu0_pm with h1 | h1 <;> simp [h1]
        | succ j' => cases j' <;> simp
      rw [(polyMul_congr (polyEq_refl D0) hU2) k, polyMul_one_right D0 k] at h1
      exact h1.symm
    have hphi_dvd_D : PolyDvd (phiP p) D :=
      polyDvd_congr (polyEq_symm hDeq) (polyDvd_scale (g : Int) hphi_dvd_D0)
    rcases hD_pseudo_dvd [] [1] with ⟨c2, hc2_ne, hD_A⟩
    have hA_eq1 : PolyEq (polyAddInt (polyMul [] (phiP p)) (polyMul [1] A)) A := fun k => by
      rw [coeff_add, polyMul_zero_left (phiP p) k, polyMul_one_left A k, coeff_nil, Int.zero_add]
    have hphi_cA : PolyDvd (phiP p) (polyScaleInt c2 A) :=
      polyDvd_trans hphi_dvd_D (polyDvd_congr (polyScale_congr c2 hA_eq1) hD_A)
    exact primitive_cancel_const hphi_prim c2.natAbs c2 A rfl hc2_ne hphi_cA

/-! ### Section 6: `T^N`-Cancellation Lemma Modulo `Ψ_p(T)` -/

/-- If `Ψ_p(T) ∣ T^N * V(T)` in `ℤ[T]`, then `Ψ_p(T) ∣ V(T)`, and hence `p ∣ V(0)`! -/
theorem cancel_T_pow_dvd_psiP {p : Nat} (hp : IsPrime p) (N : Nat) :
    ∀ V : List Int, PolyDvd (psiP p) (polyMul (polyMonomial 1 N) V) →
      PolyDvd (psiP p) V := by
  have hp1 : p ≥ 1 := by have := hp.1; omega
  have hpsi0 : coeff (psiP p) 0 = (p : Int) := by
    rw [coeff_psiP hp1 0, choose_one]; simp
  induction N with
  | zero =>
    intro V hd
    apply polyDvd_congr _ hd
    exact polyMul_one_left V
  | succ k ih =>
    intro V hd
    rcases hd with ⟨W, hW⟩
    -- Evaluate at T = 0: coeff (T^(k+1) * V) 0 = 0 = p * coeff W 0 → coeff W 0 = 0!
    have h0 := hW 0
    have hlhs0 : coeff (polyMul (polyMonomial 1 (k + 1)) V) 0 = 0 := by
      rw [coeff_mul]; simp [List.range_succ, coeff_monomial]
    have hrhs0 : coeff (polyMul (psiP p) W) 0 = (p : Int) * coeff W 0 := by
      rw [coeff_mul]; simp [List.range_succ, hpsi0]
    rw [hlhs0, hrhs0] at h0
    have hp_ne0 : (p : Int) ≠ 0 := by have := hp.1; omega
    have hW0 : coeff W 0 = 0 := by
      have : (p : Int) * coeff W 0 = (p : Int) * 0 := by rw [Int.mul_zero]; exact h0.symm
      exact Int.eq_of_mul_eq_mul_left hp_ne0 this
    -- Write W = 0 :: W'
    let W' := W.tail
    have hW_eq : PolyEq W (polyMul [0, 1] W') := by
      intro j
      have hm : coeff (polyMul [0, 1] W') j = coeff (0 :: W') j := by
        simp only [polyMul, coeff_add, coeff_scale, Int.zero_mul, Int.zero_add]
        cases j with | zero => rfl | succ j' => simp only [coeff_cons_succ, coeff_add, coeff_scale, Int.one_mul]; cases j' <;> simp
      rw [hm]
      cases W with
      | nil => cases j <;> rfl
      | cons w ws =>
        cases j with
        | zero => exact hW0
        | succ j' => rfl
    -- Cancel T from T * (T^k * V) = T * (Ψ_p * W')
    have hstep : PolyDvd (psiP p) (polyMul (polyMonomial 1 k) V) := by
      refine ⟨W', fun j => ?_⟩
      have hj := hW (j + 1)
      have h1 : coeff (polyMul (polyMonomial 1 (k + 1)) V) (j + 1) =
          coeff (polyMul (polyMonomial 1 k) V) j := by
        have hmk : PolyEq (polyMonomial 1 (k + 1)) (polyMul [0, 1] (polyMonomial 1 k)) := by
          have := polyMonomial_mul 1 1 1 k
          rw [Int.one_mul, Nat.add_comm] at this
          exact polyEq_symm this
        rw [(polyMul_congr hmk (polyEq_refl V)) (j + 1), (polyMul_assoc [0, 1] (polyMonomial 1 k) V) (j + 1)]
        simp only [polyMul, coeff_add, coeff_scale, Int.zero_mul, Int.zero_add, coeff_cons_succ]
        cases j <;> simp
      have h2 : coeff (polyMul (psiP p) W) (j + 1) = coeff (polyMul (psiP p) W') j := by
        rw [(polyMul_congr (polyEq_refl (psiP p)) hW_eq) (j + 1),
            (polyEq_symm (polyMul_assoc (psiP p) [0, 1] W')) (j + 1),
            (polyMul_congr (polyMul_comm (psiP p) [0, 1]) (polyEq_refl W')) (j + 1),
            (polyMul_assoc [0, 1] (psiP p) W') (j + 1)]
        simp only [polyMul, coeff_add, coeff_scale, Int.zero_mul, Int.zero_add, coeff_cons_succ]
        cases j <;> simp
      rw [h1, h2] at hj
      exact hj
    exact ih V hstep

theorem dvd_coeff_zero_of_psiP_dvd {p : Nat} (hp : IsPrime p) {V : List Int}
    (h : PolyDvd (psiP p) V) : (p : Int) ∣ coeff V 0 := by
  rcases h with ⟨Q, hQ⟩
  have hp1 : p ≥ 1 := by have := hp.1; omega
  have hpsi0 : coeff (psiP p) 0 = (p : Int) := by
    rw [coeff_psiP hp1 0, choose_one]; simp
  have h0 := hQ 0
  rw [coeff_mul] at h0
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
             listSumInt_cons, listSumInt_nil, Int.add_zero, Nat.sub_zero, hpsi0] at h0
  exact ⟨coeff Q 0, h0⟩

end A309012
