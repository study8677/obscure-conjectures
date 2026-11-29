/-
  A309012/Chebyshev.lean
  ======================
  Chebyshev polynomials of the second kind `S_d(u)` in `ℤ[u]`, the Cassini/Sturm
  interlacing identity `S_d^2 - S_{d-1} S_{d+1} = 1`, palindromic Laurent lift
  `Y^n A(Y + Y^{-1})`, descent from `Φ_p(Y^2)` to `S_p(u)`, and pure-integer
  dyadic bisection proving `S_p(u) ∤ ((4 - u^2)^L * ∏ S_{d_i}(u) + c)` for `c ≥ 1`.
-/
import A309012.PolyRing

namespace A309012

/-! ### Section 1: Chebyshev Polynomials `S_d(u)` and Cassini Identity -/

/-- Chebyshev polynomials of the second kind: `S_0 = 0`, `S_1 = 1`, `S_{n+2}(u) = u S_{n+1}(u) - S_n(u)`. -/
def chebS : Nat → List Int
  | 0 => []
  | 1 => [1]
  | n + 2 => polySub (polyMul [0, 1] (chebS (n + 1))) (chebS n)

theorem coeff_mul_X (P : List Int) (k : Nat) :
    coeff (polyMul [0, 1] P) k = if k = 0 then 0 else coeff P (k - 1) := by
  have h1 : PolyEq [0, 1] (polyMonomial 1 1) := fun _ => rfl
  rw [(polyMul_congr h1 (polyEq_refl P)) k, polyMul_comm _ P k, coeff_mul_monomial]
  cases k with
  | zero => simp
  | succ k' => simp

theorem chebS_coeff_gt : ∀ (d k : Nat), k ≥ d → coeff (chebS d) k = 0 := by
  intro d
  suffices h : ∀ (n : Nat), (∀ k ≥ n, coeff (chebS n) k = 0) ∧ (∀ k ≥ n + 1, coeff (chebS (n + 1)) k = 0) by
    exact (h d).1
  intro n
  induction n with
  | zero =>
    constructor
    · intro k _; rfl
    · intro k hk; cases k with | zero => omega | succ _ => rfl
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    intro k hk
    simp only [chebS, coeff_sub, coeff_mul_X]
    have hkne : k ≠ 0 := by omega
    simp only [hkne, ↓reduceIte]
    rw [ih.2 (k - 1) (by omega), ih.1 k (by omega)]; rfl

theorem chebS_coeff_top : ∀ (d : Nat), d ≥ 1 → coeff (chebS d) (d - 1) = 1 := by
  intro d hd
  suffices h : ∀ (n : Nat), coeff (chebS (n + 1)) n = 1 by
    have := h (d - 1)
    rwa [show d - 1 + 1 = d by omega] at this
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [chebS, coeff_sub, coeff_mul_X]
    have hne : m + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel, ih, chebS_coeff_gt m (m + 1) (by omega)]
    rfl

theorem chebS_deg_lead {d : Nat} (hd : d ≥ 1) :
    ¬ PolyZero (chebS d) ∧ polyDeg (chebS d) = d - 1 ∧ polyLead (chebS d) = 1 := by
  have htop := chebS_coeff_top d hd
  have h := polyDeg_eq_of_coeff (P := chebS d) (d := d - 1) (by rw [htop]; omega)
    (fun k hk => chebS_coeff_gt d k (by omega))
  exact ⟨h.1, h.2.1, h.2.2.trans htop⟩

theorem chebS_eval_two (d : Nat) : polyEvalInt (chebS d) 2 = (d : Int) := by
  suffices h : ∀ n, polyEvalInt (chebS n) 2 = (n : Int) ∧ polyEvalInt (chebS (n + 1)) 2 = ((n + 1 : Nat) : Int) by
    exact (h d).1
  intro n
  induction n with
  | zero => simp [chebS, polyEvalInt]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    simp only [chebS, polyEvalInt_sub, polyEvalInt_mul, polyEvalInt, ih.1, ih.2]
    omega

theorem chebS_eval_zero_two : polyEvalInt (chebS 2) 0 = 0 := by
  simp [chebS, polySub, polyAddInt, polyNeg, polyMul, polyScaleInt, polyEvalInt]

/-- **Cassini/Sturm Interlacing Identity** in `ℤ[u]`:
    for all `d ≥ 1`, `S_d(u)^2 - S_{d-1}(u) * S_{d+1}(u) = 1`. -/
theorem chebS_cassini (d : Nat) (hd : d ≥ 1) :
    PolyEq (polySub (polyMul (chebS d) (chebS d)) (polyMul (chebS (d - 1)) (chebS (d + 1)))) [1] := by
  suffices h : ∀ n, PolyEq (polySub (polyMul (chebS (n + 1)) (chebS (n + 1)))
      (polyMul (chebS n) (chebS (n + 2)))) [1] by
    have := h (d - 1)
    rwa [show d - 1 + 1 = d by omega, show d - 1 + 2 = d + 1 by omega] at this
  intro n
  induction n with
  | zero =>
    intro k
    simp only [chebS, coeff_sub]
    rw [polyMul_one_left [1] k, polyMul_zero_left _ k]
    simp
  | succ m ih =>
    -- S_{m+2}^2 - S_{m+1} * S_{m+3} = S_{m+2}^2 - S_{m+1} * (X * S_{m+2} - S_{m+1})
    --   = S_{m+1}^2 + S_{m+2} * (S_{m+2} - X * S_{m+1}) = S_{m+1}^2 - S_{m+2} * S_m = 1!
    let Sm := chebS m
    let Sm1 := chebS (m + 1)
    let Sm2 := chebS (m + 2)
    have hrec2 : PolyEq (polySub Sm2 (polyMul [0, 1] Sm1)) (polyNeg Sm) := fun k => by
      change coeff (polySub (polySub (polyMul [0, 1] Sm1) Sm) (polyMul [0, 1] Sm1)) k = coeff (polyNeg Sm) k
      rw [coeff_sub, coeff_sub, coeff_neg]; omega
    have hrec3 : chebS (m + 3) = polySub (polyMul [0, 1] Sm2) Sm1 := rfl
    rw [hrec3]
    have hstep1 : PolyEq (polyMul Sm1 (polySub (polyMul [0, 1] Sm2) Sm1))
        (polySub (polyMul Sm2 (polyMul [0, 1] Sm1)) (polyMul Sm1 Sm1)) := by
      have ha := polyMul_sub_left Sm1 (polyMul [0, 1] Sm2) Sm1
      have hb : PolyEq (polyMul Sm1 (polyMul [0, 1] Sm2)) (polyMul Sm2 (polyMul [0, 1] Sm1)) :=
        polyEq_trans (polyEq_symm (polyMul_assoc Sm1 [0, 1] Sm2))
          (polyEq_trans (polyMul_congr (polyMul_comm Sm1 [0, 1]) (polyEq_refl Sm2))
            (polyMul_comm (polyMul [0, 1] Sm1) Sm2))
      exact polyEq_trans ha (polySub_congr hb (polyEq_refl _))
    have hstep2 : PolyEq (polySub (polyMul Sm2 Sm2) (polyMul Sm2 (polyMul [0, 1] Sm1)))
        (polyNeg (polyMul Sm Sm2)) := by
      have ha := polyEq_symm (polyMul_sub_left Sm2 Sm2 (polyMul [0, 1] Sm1))
      have hb := polyMul_congr (polyEq_refl Sm2) hrec2
      have hc : PolyEq (polyMul Sm2 (polyNeg Sm)) (polyNeg (polyMul Sm Sm2)) := by
        unfold polyNeg
        exact polyEq_trans (polyMul_scale_right (-1) Sm2 Sm) (polyScale_congr (-1) (polyMul_comm Sm2 Sm))
      exact polyEq_trans ha (polyEq_trans hb hc)
    intro k
    have h1 := hstep1 k
    have h2 := hstep2 k
    have hih := ih k
    dsimp only [Sm, Sm1, Sm2] at h1 h2
    rw [show m + 1 + 1 = m + 2 from rfl] at h1 h2 hih ⊢
    rw [coeff_sub, h1, coeff_sub]
    rw [coeff_sub, coeff_neg] at h2
    rw [coeff_sub] at hih
    omega

/-! ### Section 2: Substitution `X = Y^2` and Palindromic Lift `Y^n A(Y + Y^{-1})` -/

/-- Substitute `X = Y^2` into `P(X)`: `P(Y^2)`. -/
def polyCompSq : List Int → List Int
  | [] => []
  | c :: cs => c :: 0 :: polyCompSq cs

theorem coeff_compSq (P : List Int) (k : Nat) :
    coeff (polyCompSq P) k = if k % 2 = 0 then coeff P (k / 2) else 0 := by
  induction P generalizing k with
  | nil => simp [polyCompSq]
  | cons a ps ih =>
    cases k with
    | zero => simp [polyCompSq]
    | succ k' =>
      cases k' with
      | zero => simp [polyCompSq]
      | succ k'' =>
        simp only [polyCompSq, coeff_cons_succ, ih k'']
        have hmod : (k'' + 2) % 2 = k'' % 2 := by omega
        have hdiv : (k'' + 2) / 2 = k'' / 2 + 1 := by omega
        rw [hmod, hdiv]
        split
        · rfl
        · rfl

theorem polyCompSq_congr {P Q : List Int} (h : PolyEq P Q) :
    PolyEq (polyCompSq P) (polyCompSq Q) := fun k => by
  rw [coeff_compSq, coeff_compSq]
  split
  · exact h (k / 2)
  · rfl

theorem polyCompSq_add (P Q : List Int) :
    PolyEq (polyCompSq (polyAddInt P Q)) (polyAddInt (polyCompSq P) (polyCompSq Q)) := fun k => by
  rw [coeff_add, coeff_compSq, coeff_compSq, coeff_compSq, coeff_add]
  split <;> simp

theorem polyCompSq_scale (c : Int) (P : List Int) :
    PolyEq (polyCompSq (polyScaleInt c P)) (polyScaleInt c (polyCompSq P)) := fun k => by
  rw [coeff_scale, coeff_compSq, coeff_compSq, coeff_scale]
  split <;> simp

theorem polyCompSq_sub (P Q : List Int) :
    PolyEq (polyCompSq (polySub P Q)) (polySub (polyCompSq P) (polyCompSq Q)) := fun k => by
  rw [coeff_sub, coeff_compSq, coeff_compSq, coeff_compSq, coeff_sub]
  split <;> simp

theorem polyCompSq_mul (P Q : List Int) :
    PolyEq (polyCompSq (polyMul P Q)) (polyMul (polyCompSq P) (polyCompSq Q)) := by
  induction P with
  | nil => exact polyEq_refl []
  | cons a ps ih =>
    simp only [polyMul]
    have h1 := polyCompSq_add (polyScaleInt a Q) (0 :: polyMul ps Q)
    have h2 := polyCompSq_scale a Q
    have h3 : PolyEq (polyCompSq (0 :: polyMul ps Q)) (0 :: 0 :: polyMul (polyCompSq ps) (polyCompSq Q)) := fun k => by
      cases k with
      | zero => rfl
      | succ k' =>
        cases k' with
        | zero => rfl
        | succ k'' => exact ih k''
    have hlhs := polyEq_trans h1 (polyAdd_congr h2 h3)
    -- Compare with polyMul (a :: 0 :: polyCompSq ps) (polyCompSq Q)
    simp only [polyCompSq, polyMul]
    intro k
    rw [hlhs k, coeff_add, coeff_add]
    congr 1
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [coeff_cons_succ, coeff_add, coeff_scale, Int.zero_mul, Int.zero_add]

theorem polyCompSq_monomial (c : Int) (n : Nat) :
    PolyEq (polyCompSq (polyMonomial c n)) (polyMonomial c (2 * n)) := fun k => by
  rw [coeff_compSq, coeff_monomial, coeff_monomial]
  by_cases h : k = 2 * n
  · subst h; simp
  · by_cases hm : k % 2 = 0
    · have hne : k / 2 ≠ n := by omega
      simp [h, hm, hne]
    · simp [h, hm]

theorem polyCompSq_listProd (Ps : List (List Int)) :
    PolyEq (polyCompSq (polyListProd Ps)) (polyListProd (Ps.map polyCompSq)) := by
  induction Ps with
  | nil => intro k; cases k with | zero => rfl | succ k' => cases k' <;> rfl
  | cons P Ps ih =>
    simp only [polyListProd, List.map_cons]
    exact polyEq_trans (polyCompSq_mul P (polyListProd Ps)) (polyMul_congr (polyEq_refl _) ih)

/-- Palindromic lift `Y^n * A(Y + Y^{-1})` for a polynomial `A` of degree `≤ n`. -/
def polyLiftCheb : Nat → List Int → List Int
  | _, [] => []
  | 0, c :: _ => [c]
  | n + 1, c :: cs => polyAddInt (polyMonomial c (n + 1)) (polyMul [1, 0, 1] (polyLiftCheb n cs))

theorem polyLiftCheb_zero (n : Nat) {A : List Int} (h : ∀ k ≤ n, coeff A k = 0) :
    PolyEq (polyLiftCheb n A) [] := by
  induction n generalizing A with
  | zero =>
    cases A with
    | nil => exact polyEq_refl []
    | cons a _ =>
      have ha : a = 0 := h 0 (Nat.le_refl 0)
      intro k; cases k with | zero => exact ha | succ _ => rfl
  | succ m ih =>
    cases A with
    | nil => exact polyEq_refl []
    | cons a as =>
      have ha : a = 0 := h 0 (Nat.zero_le _)
      have has := ih (A := as) (fun k hk => h (k + 1) (by omega))
      simp only [polyLiftCheb, ha]
      intro k
      rw [coeff_add, coeff_monomial, (polyMul_congr (polyEq_refl [1, 0, 1]) has) k, polyMul_zero_right]
      simp

theorem polyLiftCheb_congr (n : Nat) {A B : List Int} (h : PolyEq A B) :
    PolyEq (polyLiftCheb n A) (polyLiftCheb n B) := by
  induction n generalizing A B with
  | zero =>
    cases A with
    | nil =>
      cases B with
      | nil => exact polyEq_refl []
      | cons b _ =>
        have hb : b = 0 := (h 0).symm
        intro k; cases k with | zero => exact hb.symm | succ _ => rfl
    | cons a _ =>
      cases B with
      | nil =>
        have ha : a = 0 := h 0
        intro k; cases k with | zero => exact ha | succ _ => rfl
      | cons b _ =>
        have hab : a = b := h 0
        intro k; cases k with | zero => exact hab | succ _ => rfl
  | succ m ih =>
    cases A with
    | nil =>
      exact polyEq_symm (polyLiftCheb_zero (m + 1) (fun k _ => (h k).symm))
    | cons a as =>
      cases B with
      | nil =>
        exact polyLiftCheb_zero (m + 1) (fun k _ => h k)
      | cons b bs =>
        have hab : a = b := h 0
        have hbs := ih (A := as) (B := bs) (fun k => h (k + 1))
        simp only [polyLiftCheb, hab]
        exact polyAdd_congr (polyEq_refl _) (polyMul_congr (polyEq_refl [1, 0, 1]) hbs)

theorem polyLiftCheb_add (n : Nat) (A B : List Int) :
    PolyEq (polyLiftCheb n (polyAddInt A B)) (polyAddInt (polyLiftCheb n A) (polyLiftCheb n B)) := by
  induction n generalizing A B with
  | zero =>
    cases A with
    | nil => cases B with | nil => exact polyEq_refl [] | cons b _ => intro k; cases k <;> simp [polyAddInt, polyLiftCheb]
    | cons a _ =>
      cases B with
      | nil => intro k; cases k <;> simp [polyAddInt, polyLiftCheb]
      | cons b _ => intro k; cases k <;> simp [polyAddInt, polyLiftCheb]
  | succ m ih =>
    cases A with
    | nil => intro k; simp [polyAddInt, polyLiftCheb]
    | cons a as =>
      cases B with
      | nil => intro k; simp [polyAddInt, polyLiftCheb, coeff_add]
      | cons b bs =>
        simp only [polyAddInt, polyLiftCheb]
        have h1 := polyEq_trans (polyMul_congr (polyEq_refl [1, 0, 1]) (ih as bs))
          (polyMul_add_left [1, 0, 1] _ _)
        intro k
        rw [coeff_add, h1 k, coeff_add, coeff_add, coeff_add, coeff_add,
            coeff_monomial, coeff_monomial, coeff_monomial]
        split <;> omega

theorem polyLiftCheb_scale (n : Nat) (c : Int) (A : List Int) :
    PolyEq (polyLiftCheb n (polyScaleInt c A)) (polyScaleInt c (polyLiftCheb n A)) := by
  induction n generalizing A with
  | zero =>
    cases A with
    | nil => exact polyEq_refl []
    | cons a _ => intro k; cases k <;> simp [polyScaleInt, polyLiftCheb]
  | succ m ih =>
    cases A with
    | nil => exact polyEq_refl []
    | cons a as =>
      simp only [polyScaleInt, polyLiftCheb]
      have h1 := polyEq_trans (polyMul_congr (polyEq_refl [1, 0, 1]) (ih as))
        (polyMul_scale_right c [1, 0, 1] _)
      intro k
      rw [coeff_add, h1 k, coeff_scale, coeff_scale, coeff_add, coeff_monomial, coeff_monomial]
      split <;> simp [Int.mul_add]

theorem polyLiftCheb_sub (n : Nat) (A B : List Int) :
    PolyEq (polyLiftCheb n (polySub A B)) (polySub (polyLiftCheb n A) (polyLiftCheb n B)) := by
  unfold polySub polyNeg
  exact polyEq_trans (polyLiftCheb_add n A _) (polyAdd_congr (polyEq_refl _) (polyLiftCheb_scale n (-1) B))

/-- Raising the lift index `n → n + 1` multiplies by `Y` (when `∀ k > n, coeff A k = 0`). -/
theorem polyLiftCheb_step (n : Nat) {A : List Int} (hdeg : ∀ k > n, coeff A k = 0) :
    PolyEq (polyLiftCheb (n + 1) A) (polyMul [0, 1] (polyLiftCheb n A)) := by
  induction n generalizing A with
  | zero =>
    cases A with
    | nil => exact polyEq_symm (polyMul_zero_right [0, 1])
    | cons a as =>
      have has : PolyEq (polyLiftCheb 0 as) [] := polyLiftCheb_zero 0 (fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; exact hdeg 1 (by omega))
      simp only [polyLiftCheb]
      intro k
      rw [coeff_add, coeff_monomial, (polyMul_congr (polyEq_refl [1, 0, 1]) has) k, polyMul_zero_right,
          coeff_nil, Int.add_zero, coeff_mul_X]
      cases k with
      | zero => simp
      | succ k' => cases k' <;> simp
  | succ m ih =>
    cases A with
    | nil => exact polyEq_symm (polyMul_zero_right [0, 1])
    | cons a as =>
      simp only [polyLiftCheb]
      have h1 := ih (A := as) (fun k hk => hdeg (k + 1) (by omega))
      have h2 := polyEq_trans (polyMul_congr (polyEq_refl [1, 0, 1]) h1)
        (polyEq_trans (polyEq_symm (polyMul_assoc [1, 0, 1] [0, 1] _))
          (polyEq_trans (polyMul_congr (polyMul_comm [1, 0, 1] [0, 1]) (polyEq_refl _))
            (polyMul_assoc [0, 1] [1, 0, 1] _)))
      have h3 := polyMul_add_left [0, 1] (polyMonomial a (m + 1)) (polyMul [1, 0, 1] (polyLiftCheb m as))
      intro k
      rw [h3 k, coeff_add, coeff_add, h2 k, coeff_mul_X, coeff_mul_X, coeff_monomial, coeff_monomial]
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        by_cases h : k' = m + 1
        · subst h; simp
        · simp [h]

theorem polyLiftCheb_add_step (n d : Nat) {A : List Int} (hdeg : ∀ k > n, coeff A k = 0) :
    PolyEq (polyLiftCheb (n + d) A) (polyMul (polyMonomial 1 d) (polyLiftCheb n A)) := by
  induction d with
  | zero =>
    exact polyEq_symm (polyMul_one_left _)
  | succ d' ih =>
    rw [show n + (d' + 1) = (n + d') + 1 by omega]
    have h1 := polyLiftCheb_step (n + d') (A := A) (fun k hk => hdeg k (by omega))
    have h2 := polyEq_trans h1 (polyMul_congr (polyEq_refl [0, 1]) ih)
    have h3 := polyEq_symm (polyMul_assoc [0, 1] (polyMonomial 1 d') (polyLiftCheb n A))
    have h4 : PolyEq (polyMul [0, 1] (polyMonomial 1 d')) (polyMonomial 1 (d' + 1)) := by
      have := polyMonomial_mul 1 1 1 d'
      rw [Int.one_mul, Nat.add_comm] at this; exact this
    exact polyEq_trans h2 (polyEq_trans h3 (polyMul_congr h4 (polyEq_refl _)))

/-- Multiplicativity of `polyLiftCheb`:
    `lift_{n1 + n2}(A * B) = lift_{n1}(A) * lift_{n2}(B)` when `deg A ≤ n1` and `deg B ≤ n2`. -/
theorem polyLiftCheb_mul (n1 n2 : Nat) {A B : List Int}
    (hA : ∀ k > n1, coeff A k = 0) (hB : ∀ k > n2, coeff B k = 0) :
    PolyEq (polyLiftCheb (n1 + n2) (polyMul A B))
      (polyMul (polyLiftCheb n1 A) (polyLiftCheb n2 B)) := by
  induction n1 generalizing A with
  | zero =>
    cases A with
    | nil => simp only [polyLiftCheb, polyMul]; exact polyEq_refl []
    | cons a as =>
      have hA_eq : PolyEq (a :: as) [a] := fun k => by
        cases k with | zero => rfl | succ k' => exact hA (k' + 1) (by omega)
      have hmul_eq : PolyEq (polyMul (a :: as) B) (polyScaleInt a B) :=
        polyEq_trans (polyMul_congr hA_eq (polyEq_refl B)) (fun k => by
          simp only [polyMul, coeff_add, coeff_scale]; cases k <;> simp)
      have h1 := polyEq_trans (polyLiftCheb_congr n2 hmul_eq) (polyLiftCheb_scale n2 a B)
      simp only [Nat.zero_add, polyLiftCheb]
      refine polyEq_trans h1 (fun k => ?_)
      simp only [polyMul, coeff_add, coeff_scale]; cases k <;> simp
  | succ m ih =>
    cases A with
    | nil => simp only [polyLiftCheb, polyMul]; exact polyEq_refl []
    | cons a as =>
      have hmul_eq : PolyEq (polyMul (a :: as) B) (polyAddInt (polyScaleInt a B) (0 :: polyMul as B)) :=
        polyEq_refl _
      rw [show (m + 1) + n2 = (m + n2) + 1 by omega]
      have h1 := polyLiftCheb_add ((m + n2) + 1) (polyScaleInt a B) (0 :: polyMul as B)
      -- First term: lift_{m+n2+1}(a * B) = a * Y^(m+1) * lift_{n2}(B)
      have hterm1 : PolyEq (polyLiftCheb ((m + n2) + 1) (polyScaleInt a B))
          (polyMul (polyMonomial a (m + 1)) (polyLiftCheb n2 B)) := by
        have ht1 := polyLiftCheb_scale ((m + n2) + 1) a B
        have ht2 : PolyEq (polyLiftCheb ((m + n2) + 1) B)
            (polyMul (polyMonomial 1 (m + 1)) (polyLiftCheb n2 B)) := by
          rw [show (m + n2) + 1 = n2 + (m + 1) by omega]
          exact polyLiftCheb_add_step n2 (m + 1) hB
        have ht3 := polyEq_trans ht1 (polyScale_congr a ht2)
        have ht4 : PolyEq (polyScaleInt a (polyMul (polyMonomial 1 (m + 1)) (polyLiftCheb n2 B)))
            (polyMul (polyMonomial a (m + 1)) (polyLiftCheb n2 B)) := by
          have hs := polyEq_symm (polyMul_scale_left a (polyMonomial 1 (m + 1)) (polyLiftCheb n2 B))
          have hm : PolyEq (polyScaleInt a (polyMonomial 1 (m + 1))) (polyMonomial a (m + 1)) := fun k => by
            rw [coeff_scale, coeff_monomial, coeff_monomial]; split <;> simp
          exact polyEq_trans hs (polyMul_congr hm (polyEq_refl _))
        exact polyEq_trans ht3 ht4
      -- Second term: lift_{m+n2+1}(0 :: as * B) = [1, 0, 1] * lift_{m+n2}(as * B) = [1, 0, 1] * lift_m(as) * lift_{n2}(B)
      have hterm2 : PolyEq (polyLiftCheb ((m + n2) + 1) (0 :: polyMul as B))
          (polyMul (polyMul [1, 0, 1] (polyLiftCheb m as)) (polyLiftCheb n2 B)) := by
        simp only [polyLiftCheb]
        have h0 : PolyEq (polyMonomial 0 (m + n2 + 1)) [] := fun k => by rw [coeff_monomial]; split <;> rfl
        have hadd0 : PolyEq (polyAddInt (polyMonomial 0 (m + n2 + 1)) (polyMul [1, 0, 1] (polyLiftCheb (m + n2) (polyMul as B))))
            (polyMul [1, 0, 1] (polyLiftCheb (m + n2) (polyMul as B))) := fun k => by
          rw [coeff_add, h0 k, coeff_nil, Int.zero_add]
        have hih := ih (A := as) (fun k hk => hA (k + 1) (by omega))
        exact polyEq_trans hadd0 (polyEq_trans (polyMul_congr (polyEq_refl [1, 0, 1]) hih)
          (polyEq_symm (polyMul_assoc [1, 0, 1] (polyLiftCheb m as) (polyLiftCheb n2 B))))
      have hcomb := polyEq_trans h1 (polyAdd_congr hterm1 hterm2)
      simp only [polyLiftCheb]
      exact polyEq_trans hcomb (polyEq_symm (polyMul_add_right _ _ _))

/-- Key identity: `(Y^2 - 1) * lift_{d-1}(S_d) = Y^(2d) - 1` for all `d ≥ 1`. -/
theorem polyLiftCheb_chebS (d : Nat) (hd : d ≥ 1) :
    PolyEq (polyMul [-1, 0, 1] (polyLiftCheb (d - 1) (chebS d)))
      (polySub (polyMonomial 1 (2 * d)) [1]) := by
  suffices h : ∀ n,
      PolyEq (polyMul [-1, 0, 1] (polyLiftCheb n (chebS (n + 1))))
        (polySub (polyMonomial 1 (2 * (n + 1))) [1]) ∧
      PolyEq (polyMul [-1, 0, 1] (polyLiftCheb (n + 1) (chebS (n + 2))))
        (polySub (polyMonomial 1 (2 * (n + 2))) [1]) by
    have := (h (d - 1)).1
    rwa [show d - 1 + 1 = d by omega] at this
  intro n
  induction n with
  | zero =>
    constructor
    · intro k
      simp only [chebS, polyLiftCheb, coeff_sub, coeff_monomial]
      rw [polyMul_one_right [-1, 0, 1] k]
      cases k with
      | zero => rfl
      | succ k' => cases k' with | zero => rfl | succ k'' => cases k'' with | zero => rfl | succ _ => rfl
    · -- d = 2: chebS 2 = [0, 1], lift_1 [0, 1] = [1, 0, 1], [-1, 0, 1] * [1, 0, 1] = Y^4 - 1
      have h2 : PolyEq (chebS 2) [0, 1] := fun k => by
        simp only [chebS, coeff_sub, coeff_mul_X, coeff_nil, Int.sub_zero]
        cases k with | zero => rfl | succ k' => cases k' <;> rfl
      have hl2 : PolyEq (polyLiftCheb 1 (chebS 2)) [1, 0, 1] := by
        refine polyEq_trans (polyLiftCheb_congr 1 h2) (fun k => ?_)
        simp only [polyLiftCheb, polyMonomial, List.replicate, List.cons_append, List.nil_append]
        rw [coeff_add, polyMul_one_right [1, 0, 1] k]
        cases k with | zero => rfl | succ k' => cases k' with | zero => rfl | succ k'' => cases k'' <;> rfl
      have hm := polyMul_congr (polyEq_refl [-1, 0, 1]) hl2
      intro k
      rw [hm k, coeff_sub, coeff_monomial]
      simp only [polyMul, polyScaleInt, polyAddInt]
      cases k with
      | zero => rfl
      | succ k1 => cases k1 with
        | zero => rfl
        | succ k2 => cases k2 with
          | zero => rfl
          | succ k3 => cases k3 with
            | zero => rfl
            | succ k4 => cases k4 <;> rfl
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    -- chebS (m + 3) = X * chebS (m + 2) - chebS (m + 1)
    have hrec : chebS (m + 3) = polySub (polyMul [0, 1] (chebS (m + 2))) (chebS (m + 1)) := rfl
    rw [hrec]
    have hsub := polyLiftCheb_sub (m + 2) (polyMul [0, 1] (chebS (m + 2))) (chebS (m + 1))
    -- Term 1: lift_{m+2}(X * S_{m+2}) = [1, 0, 1] * lift_{m+1}(S_{m+2})
    have ht1 : PolyEq (polyLiftCheb (m + 2) (polyMul [0, 1] (chebS (m + 2))))
        (polyMul [1, 0, 1] (polyLiftCheb (m + 1) (chebS (m + 2)))) := by
      have h1 := polyLiftCheb_mul 1 (m + 1) (A := [0, 1]) (B := chebS (m + 2))
        (fun k hk => by cases k with | zero => omega | succ k' => cases k' with | zero => omega | succ _ => rfl)
        (fun k hk => chebS_coeff_gt (m + 2) k (by omega))
      rw [show 1 + (m + 1) = m + 2 by omega] at h1
      have hX : PolyEq (polyLiftCheb 1 [0, 1]) [1, 0, 1] := fun k => by
        simp only [polyLiftCheb, polyMonomial, List.replicate, List.cons_append, List.nil_append]
        rw [coeff_add, polyMul_one_right [1, 0, 1] k]
        cases k with | zero => rfl | succ k' => cases k' with | zero => rfl | succ k'' => cases k'' <;> rfl
      exact polyEq_trans h1 (polyMul_congr hX (polyEq_refl _))
    -- Term 2: lift_{m+2}(S_{m+1}) = Y^2 * lift_m(S_{m+1})
    have ht2 : PolyEq (polyLiftCheb (m + 2) (chebS (m + 1)))
        (polyMul (polyMonomial 1 2) (polyLiftCheb m (chebS (m + 1)))) :=
      polyLiftCheb_add_step m 2 (fun k hk => chebS_coeff_gt (m + 1) k (by omega))
    -- Multiply by [-1, 0, 1] and use ih.1, ih.2!
    have hmul_sub := polyEq_trans (polyMul_congr (polyEq_refl [-1, 0, 1]) (polyEq_trans hsub (polySub_congr ht1 ht2)))
      (polyMul_sub_left [-1, 0, 1] _ _)
    have hp1 : PolyEq (polyMul [-1, 0, 1] (polyMul [1, 0, 1] (polyLiftCheb (m + 1) (chebS (m + 2)))))
        (polyMul [1, 0, 1] (polySub (polyMonomial 1 (2 * (m + 2))) [1])) :=
      polyEq_trans (polyEq_symm (polyMul_assoc [-1, 0, 1] [1, 0, 1] _))
        (polyEq_trans (polyMul_congr (polyMul_comm [-1, 0, 1] [1, 0, 1]) (polyEq_refl _))
          (polyEq_trans (polyMul_assoc [1, 0, 1] [-1, 0, 1] _)
            (polyMul_congr (polyEq_refl [1, 0, 1]) ih.2)))
    have hp2 : PolyEq (polyMul [-1, 0, 1] (polyMul (polyMonomial 1 2) (polyLiftCheb m (chebS (m + 1)))))
        (polyMul (polyMonomial 1 2) (polySub (polyMonomial 1 (2 * (m + 1))) [1])) :=
      polyEq_trans (polyEq_symm (polyMul_assoc [-1, 0, 1] (polyMonomial 1 2) _))
        (polyEq_trans (polyMul_congr (polyMul_comm [-1, 0, 1] (polyMonomial 1 2)) (polyEq_refl _))
          (polyEq_trans (polyMul_assoc (polyMonomial 1 2) [-1, 0, 1] _)
            (polyMul_congr (polyEq_refl (polyMonomial 1 2)) ih.1)))
    have hcomb := polyEq_trans hmul_sub (polySub_congr hp1 hp2)
    -- Verify algebraically: (Y^2 + 1)(Y^(2m+4) - 1) - Y^2(Y^(2m+2) - 1) = Y^(2m+6) - 1
    have h101 : PolyEq [1, 0, 1] (polyAddInt [1] (polyMonomial 1 2)) := fun k => by
      rw [coeff_add, coeff_monomial]
      cases k with | zero => rfl | succ k1 => cases k1 with | zero => rfl | succ k2 => cases k2 <;> rfl
    have he1 : PolyEq (polyMul [1, 0, 1] (polySub (polyMonomial 1 (2 * (m + 2))) [1]))
        (polyAddInt (polySub (polyMonomial 1 (2 * (m + 2))) [1])
          (polySub (polyMonomial 1 (2 * (m + 3))) (polyMonomial 1 2))) := by
      let T := polySub (polyMonomial 1 (2 * (m + 2))) [1]
      have ha := polyEq_trans (polyMul_congr h101 (polyEq_refl T)) (polyMul_add_right [1] (polyMonomial 1 2) T)
      have hb := polyMul_one_left T
      have hc : PolyEq (polyMul (polyMonomial 1 2) T)
          (polySub (polyMonomial 1 (2 * (m + 3))) (polyMonomial 1 2)) := by
        have hs := polyMul_sub_left (polyMonomial 1 2) (polyMonomial 1 (2 * (m + 2))) [1]
        have hm1 := polyMonomial_mul 1 1 2 (2 * (m + 2))
        rw [Int.one_mul, show 2 + 2 * (m + 2) = 2 * (m + 3) by omega] at hm1
        exact polyEq_trans hs (polySub_congr hm1 (polyMul_one_right _))
      exact polyEq_trans ha (polyAdd_congr hb hc)
    have he2 : PolyEq (polyMul (polyMonomial 1 2) (polySub (polyMonomial 1 (2 * (m + 1))) [1]))
        (polySub (polyMonomial 1 (2 * (m + 2))) (polyMonomial 1 2)) := by
      have hs := polyMul_sub_left (polyMonomial 1 2) (polyMonomial 1 (2 * (m + 1))) [1]
      have hm1 := polyMonomial_mul 1 1 2 (2 * (m + 1))
      rw [Int.one_mul, show 2 + 2 * (m + 1) = 2 * (m + 2) by omega] at hm1
      exact polyEq_trans hs (polySub_congr hm1 (polyMul_one_right _))
    intro k
    rw [hcomb k, coeff_sub, he1 k, he2 k, coeff_add, coeff_sub, coeff_sub, coeff_sub, coeff_sub,
        show m + 1 + 2 = m + 3 by omega]
    omega

/-- Exact identity: `lift_{p-1}(S_p) = Φ_p(Y^2)`! -/
theorem polyLiftCheb_chebS_p {p : Nat} (hp : p ≥ 1) :
    PolyEq (polyLiftCheb (p - 1) (chebS p)) (polyCompSq (phiP p)) := by
  have h1 := polyLiftCheb_chebS p hp
  have h2 := polyCompSq_congr (phiP_mul_x_sub_one hp)
  have h3 := polyEq_trans (polyEq_symm (polyCompSq_mul [-1, 1] (phiP p))) h2
  have h1sq : PolyEq (polyCompSq [1]) [1] := fun k => by
    cases k with | zero => rfl | succ k1 => cases k1 <;> rfl
  have h4 := polyEq_trans h3 (polyEq_trans (polyCompSq_sub (polyMonomial 1 p) [1])
    (polySub_congr (polyCompSq_monomial 1 p) h1sq))
  have hlin : PolyEq (polyCompSq [-1, 1]) [-1, 0, 1] := fun k => by
    cases k with | zero => rfl | succ k1 => cases k1 with | zero => rfl | succ k2 => cases k2 with | zero => rfl | succ k3 => cases k3 <;> rfl
  have h5 := polyEq_trans (polyMul_congr (polyEq_symm hlin) (polyEq_refl _)) h4
  -- Now [-1, 0, 1] * (lift_{p-1}(S_p) - Φ_p(Y^2)) = 0!
  let D := polySub (polyLiftCheb (p - 1) (chebS p)) (polyCompSq (phiP p))
  have hD0 : PolyZero (polyMul [-1, 0, 1] D) := fun k => by
    rw [(polyMul_sub_left [-1, 0, 1] _ _) k, coeff_sub, h1 k, h5 k]; omega
  have hnz_fac : ¬ PolyZero [-1, 0, 1] := fun h0 => by have := h0 0; simp at this
  have hDz : PolyZero D := by
    by_cases h : PolyZero D
    · exact h
    · exact absurd hD0 (polyDeg_mul hnz_fac h).1
  intro k; have := hDz k; rw [coeff_sub] at this; omega

/-- Upper bound on the degree of `polyLiftCheb d R` when `deg R = d`. -/
theorem polyLiftCheb_deg_top (d : Nat) {R : List Int}
    (hgt : ∀ k > d, coeff R k = 0) :
    coeff (polyLiftCheb d R) (2 * d) = coeff R d ∧
    ∀ k > 2 * d, coeff (polyLiftCheb d R) k = 0 := by
  induction d generalizing R with
  | zero =>
    cases R with
    | nil => simp [polyLiftCheb]
    | cons a _ =>
      refine ⟨rfl, fun k hk => ?_⟩
      cases k with | zero => omega | succ _ => rfl
  | succ m ih =>
    cases R with
    | nil => simp [polyLiftCheb]
    | cons a rs =>
      have hrs := ih (R := rs) (fun k hk => hgt (k + 1) (by omega))
      have h101_mul : ∀ (P : List Int) (k : Nat),
          coeff (polyMul [1, 0, 1] P) k = coeff P k + (if k ≥ 2 then coeff P (k - 2) else 0) := by
        intro P k
        have h101 : PolyEq [1, 0, 1] (polyAddInt [1] (polyMonomial 1 2)) := fun j => by
          rw [coeff_add, coeff_monomial]
          cases j with | zero => rfl | succ j1 => cases j1 with | zero => rfl | succ j2 => cases j2 <;> rfl
        rw [(polyMul_congr h101 (polyEq_refl P)) k, (polyMul_add_right [1] (polyMonomial 1 2) P) k,
            coeff_add, polyMul_one_left P k, polyMul_comm (polyMonomial 1 2) P k, coeff_mul_monomial]
        simp
      simp only [polyLiftCheb]
      constructor
      · rw [coeff_add, coeff_monomial, h101_mul]
        have hne : 2 * (m + 1) ≠ m + 1 := by omega
        have hge2 : 2 * (m + 1) ≥ 2 := by omega
        have hsub2 : 2 * (m + 1) - 2 = 2 * m := by omega
        simp only [hne, ↓reduceIte, Int.zero_add, hge2, hsub2, hrs.2 (2 * (m + 1)) (by omega), hrs.1, coeff_cons_succ]
      · intro k hk
        rw [coeff_add, coeff_monomial, h101_mul]
        have hne : k ≠ m + 1 := by omega
        have hge2 : k ≥ 2 := by omega
        simp only [hne, ↓reduceIte, Int.zero_add, hge2, hrs.2 k (by omega), hrs.2 (k - 2) (by omega)]

/-- Descent from `Φ_p(Y^2) ∣ lift_M(A)` in `ℤ[Y]` to `S_p(u) ∣ A(u)` in `ℤ[u]`. -/
theorem chebS_dvd_of_lift_dvd {p M : Nat} (hp : p ≥ 2) {A : List Int}
    (hdeg : ∀ k > M, coeff A k = 0)
    (hdvd : PolyDvd (polyCompSq (phiP p)) (polyLiftCheb M A)) :
    PolyDvd (chebS p) A := by
  have hS := chebS_deg_lead (d := p) (by omega)
  rcases monic_div_mod (chebS p) hS.1 hS.2.2 A with ⟨Q, R, hAeq, hR⟩
  by_cases hRz : PolyZero R
  · refine ⟨Q, fun k => ?_⟩
    rw [hAeq k, coeff_add, hRz k, Int.add_zero]
  · exfalso
    have hRlt : polyDeg R < p - 1 := by
      rcases hR with h0 | hlt
      · exact absurd h0 hRz
      · rw [hS.2.1] at hlt; exact hlt
    -- Show M ≥ p - 1 or else A = R directly (deg A ≤ M < p - 1 → Q = 0)
    have hdegQ : ∀ k > M - (p - 1), coeff Q k = 0 := by
      by_cases hQz : PolyZero Q
      · intro k _; exact hQz k
      · have hMQ := polyDeg_mul hS.1 hQz
        have hMQ_le : polyDeg (polyMul (chebS p) Q) ≤ M := by
          by_cases hle : polyDeg (polyMul (chebS p) Q) ≤ M
          · exact hle
          · exfalso
            have hne := polyLead_ne_zero hMQ.1
            have hAk := hAeq (polyDeg (polyMul (chebS p) Q))
            rw [hdeg _ (by omega), coeff_add] at hAk
            have hRk : coeff R (polyDeg (polyMul (chebS p) Q)) = 0 := by
              apply coeff_eq_zero_of_gt_deg
              have : polyDeg (polyMul (chebS p) Q) ≥ p - 1 := by rw [hMQ.2.1, hS.2.1]; omega
              omega
            rw [hRk, Int.add_zero] at hAk
            exact hne hAk.symm
        have hQle : polyDeg Q ≤ M - (p - 1) := by rw [hMQ.2.1, hS.2.1] at hMQ_le; omega
        intro k hk; exact coeff_eq_zero_of_gt_deg (by omega)
    -- Show Φ_p(Y^2) ∣ lift_M(R)
    have hdvd_R : PolyDvd (polyCompSq (phiP p)) (polyLiftCheb M R) := by
      by_cases hQz : PolyZero Q
      · have hAR : PolyEq A R := fun k => by
          have hQ0 : PolyEq Q [] := hQz
          rw [hAeq k, coeff_add, (polyMul_congr (polyEq_refl _) hQ0) k, polyMul_zero_right, coeff_nil, Int.zero_add]
        exact polyDvd_congr (polyLiftCheb_congr M hAR) hdvd
      · have hM_ge : M ≥ p - 1 := by
          have hMQ := polyDeg_mul hS.1 hQz
          have hMQ_le : polyDeg (polyMul (chebS p) Q) ≤ M := by
            by_cases hle : polyDeg (polyMul (chebS p) Q) ≤ M
            · exact hle
            · exfalso
              have hne := polyLead_ne_zero hMQ.1
              have hAk := hAeq (polyDeg (polyMul (chebS p) Q))
              rw [hdeg _ (by omega), coeff_add] at hAk
              have hRk : coeff R (polyDeg (polyMul (chebS p) Q)) = 0 := by
                apply coeff_eq_zero_of_gt_deg
                have : polyDeg (polyMul (chebS p) Q) ≥ p - 1 := by rw [hMQ.2.1, hS.2.1]; omega
                omega
              rw [hRk, Int.add_zero] at hAk; exact hne hAk.symm
          rw [hMQ.2.1, hS.2.1] at hMQ_le; omega
        have hlift_add := polyEq_trans (polyLiftCheb_congr M hAeq) (polyLiftCheb_add M (polyMul (chebS p) Q) R)
        have hlift_mul : PolyEq (polyLiftCheb M (polyMul (chebS p) Q))
            (polyMul (polyCompSq (phiP p)) (polyLiftCheb (M - (p - 1)) Q)) := by
          have hm1 := polyLiftCheb_mul (p - 1) (M - (p - 1)) (A := chebS p) (B := Q)
            (fun k hk => chebS_coeff_gt p k (by omega)) hdegQ
          rw [show (p - 1) + (M - (p - 1)) = M by omega] at hm1
          exact polyEq_trans hm1 (polyMul_congr (polyLiftCheb_chebS_p (by omega)) (polyEq_refl _))
        have hdvd_MQ : PolyDvd (polyCompSq (phiP p)) (polyLiftCheb M (polyMul (chebS p) Q)) :=
          ⟨polyLiftCheb (M - (p - 1)) Q, hlift_mul⟩
        have hdvd_sub := polyDvd_sub (polyDvd_congr hlift_add hdvd) hdvd_MQ
        apply polyDvd_congr _ hdvd_sub
        intro k; rw [coeff_sub, coeff_add]; omega
    -- Now lift_M(R) = Y^(M - dR) * lift_{dR}(R) where dR = polyDeg R ≤ p - 2!
    let dR := polyDeg R
    have hM_ge_dR : M ≥ dR := by
      by_cases hle : M ≥ dR
      · exact hle
      · exfalso
        -- Wait: if M < dR, we can instead lift by max M dR? No!
        -- Since Q = 0 when M < p - 1, A = R so deg R = deg A ≤ M!
        have hQz : PolyZero Q := by
          by_cases h : PolyZero Q
          · exact h
          · exfalso
            have hMQ := polyDeg_mul hS.1 h
            have hne := polyLead_ne_zero hMQ.1
            have hAk := hAeq (polyDeg (polyMul (chebS p) Q))
            have hgtM : polyDeg (polyMul (chebS p) Q) > M := by rw [hMQ.2.1, hS.2.1]; omega
            rw [hdeg _ hgtM, coeff_add] at hAk
            have hRk : coeff R (polyDeg (polyMul (chebS p) Q)) = 0 := by
              apply coeff_eq_zero_of_gt_deg; rw [hMQ.2.1, hS.2.1]; omega
            rw [hRk, Int.add_zero] at hAk; exact hne hAk.symm
        have hAR : PolyEq A R := fun k => by
          have hQ0 : PolyEq Q [] := hQz
          rw [hAeq k, coeff_add, (polyMul_congr (polyEq_refl _) hQ0) k, polyMul_zero_right, coeff_nil, Int.zero_add]
        exact polyLead_ne_zero hRz (by unfold polyLead; rw [← hAR dR]; exact hdeg dR (by omega))
    have hlift_R : PolyEq (polyLiftCheb M R) (polyMul (polyMonomial 1 (M - dR)) (polyLiftCheb dR R)) := by
      have h := polyLiftCheb_add_step dR (M - dR) (A := R) (fun k hk => coeff_eq_zero_of_gt_deg hk)
      rwa [show dR + (M - dR) = M by omega] at h
    have hdvd_Y : PolyDvd (polyCompSq (phiP p)) (polyMul (polyMonomial 1 (M - dR)) (polyLiftCheb dR R)) :=
      polyDvd_congr hlift_R hdvd_R
    -- Cancel Y^(M - dR) since coeff (polyCompSq (phiP p)) 0 = 1!
    have hcancel_Y : ∀ (n : Nat) (V : List Int),
        PolyDvd (polyCompSq (phiP p)) (polyMul (polyMonomial 1 n) V) →
        PolyDvd (polyCompSq (phiP p)) V := by
      intro n
      induction n with
      | zero => intro V h; exact polyDvd_congr (polyMul_one_left V) h
      | succ k ih =>
        intro V ⟨W, hW⟩
        have h0 := hW 0
        have hl0 : coeff (polyMul (polyMonomial 1 (k + 1)) V) 0 = 0 := by
          rw [coeff_mul]; simp [List.range_succ, coeff_monomial]
        have hr0 : coeff (polyMul (polyCompSq (phiP p)) W) 0 = coeff W 0 := by
          rw [coeff_mul]; simp [List.range_succ, coeff_compSq, coeff_phiP, show 0 < p by omega]
        rw [hl0, hr0] at h0
        let W' := W.tail
        have hWeq : PolyEq W (polyMul [0, 1] W') := fun j => by
          rw [coeff_mul_X]
          cases W with
          | nil => cases j <;> simp [W']
          | cons w ws =>
            cases j with
            | zero => exact h0.symm
            | succ j' => simp [W']
        apply ih V
        refine ⟨W', fun j => ?_⟩
        have hj := hW (j + 1)
        have h1 : coeff (polyMul (polyMonomial 1 (k + 1)) V) (j + 1) = coeff (polyMul (polyMonomial 1 k) V) j := by
          have hm : PolyEq (polyMonomial 1 (k + 1)) (polyMul [0, 1] (polyMonomial 1 k)) := by
            have := polyMonomial_mul 1 1 1 k; rw [Int.one_mul, Nat.add_comm] at this; exact polyEq_symm this
          rw [(polyMul_congr hm (polyEq_refl V)) (j + 1), (polyMul_assoc [0, 1] (polyMonomial 1 k) V) (j + 1), coeff_mul_X]
          simp
        have h2 : coeff (polyMul (polyCompSq (phiP p)) W) (j + 1) = coeff (polyMul (polyCompSq (phiP p)) W') j := by
          rw [(polyMul_congr (polyEq_refl _) hWeq) (j + 1),
              (polyEq_symm (polyMul_assoc _ [0, 1] W')) (j + 1),
              (polyMul_congr (polyMul_comm _ [0, 1]) (polyEq_refl W')) (j + 1),
              (polyMul_assoc [0, 1] _ W') (j + 1), coeff_mul_X]
          simp
        rw [h1, h2] at hj; exact hj
    rcases hcancel_Y (M - dR) (polyLiftCheb dR R) hdvd_Y with ⟨W, hW⟩
    -- Compare degrees: deg (lift_{dR}(R)) = 2 * dR ≤ 2*p - 4 < 2*p - 2 = deg (Φ_p(Y^2))!
    have hlift_top := polyLiftCheb_deg_top dR (R := R) (fun k hk => coeff_eq_zero_of_gt_deg hk)
    have hlift_deg := polyDeg_eq_of_coeff (P := polyLiftCheb dR R) (d := 2 * dR)
      (by rw [hlift_top.1]; exact polyLead_ne_zero hRz) hlift_top.2
    have hphi2_deg : ¬ PolyZero (polyCompSq (phiP p)) ∧ polyDeg (polyCompSq (phiP p)) = 2 * (p - 1) := by
      have h := polyDeg_eq_of_coeff (P := polyCompSq (phiP p)) (d := 2 * (p - 1))
        (by rw [coeff_compSq]; simp [coeff_phiP, show p - 1 < p by omega])
        (fun k hk => by
          rw [coeff_compSq]; split
          · rw [coeff_phiP]; simp [show ¬ (k / 2 < p) by omega]
          · rfl)
      exact ⟨h.1, h.2.1⟩
    have hWnz : ¬ PolyZero W := by
      intro hWz; apply hlift_deg.1
      have hW0 : PolyEq W [] := hWz
      intro k; rw [hW k, (polyMul_congr (polyEq_refl _) hW0) k, polyMul_zero_right]; rfl
    have hmul_deg := polyDeg_mul hphi2_deg.1 hWnz
    have hcongr := (polyDeg_congr hW).2.1
    rw [hlift_deg.2.1, hmul_deg.2.1, hphi2_deg.2] at hcongr
    omega

/-! ### Section 3: Pure-Integer Dyadic Evaluation and Bisection Non-Divisibility -/

/-- Exact scaled integer evaluation: computes `2^(n * D) * P(a / 2^n)` for `P` of degree `≤ D`. -/
def polyEvalDyadic (P : List Int) (D a n : Nat) : Int :=
  listSumInt ((List.range (D + 1)).map (fun i => coeff P i * (a : Int) ^ i * ((2 : Int) ^ n) ^ (D - i)))

theorem polyEvalDyadic_congr {P Q : List Int} (h : PolyEq P Q) (D a n : Nat) :
    polyEvalDyadic P D a n = polyEvalDyadic Q D a n := by
  unfold polyEvalDyadic
  apply congrArg listSumInt
  apply List.map_congr_left
  intro i _; rw [h i]

theorem polyEvalDyadic_add (P Q : List Int) (D a n : Nat) :
    polyEvalDyadic (polyAddInt P Q) D a n = polyEvalDyadic P D a n + polyEvalDyadic Q D a n := by
  unfold polyEvalDyadic
  rw [← listSumInt_map_add]
  apply congrArg listSumInt
  apply List.map_congr_left
  intro i _; rw [coeff_add, Int.add_mul, Int.add_mul]

theorem polyEvalDyadic_sub (P Q : List Int) (D a n : Nat) :
    polyEvalDyadic (polySub P Q) D a n = polyEvalDyadic P D a n - polyEvalDyadic Q D a n := by
  unfold polyEvalDyadic
  have hsub : ∀ (L : List Nat) (f g : Nat → Int),
      listSumInt (L.map (fun i => f i - g i)) = listSumInt (L.map f) - listSumInt (L.map g) := by
    intro L f g; induction L with | nil => simp | cons _ _ ih => simp [ih]; omega
  rw [← hsub]
  apply congrArg listSumInt
  apply List.map_congr_left
  intro i _; rw [coeff_sub, Int.sub_mul, Int.sub_mul]

theorem polyEvalDyadic_const (c : Int) (D a n : Nat) :
    polyEvalDyadic [c] D a n = c * ((2 : Int) ^ n) ^ D := by
  unfold polyEvalDyadic
  have hr : List.range (D + 1) = 0 :: (List.range D).map (· + 1) := List.range_succ_eq_map
  rw [hr, List.map_cons, listSumInt_cons, List.map_map]
  have h0 : ∀ (L : List Nat),
      listSumInt (L.map (fun i => coeff [c] (i + 1) * (a : Int) ^ (i + 1) * ((2 : Int) ^ n) ^ (D - (i + 1)))) = 0 := by
    intro L; induction L with | nil => rfl | cons _ _ ih => simp only [List.map_cons, listSumInt_cons, ih, Int.add_zero]; simp
  simp only [Function.comp_def]
  rw [h0 (List.range D)]
  simp

theorem polyEvalDyadic_scale_step (P : List Int) (D a n : Nat) :
    polyEvalDyadic P D (2 * a) (n + 1) = (2 : Int) ^ D * polyEvalDyadic P D a n := by
  unfold polyEvalDyadic
  have hsc : ∀ (L : List Nat) (f : Nat → Int),
      (2 : Int) ^ D * listSumInt (L.map f) = listSumInt (L.map (fun i => (2 : Int) ^ D * f i)) := by
    intro L f; induction L with | nil => simp | cons _ _ ih => simp [ih, Int.mul_add]
  rw [hsc]
  apply congrArg listSumInt
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have h1 : ((2 * a : Nat) : Int) ^ i = (2 : Int) ^ i * (a : Int) ^ i := by
    rw [Int.natCast_mul, Int.mul_pow]; rfl
  have h2 : ((2 : Int) ^ (n + 1)) ^ (D - i) = (2 : Int) ^ (D - i) * ((2 : Int) ^ n) ^ (D - i) := by
    rw [Int.pow_succ, Int.mul_comm ((2 : Int) ^ n) 2, Int.mul_pow]
  have h3 : (2 : Int) ^ i * (2 : Int) ^ (D - i) = (2 : Int) ^ D := by
    rw [← Int.pow_add, show i + (D - i) = D by omega]
  rw [h1, h2]
  calc coeff P i * ((2 : Int) ^ i * (a : Int) ^ i) * ((2 : Int) ^ (D - i) * ((2 : Int) ^ n) ^ (D - i))
      = coeff P i * ((2 : Int) ^ i * (2 : Int) ^ (D - i)) * ((a : Int) ^ i * ((2 : Int) ^ n) ^ (D - i)) := by
        let c := coeff P i; let p1 := (2 : Int) ^ i; let p2 := (a : Int) ^ i
        let p3 := (2 : Int) ^ (D - i); let p4 := ((2 : Int) ^ n) ^ (D - i)
        change c * (p1 * p2) * (p3 * p4) = c * (p1 * p3) * (p2 * p4)
        calc c * (p1 * p2) * (p3 * p4)
            = c * ((p1 * p2) * (p3 * p4)) := Int.mul_assoc _ _ _
          _ = c * (p1 * (p2 * (p3 * p4))) := by rw [Int.mul_assoc p1 p2]
          _ = c * (p1 * (p3 * (p2 * p4))) := by rw [Int.mul_left_comm p2 p3 p4]
          _ = c * ((p1 * p3) * (p2 * p4)) := by rw [← Int.mul_assoc p1 p3]
          _ = c * (p1 * p3) * (p2 * p4) := (Int.mul_assoc _ _ _).symm
    _ = (2 : Int) ^ D * (coeff P i * (a : Int) ^ i * ((2 : Int) ^ n) ^ (D - i)) := by
        rw [h3, Int.mul_comm (coeff P i) ((2 : Int) ^ D), Int.mul_assoc, Int.mul_assoc]

theorem polyEvalDyadic_step_D (P : List Int) (D a n : Nat) (hgt : ∀ k > D, coeff P k = 0) :
    polyEvalDyadic P (D + 1) a n = (2 : Int) ^ n * polyEvalDyadic P D a n := by
  unfold polyEvalDyadic
  rw [List.range_succ, List.map_append, listSumInt_append]
  simp only [List.map_cons, List.map_nil, listSumInt_cons, listSumInt_nil, Int.add_zero,
             hgt (D + 1) (by omega), Int.zero_mul]
  have hsc : ∀ (L : List Nat) (f : Nat → Int),
      (2 : Int) ^ n * listSumInt (L.map f) = listSumInt (L.map (fun i => (2 : Int) ^ n * f i)) := by
    intro L f; induction L with | nil => simp | cons _ _ ih => simp [ih, Int.mul_add]
  rw [hsc]
  apply congrArg listSumInt
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have hsub : D + 1 - i = (D - i) + 1 := by omega
  rw [hsub, Int.pow_succ, Int.mul_comm (((2 : Int) ^ n) ^ (D - i)) ((2 : Int) ^ n)]
  rw [Int.mul_left_comm (coeff P i * (a : Int) ^ i)]

theorem polyEvalDyadic_mul (P Q : List Int) (D1 D2 a n : Nat)
    (hP : ∀ k > D1, coeff P k = 0) (hQ : ∀ k > D2, coeff Q k = 0) :
    polyEvalDyadic (polyMul P Q) (D1 + D2) a n =
      polyEvalDyadic P D1 a n * polyEvalDyadic Q D2 a n := by
  -- Induction on D1 using P = [c0] + X * P'
  induction D1 generalizing P with
  | zero =>
    have hP0 : PolyEq P [coeff P 0] := fun k => by
      cases k with | zero => rfl | succ k' => exact hP (k' + 1) (by omega)
    have hmul : PolyEq (polyMul P Q) (polyScaleInt (coeff P 0) Q) :=
      polyEq_trans (polyMul_congr hP0 (polyEq_refl Q)) (fun k => by
        simp only [polyMul, coeff_add, coeff_scale]; cases k <;> simp)
    rw [polyEvalDyadic_congr hmul (0 + D2) a n, Nat.zero_add,
        polyEvalDyadic_congr hP0 0 a n, polyEvalDyadic_const]
    simp only [Int.pow_zero, Int.mul_one]
    unfold polyEvalDyadic
    have hsc : ∀ (L : List Nat) (f : Nat → Int),
        coeff P 0 * listSumInt (L.map f) = listSumInt (L.map (fun i => coeff P 0 * f i)) := by
      intro L f; induction L with | nil => simp | cons _ _ ih => simp [ih, Int.mul_add]
    rw [hsc]; apply congrArg listSumInt; apply List.map_congr_left
    intro i _; rw [coeff_scale, Int.mul_assoc (coeff P 0), Int.mul_assoc (coeff P 0)]
  | succ m ih =>
    cases P with
    | nil =>
      have h0 : polyEvalDyadic [] (m + 1) a n = 0 := by
        unfold polyEvalDyadic
        have : ∀ L : List Nat, listSumInt (L.map (fun i => (0 : Int) * (a : Int) ^ i * ((2 : Int) ^ n) ^ (m + 1 - i))) = 0 := by
          intro L; induction L with | nil => rfl | cons _ _ ihL => simp only [List.map_cons, listSumInt_cons, ihL, Int.add_zero]; simp
        exact this _
      have h0' : polyEvalDyadic [] (m + 1 + D2) a n = 0 := by
        unfold polyEvalDyadic
        have : ∀ L : List Nat, listSumInt (L.map (fun i => (0 : Int) * (a : Int) ^ i * ((2 : Int) ^ n) ^ (m + 1 + D2 - i))) = 0 := by
          intro L; induction L with | nil => rfl | cons _ _ ihL => simp only [List.map_cons, listSumInt_cons, ihL, Int.add_zero]; simp
        exact this _
      simp [polyMul, h0, h0']
    | cons c ps =>
      -- Helper: polyEvalDyadic (c :: ps) (m + 1) = c * (2^n)^(m+1) + a * polyEvalDyadic ps m
      have hcons : ∀ (c0 : Int) (R : List Int) (D : Nat),
          polyEvalDyadic (c0 :: R) (D + 1) a n =
            c0 * ((2 : Int) ^ n) ^ (D + 1) + (a : Int) * polyEvalDyadic R D a n := by
        intro c0 R D
        unfold polyEvalDyadic
        have hr : List.range (D + 2) = 0 :: (List.range (D + 1)).map (· + 1) := List.range_succ_eq_map
        rw [hr, List.map_cons, listSumInt_cons, List.map_map]
        simp only [Function.comp_def, coeff_cons_zero, Int.pow_zero, Int.mul_one, Nat.sub_zero, coeff_cons_succ]
        congr 1
        have hsc : ∀ (L : List Nat) (f : Nat → Int),
            (a : Int) * listSumInt (L.map f) = listSumInt (L.map (fun i => (a : Int) * f i)) := by
          intro L f; induction L with | nil => simp | cons _ _ ihL => simp [ihL, Int.mul_add]
        rw [hsc]; apply congrArg listSumInt; apply List.map_congr_left
        intro i _
        rw [show D + 1 - (i + 1) = D - i by omega, Int.pow_succ, Int.mul_comm ((a : Int) ^ i) (a : Int)]
        rw [Int.mul_left_comm (coeff R i), Int.mul_assoc]
      have h1 : PolyEq (polyMul (c :: ps) Q) (polyAddInt (polyScaleInt c Q) (0 :: polyMul ps Q)) :=
        polyEq_refl _
      rw [show (m + 1) + D2 = (m + D2) + 1 by omega]
      rw [polyEvalDyadic_congr h1, polyEvalDyadic_add]
      -- First part: polyEvalDyadic (polyScaleInt c Q) (m + D2 + 1) = c * (2^n)^(m + 1) * polyEvalDyadic Q D2
      have hp1 : polyEvalDyadic (polyScaleInt c Q) (m + D2 + 1) a n =
          c * ((2 : Int) ^ n) ^ (m + 1) * polyEvalDyadic Q D2 a n := by
        have hsc : polyEvalDyadic (polyScaleInt c Q) (m + D2 + 1) a n =
            c * polyEvalDyadic Q (m + D2 + 1) a n := by
          unfold polyEvalDyadic
          have hf : ∀ (L : List Nat) (f : Nat → Int),
              c * listSumInt (L.map f) = listSumInt (L.map (fun i => c * f i)) := by
            intro L f; induction L with | nil => simp | cons _ _ ihL => simp [ihL, Int.mul_add]
          rw [hf]; apply congrArg listSumInt; apply List.map_congr_left
          intro i _; rw [coeff_scale, Int.mul_assoc c, Int.mul_assoc c]
        have hstep : ∀ (d : Nat), polyEvalDyadic Q (D2 + d) a n = ((2 : Int) ^ n) ^ d * polyEvalDyadic Q D2 a n := by
          intro d; induction d with
          | zero => simp
          | succ d' ihd =>
            rw [show D2 + (d' + 1) = (D2 + d') + 1 by omega,
                polyEvalDyadic_step_D Q (D2 + d') a n (fun k hk => hQ k (by omega)), ihd,
                ← Int.mul_assoc, Int.pow_succ, Int.mul_comm ((2 : Int) ^ n) (((2 : Int) ^ n) ^ d')]
        rw [hsc, show m + D2 + 1 = D2 + (m + 1) by omega, hstep (m + 1), Int.mul_assoc]
      -- Second part: polyEvalDyadic (0 :: polyMul ps Q) (m + D2 + 1) = a * polyEvalDyadic ps m * polyEvalDyadic Q D2
      have hp2 : polyEvalDyadic (0 :: polyMul ps Q) (m + D2 + 1) a n =
          (a : Int) * polyEvalDyadic ps m a n * polyEvalDyadic Q D2 a n := by
        rw [hcons 0 (polyMul ps Q) (m + D2), Int.zero_mul, Int.zero_add,
            ih (P := ps) (fun k hk => hP (k + 1) (by omega)), Int.mul_assoc]
      rw [hp1, hp2, hcons c ps m, Int.add_mul]

theorem polyEvalDyadic_pow (P : List Int) (D L a n : Nat) (hP : ∀ k > D, coeff P k = 0) :
    polyEvalDyadic (polyPow P L) (D * L) a n = (polyEvalDyadic P D a n) ^ L := by
  induction L with
  | zero =>
    simp only [Nat.mul_zero, polyPow, Int.pow_zero]
    rw [polyEvalDyadic_const]; simp
  | succ l ihl =>
    have hPl : ∀ k > D * l, coeff (polyPow P l) k = 0 := by
      -- Induction on l
      clear ihl
      induction l with
      | zero => intro k hk; cases k with | zero => omega | succ _ => rfl
      | succ l' ihl' =>
        intro k hk
        simp only [polyPow, coeff_mul]
        have h0 : ∀ (M : List Nat),
            listSumInt (M.map (fun i => coeff (polyPow P l') i * coeff P (k - i))) = 0 := by
          intro M; induction M with
          | nil => rfl
          | cons x xs ihM =>
            simp only [List.map_cons, listSumInt_cons, ihM, Int.add_zero]
            by_cases hx : x > D * l'
            · rw [ihl' x hx, Int.zero_mul]
            · rw [hP (k - x) (by rw [Nat.mul_succ] at hk; omega), Int.mul_zero]
        exact h0 _
    rw [Nat.mul_succ, polyPow, polyEvalDyadic_mul (polyPow P l) P (D * l) D a n hPl hP, ihl, Int.pow_succ]

theorem polyEvalDyadic_at_two (P : List Int) (D n : Nat) (hP : ∀ k > D, coeff P k = 0) :
    polyEvalDyadic P D (2 * 2 ^ n) n = polyEvalInt P 2 * ((2 : Int) ^ n) ^ D := by
  induction n with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, Int.pow_zero, Int.one_pow, Int.mul_one]
    unfold polyEvalDyadic
    have hgen : ∀ (k : Nat) (Q : List Int), (∀ j > k, coeff Q j = 0) →
        listSumInt ((List.range (k + 1)).map (fun i => coeff Q i * (2 : Int) ^ i * 1)) = polyEvalInt Q 2 := by
      intro k
      induction k with
      | zero =>
        intro Q hQ
        cases Q with
        | nil => simp [List.range_succ, polyEvalInt]
        | cons c cs =>
          have hcs : PolyEq cs [] := fun j => hQ (j + 1) (by omega)
          rw [polyEvalInt_congr (show PolyEq (c :: cs) [c] from fun j => by cases j with | zero => rfl | succ j' => exact hcs j')]
          simp [List.range_succ, polyEvalInt]
      | succ k' ihk =>
        intro Q hQ
        cases Q with
        | nil =>
          have h0 : ∀ L : List Nat, listSumInt (L.map (fun i => (0 : Int) * (2 : Int) ^ i * 1)) = 0 := by
            intro L; induction L with | nil => rfl | cons _ _ ih => simp only [List.map_cons, listSumInt_cons, ih, Int.add_zero]; simp
          exact h0 _
        | cons c cs =>
          have hr : List.range (k' + 2) = 0 :: (List.range (k' + 1)).map (· + 1) := List.range_succ_eq_map
          rw [hr, List.map_cons, listSumInt_cons, List.map_map]
          simp only [Function.comp_def, coeff_cons_zero, Int.pow_zero, Int.mul_one, coeff_cons_succ, polyEvalInt]
          congr 1
          rw [← ihk cs (fun j hj => hQ (j + 1) (by omega))]
          have hsc : ∀ (L : List Nat) (f : Nat → Int),
              (2 : Int) * listSumInt (L.map f) = listSumInt (L.map (fun i => (2 : Int) * f i)) := by
            intro L f; induction L with | nil => simp | cons _ _ ih => simp [ih, Int.mul_add]
          rw [hsc]; apply congrArg listSumInt; apply List.map_congr_left
          intro i _; rw [Int.pow_succ, Int.mul_comm ((2 : Int) ^ i) 2, Int.mul_left_comm (coeff cs i), Int.mul_one]
    have h1 : (List.range (D + 1)).map (fun i => coeff P i * (2 : Int) ^ i * (1 : Int) ^ (D - i)) =
              (List.range (D + 1)).map (fun i => coeff P i * (2 : Int) ^ i * 1) := by
      apply List.map_congr_left; intro i _; rw [Int.one_pow]
    change listSumInt ((List.range (D + 1)).map (fun i => coeff P i * (2 : Int) ^ i * (1 : Int) ^ (D - i))) = _
    rw [h1]; exact hgen D P hP
  | succ m ihm =>
    rw [show 2 * 2 ^ (m + 1) = 2 * (2 * 2 ^ m) by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (2 * 2 ^ m) 2]]
    rw [polyEvalDyadic_scale_step P D (2 * 2 ^ m) m, ihm]
    rw [Int.pow_succ, Int.mul_comm ((2 : Int) ^ m) 2, Int.mul_pow, Int.mul_left_comm]

theorem polyEvalDyadic_at_zero (P : List Int) (D n : Nat) :
    polyEvalDyadic P D 0 n = coeff P 0 * ((2 : Int) ^ n) ^ D := by
  unfold polyEvalDyadic
  have hr : List.range (D + 1) = 0 :: (List.range D).map (· + 1) := List.range_succ_eq_map
  rw [hr, List.map_cons, listSumInt_cons, List.map_map]
  simp only [Function.comp_def, Int.pow_zero, Int.mul_one, Nat.sub_zero]
  have h0 : ∀ (L : List Nat),
      listSumInt (L.map (fun i => coeff P (i + 1) * ((0 : Nat) : Int) ^ (i + 1) * ((2 : Int) ^ n) ^ (D - (i + 1)))) = 0 := by
    intro L; induction L with
    | nil => rfl
    | cons _ _ ih =>
      rw [List.map_cons, listSumInt_cons, ih, Int.add_zero, Int.pow_succ]
      simp
  rw [h0, Int.add_zero]

/-- Norm bound `∑_{i=0}^D |c_i| * 2^i` on `[0, 2]`. -/
def polyNorm2 (P : List Int) (D : Nat) : Nat :=
  listSumNat ((List.range (D + 1)).map (fun i => (coeff P i).natAbs * 2 ^ i))

/-- Lipschitz constant `∑_{i=1}^D |c_i| * i * 2^i` on `[0, 2]` (for step size `2 / 2^n`, bound is `2 * polyLip2`). -/
def polyLip2 (P : List Int) (D : Nat) : Nat :=
  listSumNat ((List.range (D + 1)).map (fun i => (coeff P i).natAbs * i * 2 ^ i))

theorem listSumInt_natAbs_le (L : List Int) :
    (listSumInt L).natAbs ≤ listSumNat (L.map Int.natAbs) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [listSumInt_cons, List.map_cons, listSumNat_cons]
    have h1 : (x + listSumInt xs).natAbs ≤ x.natAbs + (listSumInt xs).natAbs := Int.natAbs_add_le x _
    omega

theorem polyEvalDyadic_abs_le (P : List Int) (D a n : Nat) (ha : a ≤ 2 * 2 ^ n) :
    (polyEvalDyadic P D a n).natAbs ≤ polyNorm2 P D * (2 ^ n) ^ D := by
  unfold polyEvalDyadic polyNorm2
  have h1 := listSumInt_natAbs_le ((List.range (D + 1)).map (fun i => coeff P i * (a : Int) ^ i * ((2 : Int) ^ n) ^ (D - i)))
  rw [List.map_map] at h1
  have hterm : ∀ (L : List Nat), (∀ i ∈ L, i ≤ D) →
      listSumNat (L.map (fun i => (coeff P i * (a : Int) ^ i * ((2 : Int) ^ n) ^ (D - i)).natAbs)) ≤
      listSumNat (L.map (fun i => (coeff P i).natAbs * 2 ^ i)) * (2 ^ n) ^ D := by
    intro L hL
    induction L with
    | nil => simp
    | cons i is ih =>
      have hi := hL i (by simp)
      simp only [List.map_cons, listSumNat_cons, Nat.add_mul]
      have hih := ih (fun j hj => hL j (by simp [hj]))
      have hcur : (coeff P i * (a : Int) ^ i * ((2 : Int) ^ n) ^ (D - i)).natAbs ≤
          (coeff P i).natAbs * 2 ^ i * (2 ^ n) ^ D := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
            Int.natAbs_natCast, Int.natAbs_pow]
        have h2abs : (2 : Int).natAbs = 2 := rfl
        rw [h2abs]
        have hap : a ^ i ≤ (2 * 2 ^ n) ^ i := Nat.pow_le_pow_left ha i
        rw [Nat.mul_pow] at hap
        have hpow : (2 ^ n) ^ i * (2 ^ n) ^ (D - i) = (2 ^ n) ^ D := by
          rw [← Nat.pow_add, show i + (D - i) = D by omega]
        calc (coeff P i).natAbs * a ^ i * (2 ^ n) ^ (D - i)
            ≤ (coeff P i).natAbs * (2 ^ i * (2 ^ n) ^ i) * (2 ^ n) ^ (D - i) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hap)
          _ = (coeff P i).natAbs * 2 ^ i * ((2 ^ n) ^ i * (2 ^ n) ^ (D - i)) := by
              rw [← Nat.mul_assoc (coeff P i).natAbs (2 ^ i) ((2 ^ n) ^ i), Nat.mul_assoc ((coeff P i).natAbs * 2 ^ i)]
          _ = (coeff P i).natAbs * 2 ^ i * (2 ^ n) ^ D := by rw [hpow]
      omega
  have h2 := hterm (List.range (D + 1)) (fun i hi => by rw [List.mem_range] at hi; omega)
  exact Nat.le_trans h1 h2

/-- Elementary binomial difference bound: `(a + 2)^i - a^i ≤ 2 * i * (a + 2)^(i - 1)`. -/
theorem nat_pow_add2_sub_le (a i : Nat) :
    (a + 2) ^ i - a ^ i ≤ 2 * i * (a + 2) ^ (i - 1) := by
  induction i with
  | zero => simp
  | succ k ih =>
    simp only [Nat.add_sub_cancel]
    have hstep : (a + 2) ^ (k + 1) - a ^ (k + 1) =
        2 * (a + 2) ^ k + a * ((a + 2) ^ k - a ^ k) := by
      have hle : a ^ k ≤ (a + 2) ^ k := Nat.pow_le_pow_left (by omega) k
      have h1 : (a + 2) ^ (k + 1) = (a + 2) * (a + 2) ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2 : a ^ (k + 1) = a * a ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h1, h2, Nat.add_mul, Nat.mul_sub]
      have hle2 : a * a ^ k ≤ a * (a + 2) ^ k := Nat.mul_le_mul_left a hle
      omega
    rw [hstep]
    have h2 : a * ((a + 2) ^ k - a ^ k) ≤ (a + 2) * (2 * k * (a + 2) ^ (k - 1)) :=
      Nat.mul_le_mul (by omega) ih
    have h3 : (a + 2) * (2 * k * (a + 2) ^ (k - 1)) ≤ 2 * k * (a + 2) ^ k := by
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_left_comm (a + 2) (2 * (k' + 1)), Nat.mul_comm (a + 2) ((a + 2) ^ k'), ← Nat.pow_succ]
        exact Nat.le_refl _
    have h4 : 2 * (a + 2) ^ k + 2 * k * (a + 2) ^ k = 2 * (k + 1) * (a + 2) ^ k := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_comm]
    omega

/-- Lipschitz bound for step size `2 / 2^n` on `[0, 2]`:
    `|P((a+2)/2^n) - P(a/2^n)| * 2^(n*D) ≤ 2 * polyLip2 P D * (2^n)^(D - 1)` when `D ≥ 1`. -/
theorem polyEvalDyadic_lipschitz (P : List Int) (D a n : Nat) (hD : D ≥ 1) (ha : a + 2 ≤ 2 * 2 ^ n) :
    (polyEvalDyadic P D (a + 2) n - polyEvalDyadic P D a n).natAbs ≤
      2 * polyLip2 P D * (2 ^ n) ^ (D - 1) := by
  unfold polyEvalDyadic polyLip2
  have hsub : ∀ (L : List Nat) (f g : Nat → Int),
      listSumInt (L.map f) - listSumInt (L.map g) = listSumInt (L.map (fun i => f i - g i)) := by
    intro L f g; induction L with | nil => simp | cons _ _ ih => simp; omega
  rw [hsub]
  have h1 := listSumInt_natAbs_le ((List.range (D + 1)).map (fun i =>
    coeff P i * ((a + 2 : Nat) : Int) ^ i * ((2 : Int) ^ n) ^ (D - i) -
    coeff P i * (a : Int) ^ i * ((2 : Int) ^ n) ^ (D - i)))
  rw [List.map_map] at h1
  have hterm : ∀ (L : List Nat), (∀ i ∈ L, i ≤ D) →
      listSumNat (L.map (fun i =>
        (coeff P i * ((a + 2 : Nat) : Int) ^ i * ((2 : Int) ^ n) ^ (D - i) -
         coeff P i * (a : Int) ^ i * ((2 : Int) ^ n) ^ (D - i)).natAbs)) ≤
      2 * listSumNat (L.map (fun i => (coeff P i).natAbs * i * 2 ^ i)) * (2 ^ n) ^ (D - 1) := by
    intro L hL
    induction L with
    | nil => simp
    | cons i is ih =>
      have hi := hL i (by simp)
      simp only [List.map_cons, listSumNat_cons, Nat.mul_add, Nat.add_mul]
      have hih := ih (fun j hj => hL j (by simp [hj]))
      have hcur : (coeff P i * ((a + 2 : Nat) : Int) ^ i * ((2 : Int) ^ n) ^ (D - i) -
                   coeff P i * (a : Int) ^ i * ((2 : Int) ^ n) ^ (D - i)).natAbs ≤
                  2 * ((coeff P i).natAbs * i * 2 ^ i) * (2 ^ n) ^ (D - 1) := by
        cases i with
        | zero => simp
        | succ i' =>
          have hfac : coeff P (i' + 1) * ((a + 2 : Nat) : Int) ^ (i' + 1) * ((2 : Int) ^ n) ^ (D - (i' + 1)) -
                      coeff P (i' + 1) * (a : Int) ^ (i' + 1) * ((2 : Int) ^ n) ^ (D - (i' + 1)) =
                      coeff P (i' + 1) * ((((a + 2) ^ (i' + 1) - a ^ (i' + 1) : Nat) : Int)) * ((2 : Int) ^ n) ^ (D - (i' + 1)) := by
            have hle : a ^ (i' + 1) ≤ (a + 2) ^ (i' + 1) := Nat.pow_le_pow_left (by omega) _
            have hcast : (((a + 2) ^ (i' + 1) - a ^ (i' + 1) : Nat) : Int) =
                ((a + 2 : Nat) : Int) ^ (i' + 1) - (a : Int) ^ (i' + 1) := by
              rw [← Int.natCast_pow, ← Int.natCast_pow]; omega
            rw [hcast, Int.mul_sub, Int.sub_mul]
          rw [hfac, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow, Int.natAbs_pow]
          have h2abs : (2 : Int).natAbs = 2 := rfl
          rw [h2abs]
          have hdiff := nat_pow_add2_sub_le a (i' + 1)
          simp only [Nat.add_sub_cancel] at hdiff
          have hpow2 : (a + 2) ^ i' ≤ (2 * 2 ^ n) ^ i' := Nat.pow_le_pow_left ha i'
          rw [Nat.mul_pow] at hpow2
          have hpow_comb : (2 ^ n) ^ i' * (2 ^ n) ^ (D - (i' + 1)) = (2 ^ n) ^ (D - 1) := by
            rw [← Nat.pow_add, show i' + (D - (i' + 1)) = D - 1 by omega]
          have h2le : 2 ^ i' ≤ 2 ^ (i' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          calc (coeff P (i' + 1)).natAbs * ((a + 2) ^ (i' + 1) - a ^ (i' + 1)) * (2 ^ n) ^ (D - (i' + 1))
              ≤ (coeff P (i' + 1)).natAbs * (2 * (i' + 1) * (2 ^ i' * (2 ^ n) ^ i')) * (2 ^ n) ^ (D - (i' + 1)) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_trans hdiff (Nat.mul_le_mul_left _ hpow2)))
            _ = 2 * ((coeff P (i' + 1)).natAbs * (i' + 1) * 2 ^ i') * ((2 ^ n) ^ i' * (2 ^ n) ^ (D - (i' + 1))) := by
                let c := (coeff P (i' + 1)).natAbs; let k := i' + 1; let t1 := 2 ^ i'
                let t2 := (2 ^ n) ^ i'; let t3 := (2 ^ n) ^ (D - (i' + 1))
                change c * (2 * k * (t1 * t2)) * t3 = 2 * (c * k * t1) * (t2 * t3)
                calc c * (2 * k * (t1 * t2)) * t3
                    = c * ((2 * k * t1) * t2) * t3 := by rw [← Nat.mul_assoc (2 * k) t1 t2]
                  _ = (c * (2 * k * t1)) * (t2 * t3) := by rw [← Nat.mul_assoc c, Nat.mul_assoc]
                  _ = (2 * (c * k * t1)) * (t2 * t3) := by
                        congr 1
                        rw [Nat.mul_assoc 2 k t1, Nat.mul_left_comm c 2, ← Nat.mul_assoc c k t1]
            _ ≤ 2 * ((coeff P (i' + 1)).natAbs * (i' + 1) * 2 ^ (i' + 1)) * (2 ^ n) ^ (D - 1) := by
                rw [hpow_comb]
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2le))
      omega
  have h2 := hterm (List.range (D + 1)) (fun i hi => by rw [List.mem_range] at hi; omega)
  exact Nat.le_trans h1 h2

/-- Check if `S_d(a / 2^n) > 0` for all `1 ≤ d ≤ p`. -/
def allChebPos (p a n : Nat) : Bool :=
  ((List.range p).map (· + 1)).all (fun d => decide (polyEvalDyadic (chebS d) p a n > 0))

theorem allChebPos_eq_true_iff (p a n : Nat) :
    allChebPos p a n = true ↔ ∀ d, 1 ≤ d → d ≤ p → polyEvalDyadic (chebS d) p a n > 0 := by
  unfold allChebPos
  rw [List.all_eq_true]
  constructor
  · intro h d hd1 hd2
    have hmem : d ∈ (List.range p).map (· + 1) := (mem_range_map_succ p d).mpr ⟨hd1, hd2⟩
    exact of_decide_eq_true (h d hmem)
  · intro h d hd
    have hb := (mem_range_map_succ p d).mp hd
    exact decide_eq_true (h d hb.1 hb.2)

/-- Bisection of `[0, 2]` maintaining `¬ allChebPos p a_n n` and `allChebPos p (a_n + 2) n`. -/
def bisectCheb (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let a := bisectCheb p n
    if allChebPos p (2 * a + 2) (n + 1) then 2 * a else 2 * a + 2

theorem bisectCheb_spec (p : Nat) (hp : p ≥ 2) (n : Nat) :
    let a := bisectCheb p n
    a + 2 ≤ 2 * 2 ^ n ∧
    allChebPos p a n = false ∧
    allChebPos p (a + 2) n = true := by
  induction n with
  | zero =>
    dsimp [bisectCheb]
    refine ⟨by omega, ?_, ?_⟩
    · -- At a = 0, S_2(0) = 0 ≤ 0!
      by_cases h : allChebPos p 0 0 = true
      · exfalso
        have h2 := (allChebPos_eq_true_iff p 0 0).mp h 2 (by omega) hp
        rw [polyEvalDyadic_at_zero] at h2
        have hc2 : coeff (chebS 2) 0 = 0 := by
          simp [chebS, polySub, polyAddInt, polyNeg, polyMul, polyScaleInt]
        rw [hc2, Int.zero_mul] at h2; omega
      · cases hb : allChebPos p 0 0 with
        | false => rfl
        | true => exact absurd hb h
    · rw [allChebPos_eq_true_iff]
      intro d hd1 hd2
      have h2 := polyEvalDyadic_at_two (chebS d) p 0 (fun k hk => chebS_coeff_gt d k (by omega))
      simp only [Nat.pow_zero, Nat.mul_one, Int.pow_zero, Int.one_pow, Int.mul_one] at h2
      rw [h2, chebS_eval_two]; omega
  | succ m ih =>
    rcases ih with ⟨hle, hfalse, htrue⟩
    let a := bisectCheb p m
    have hscale_pos : ∀ x, allChebPos p (2 * x) (m + 1) = allChebPos p x m := by
      intro x
      have hiff : allChebPos p (2 * x) (m + 1) = true ↔ allChebPos p x m = true := by
        rw [allChebPos_eq_true_iff, allChebPos_eq_true_iff]
        constructor
        · intro h d hd1 hd2
          have hd' := h d hd1 hd2
          rw [polyEvalDyadic_scale_step] at hd'
          have h2p : (2 : Int) ^ p > 0 := by
            have : (2 : Nat) ^ p ≥ 1 := Nat.one_le_pow p 2 (by omega)
            have hcast : ((2 : Nat) ^ p : Int) = (2 : Int) ^ p := Int.natCast_pow 2 p
            omega
          by_cases hpos : polyEvalDyadic (chebS d) p x m > 0
          · exact hpos
          · exfalso
            have : (2 : Int) ^ p * polyEvalDyadic (chebS d) p x m ≤ 0 :=
              Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
            omega
        · intro h d hd1 hd2
          rw [polyEvalDyadic_scale_step]
          have h2p : (2 : Int) ^ p > 0 := by
            have : (2 : Nat) ^ p ≥ 1 := Nat.one_le_pow p 2 (by omega)
            have hcast : ((2 : Nat) ^ p : Int) = (2 : Int) ^ p := Int.natCast_pow 2 p
            omega
          exact Int.mul_pos h2p (h d hd1 hd2)
      cases h1 : allChebPos p (2 * x) (m + 1) <;> cases h2 : allChebPos p x m
      · rfl
      · exact absurd (hiff.mpr h2) (by rw [h1]; decide)
      · exact absurd (hiff.mp h1) (by rw [h2]; decide)
      · rfl
    dsimp [bisectCheb]
    cases hmid : allChebPos p (2 * a + 2) (m + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨by rw [Nat.pow_succ]; omega, hmid, ?_⟩
      rw [show 2 * a + 2 + 2 = 2 * (a + 2) by omega, hscale_pos, htrue]
    · simp only [↓reduceIte]
      refine ⟨by rw [Nat.pow_succ]; omega, ?_, hmid⟩
      rw [hscale_pos, hfalse]

theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; omega

/-- **Main Non-Divisibility Theorem (via Pure-Integer Dyadic Bisection)**:
    For any `p ≥ 2`, `L : Nat`, list `ds` of indices with `∀ d ∈ ds, 1 ≤ d ∧ d < p`,
    and `c ≥ 1`, let `F(u) = (4 - u^2)^L * ∏_{d ∈ ds} S_d(u)`.
    Then `S_p(u)` does NOT divide `F(u) + c` in `ℤ[u]`! -/
theorem chebS_not_dvd_pos_plus_const {p L : Nat} (hp : p ≥ 2) (ds : List Nat)
    (hds : ∀ d ∈ ds, 1 ≤ d ∧ d < p) {c : Int} (hc : c ≥ 1) :
    let F := polyMul (polyPow [4, 0, -1] L) (polyListProd (ds.map chebS))
    ¬ PolyDvd (chebS p) (polyAddInt F [c]) := by
  intro F ⟨G, hG⟩
  -- Degree bounds for F and G
  let D_ds := listSumNat (ds.map (fun d => d - 1))
  have hds_deg : ∀ k > D_ds, coeff (polyListProd (ds.map chebS)) k = 0 := by
    have hgen : ∀ (es : List Nat), (∀ d ∈ es, 1 ≤ d ∧ d < p) →
        ∀ k > listSumNat (es.map (fun d => d - 1)), coeff (polyListProd (es.map chebS)) k = 0 := by
      intro es hes
      induction es with
      | nil => intro k hk; cases k with | zero => simp at hk | succ _ => rfl
      | cons d rest ih =>
        intro k hk
        simp only [List.map_cons, polyListProd, listSumNat_cons] at hk ⊢
        rw [coeff_mul]
        have h0 : ∀ (M : List Nat),
            listSumInt (M.map (fun i => coeff (chebS d) i * coeff (polyListProd (rest.map chebS)) (k - i))) = 0 := by
          intro M; induction M with
          | nil => rfl
          | cons x xs ihM =>
            simp only [List.map_cons, listSumInt_cons, ihM, Int.add_zero]
            by_cases hx : x ≥ d
            · rw [chebS_coeff_gt d x hx, Int.zero_mul]
            · have hd1 := (hes d (by simp)).1
              rw [ih (fun r hr => hes r (by simp [hr])) (k - x) (by omega), Int.mul_zero]
        exact h0 _
    exact hgen ds hds
  have h4u_deg : ∀ k > 2 * L, coeff (polyPow [4, 0, -1] L) k = 0 := by
    have h1 : ∀ k > 2, coeff [4, 0, -1] k = 0 := fun k hk => by
      cases k with | zero => omega | succ k1 => cases k1 with | zero => omega | succ k2 => cases k2 with | zero => omega | succ _ => rfl
    have hgen : ∀ (m : Nat) k, k > 2 * m → coeff (polyPow [4, 0, -1] m) k = 0 := by
      intro m
      induction m with
      | zero => intro k hk; cases k with | zero => omega | succ _ => rfl
      | succ l ihl =>
        intro k hk; simp only [polyPow, coeff_mul]
        have h0 : ∀ (M : List Nat),
            listSumInt (M.map (fun i => coeff (polyPow [4, 0, -1] l) i * coeff [4, 0, -1] (k - i))) = 0 := by
          intro M; induction M with
          | nil => rfl
          | cons x xs ihM =>
            simp only [List.map_cons, listSumInt_cons, ihM, Int.add_zero]
            by_cases hx : x > 2 * l
            · rw [ihl x hx, Int.zero_mul]
            · rw [h1 (k - x) (by omega), Int.mul_zero]
        exact h0 _
    exact hgen L
  let D_F := 2 * L + D_ds
  have hF_deg : ∀ k > D_F, coeff F k = 0 := by
    intro k hk; dsimp [F]; rw [coeff_mul]
    have h0 : ∀ (M : List Nat),
        listSumInt (M.map (fun i => coeff (polyPow [4, 0, -1] L) i * coeff (polyListProd (ds.map chebS)) (k - i))) = 0 := by
      intro M; induction M with
      | nil => rfl
      | cons x xs ihM =>
        simp only [List.map_cons, listSumInt_cons, ihM, Int.add_zero]
        by_cases hx : x > 2 * L
        · rw [h4u_deg x hx, Int.zero_mul]
        · rw [hds_deg (k - x) (by omega), Int.mul_zero]
    exact h0 _
  let D_G := G.length
  have hG_deg : ∀ k > D_G, coeff G k = 0 := fun k hk => coeff_eq_zero_of_ge (by omega)
  let D_tot := max D_F (p + D_G)
  -- Uniform norm and Lipschitz bounds across all S_d (0 ≤ d ≤ p) and G!
  let M_S := listSumNat ((List.range (p + 1)).map (fun d => polyNorm2 (chebS d) p)) + 1
  let L_S := listSumNat ((List.range (p + 1)).map (fun d => polyLip2 (chebS d) p)) + 1
  let M_G := polyNorm2 G (D_tot - p) + 1
  have hM_S_bound : ∀ d ≤ p, polyNorm2 (chebS d) p ≤ M_S := by
    intro d hd
    have hmem : ∀ (L : List Nat) (x : Nat), x ∈ L → x ≤ listSumNat L := by
      intro L x hx; induction L with
      | nil => simp at hx
      | cons y ys ih =>
        rcases List.mem_cons.mp hx with rfl | hys
        · simp
        · have := ih hys; simp; omega
    have h1 := hmem ((List.range (p + 1)).map (fun d => polyNorm2 (chebS d) p)) (polyNorm2 (chebS d) p)
      (List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), rfl⟩)
    omega
  have hL_S_bound : ∀ d ≤ p, polyLip2 (chebS d) p ≤ L_S := by
    intro d hd
    have hmem : ∀ (L : List Nat) (x : Nat), x ∈ L → x ≤ listSumNat L := by
      intro L x hx; induction L with
      | nil => simp at hx
      | cons y ys ih =>
        rcases List.mem_cons.mp hx with rfl | hys
        · simp
        · have := ih hys; simp; omega
    have h1 := hmem ((List.range (p + 1)).map (fun d => polyLip2 (chebS d) p)) (polyLip2 (chebS d) p)
      (List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), rfl⟩)
    omega
  -- Choose bisection depth n so 2^n exceeds all constants
  let n := 4 * L_S * L_S + 2 * M_S * L_S + 2 * L_S * M_G + 10
  have h2n_big : 4 * L_S * L_S + 2 * M_S * L_S + 2 * L_S * M_G + 10 < 2 ^ n := nat_lt_two_pow n
  have h2n_pos : 2 ^ n ≥ 1 := Nat.one_le_pow n 2 (by omega)
  let a := bisectCheb p n
  rcases bisectCheb_spec p hp n with ⟨ha_le, ha_false, hb_true⟩
  have hb_pos : ∀ d, 1 ≤ d → d ≤ p → polyEvalDyadic (chebS d) p (a + 2) n > 0 :=
    (allChebPos_eq_true_iff p (a + 2) n).mp hb_true
  -- Find least d0 ∈ {1, ..., p} with polyEvalDyadic (chebS d0) p a n ≤ 0
  have hex_le : ∃ d ≤ p, 1 ≤ d ∧ polyEvalDyadic (chebS d) p a n ≤ 0 := by
    by_cases h : ∃ d ≤ p, 1 ≤ d ∧ polyEvalDyadic (chebS d) p a n ≤ 0
    · exact h
    · exfalso
      have hall : allChebPos p a n = true := by
        rw [allChebPos_eq_true_iff]
        intro d hd1 hd2
        by_cases hpos : polyEvalDyadic (chebS d) p a n > 0
        · exact hpos
        · exact absurd ⟨d, hd2, hd1, by omega⟩ h
      rw [ha_false] at hall; simp at hall
  rcases hex_le with ⟨d1, hd1_le, hd1_ge, hd1_nonpos⟩
  rcases exists_least_nat (P := fun d => 1 ≤ d ∧ polyEvalDyadic (chebS d) p a n ≤ 0) ⟨hd1_ge, hd1_nonpos⟩
    with ⟨d0, hd0_le_d1, ⟨hd0_ge1, hd0_nonpos⟩, hd0_min⟩
  have hd0_le_p : d0 ≤ p := by omega
  -- d0 ≥ 2 (since S_1 = 1 > 0 everywhere)
  have hd0_ge2 : d0 ≥ 2 := by
    by_cases h : d0 ≥ 2
    · exact h
    · exfalso
      have hd0_1 : d0 = 1 := by omega
      subst hd0_1
      have h1 : polyEvalDyadic (chebS 1) p a n = ((2 : Int) ^ n) ^ p := by
        change polyEvalDyadic [1] p a n = _
        rw [polyEvalDyadic_const, Int.one_mul]
      have hpos : ((2 : Int) ^ n) ^ p > 0 := by
        have : (2 ^ n) ^ p ≥ 1 := Nat.one_le_pow p (2 ^ n) h2n_pos
        have hcast : (((2 ^ n) ^ p : Nat) : Int) = ((2 : Int) ^ n) ^ p := by
          rw [Int.natCast_pow, Int.natCast_pow]; rfl
        omega
      omega
  -- Prove d0 = p using Cassini identity S_{d0}^2 - S_{d0-1} * S_{d0+1} = 1!
  have hd0_eq_p : d0 = p := by
    by_cases heq : d0 = p
    · exact heq
    · exfalso
      have hd0_lt : d0 < p := by omega
      have hprev_pos : polyEvalDyadic (chebS (d0 - 1)) p a n > 0 := by
        by_cases hpos : polyEvalDyadic (chebS (d0 - 1)) p a n > 0
        · exact hpos
        · exact absurd ⟨by omega, by omega⟩ (hd0_min (d0 - 1) (by omega))
      -- Bound |S_{d0}(a)| ≤ 2 * L_S * (2^n)^(p-1) < (2^n)^p
      have hlip_d0 := polyEvalDyadic_lipschitz (chebS d0) p a n (by omega) ha_le
      have hlip_d0' : (polyEvalDyadic (chebS d0) p a n).natAbs ≤ 2 * L_S * (2 ^ n) ^ (p - 1) := by
        have hb0 := hb_pos d0 hd0_ge1 hd0_le_p
        have habs_le : (polyEvalDyadic (chebS d0) p a n).natAbs ≤
            (polyEvalDyadic (chebS d0) p (a + 2) n - polyEvalDyadic (chebS d0) p a n).natAbs := by omega
        exact Nat.le_trans habs_le (Nat.le_trans hlip_d0 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hL_S_bound d0 hd0_le_p))))
      -- Evaluate Cassini at (a, n): S_{d0}(a)^2 - S_{d0-1}(a) * S_{d0+1}(a) = (2^n)^(2*p)!
      have hcass := chebS_cassini d0 hd0_ge1
      have hcass_eval : polyEvalDyadic (chebS d0) p a n * polyEvalDyadic (chebS d0) p a n -
          polyEvalDyadic (chebS (d0 - 1)) p a n * polyEvalDyadic (chebS (d0 + 1)) p a n =
          ((2 : Int) ^ n) ^ (2 * p) := by
        have h1 := polyEvalDyadic_congr hcass (p + p) a n
        rw [polyEvalDyadic_sub,
            polyEvalDyadic_mul (chebS d0) (chebS d0) p p a n
              (fun k hk => chebS_coeff_gt d0 k (by omega)) (fun k hk => chebS_coeff_gt d0 k (by omega)),
            polyEvalDyadic_mul (chebS (d0 - 1)) (chebS (d0 + 1)) p p a n
              (fun k hk => chebS_coeff_gt (d0 - 1) k (by omega)) (fun k hk => chebS_coeff_gt (d0 + 1) k (by omega)),
            polyEvalDyadic_const, Int.one_mul, show p + p = 2 * p by omega] at h1
        exact h1
      -- Since |S_{d0}(a)| < (2^n)^p, S_{d0}(a)^2 < (2^n)^(2p), so S_{d0-1}(a) * S_{d0+1}(a) < 0 → S_{d0+1}(a) < 0!
      have h2np : (2 ^ n) ^ p = 2 ^ n * (2 ^ n) ^ (p - 1) := by
        have : p = (p - 1) + 1 := by omega
        conv => lhs; rw [this]
        rw [Nat.pow_succ, Nat.mul_comm]
      have hd0_lt_scale : (polyEvalDyadic (chebS d0) p a n).natAbs < (2 ^ n) ^ p := by
        have h1 : 2 * L_S < 2 ^ n := by
          have hge : 4 * L_S * 1 ≤ 4 * L_S * L_S := Nat.mul_le_mul_left (4 * L_S) (by omega)
          omega
        have h2 : 2 * L_S * (2 ^ n) ^ (p - 1) < 2 ^ n * (2 ^ n) ^ (p - 1) :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.one_le_pow _ _ h2n_pos)
        rw [h2np]; omega
      have hnext_neg : polyEvalDyadic (chebS (d0 + 1)) p a n < 0 := by
        by_cases hneg : polyEvalDyadic (chebS (d0 + 1)) p a n < 0
        · exact hneg
        · exfalso
          have hprod_nn : polyEvalDyadic (chebS (d0 - 1)) p a n * polyEvalDyadic (chebS (d0 + 1)) p a n ≥ 0 :=
            Int.mul_nonneg (by omega) (by omega)
          have hsq_lt : (polyEvalDyadic (chebS d0) p a n).natAbs * (polyEvalDyadic (chebS d0) p a n).natAbs <
              (2 ^ n) ^ p * (2 ^ n) ^ p := Nat.mul_lt_mul_of_lt_of_lt hd0_lt_scale hd0_lt_scale
          have hsq_cast : polyEvalDyadic (chebS d0) p a n * polyEvalDyadic (chebS d0) p a n =
              ((polyEvalDyadic (chebS d0) p a n).natAbs * (polyEvalDyadic (chebS d0) p a n).natAbs : Nat) := by
            rw [Int.natCast_mul]; exact (@Int.natAbs_mul_self (polyEvalDyadic (chebS d0) p a n)).symm
          have h2p_cast : ((2 : Int) ^ n) ^ (2 * p) = (((2 ^ n) ^ p * (2 ^ n) ^ p : Nat) : Int) := by
            rw [show 2 * p = p + p by omega, Int.pow_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_pow]; rfl
          omega
      -- Now ALSO |S_{d0+1}(a)| ≤ 2 * L_S * (2^n)^(p-1) (since S_{d0+1}(a) < 0 < S_{d0+1}(a+2))!
      have hlip_d1 := polyEvalDyadic_lipschitz (chebS (d0 + 1)) p a n (by omega) ha_le
      have hlip_d1' : (polyEvalDyadic (chebS (d0 + 1)) p a n).natAbs ≤ 2 * L_S * (2 ^ n) ^ (p - 1) := by
        have hb1 := hb_pos (d0 + 1) (by omega) (by omega)
        have habs_le : (polyEvalDyadic (chebS (d0 + 1)) p a n).natAbs ≤
            (polyEvalDyadic (chebS (d0 + 1)) p (a + 2) n - polyEvalDyadic (chebS (d0 + 1)) p a n).natAbs := by omega
        exact Nat.le_trans habs_le (Nat.le_trans hlip_d1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hL_S_bound (d0 + 1) (by omega)))))
      -- And |S_{d0-1}(a)| ≤ M_S * (2^n)^p!
      have hnorm_prev : (polyEvalDyadic (chebS (d0 - 1)) p a n).natAbs ≤ M_S * (2 ^ n) ^ p :=
        Nat.le_trans (polyEvalDyadic_abs_le (chebS (d0 - 1)) p a n (by omega))
          (Nat.mul_le_mul_right _ (hM_S_bound (d0 - 1) (by omega)))
      -- Plug all three bounds into Cassini: (2^n)^(2p) ≤ (2 L_S)^2 (2^n)^(2p-2) + M_S * (2 L_S) * (2^n)^(2p-1) < (2^n)^(2p)!
      have htri : ((2 ^ n) ^ (2 * p) : Nat) ≤
          (polyEvalDyadic (chebS d0) p a n).natAbs * (polyEvalDyadic (chebS d0) p a n).natAbs +
          (polyEvalDyadic (chebS (d0 - 1)) p a n).natAbs * (polyEvalDyadic (chebS (d0 + 1)) p a n).natAbs := by
        have h2p_cast : ((2 : Int) ^ n) ^ (2 * p) = (((2 ^ n) ^ (2 * p) : Nat) : Int) := by
          rw [Int.natCast_pow, Int.natCast_pow]; rfl
        have h1_c := @Int.natAbs_mul_self (polyEvalDyadic (chebS d0) p a n)
        have h2_c : (polyEvalDyadic (chebS (d0 - 1)) p a n * polyEvalDyadic (chebS (d0 + 1)) p a n).natAbs =
            (polyEvalDyadic (chebS (d0 - 1)) p a n).natAbs * (polyEvalDyadic (chebS (d0 + 1)) p a n).natAbs :=
          Int.natAbs_mul _ _
        omega
      have hbnd1 : (polyEvalDyadic (chebS d0) p a n).natAbs * (polyEvalDyadic (chebS d0) p a n).natAbs ≤
          4 * L_S * L_S * (2 ^ n) ^ (2 * p - 1) := by
        have hm := Nat.mul_le_mul hlip_d0' hlip_d0'
        have hpow_le : (2 ^ n) ^ (p - 1) * (2 ^ n) ^ (p - 1) ≤ (2 ^ n) ^ (2 * p - 1) := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right h2n_pos (by omega)
        calc (polyEvalDyadic (chebS d0) p a n).natAbs * (polyEvalDyadic (chebS d0) p a n).natAbs
            ≤ (2 * L_S * (2 ^ n) ^ (p - 1)) * (2 * L_S * (2 ^ n) ^ (p - 1)) := hm
          _ = (4 * L_S * L_S) * ((2 ^ n) ^ (p - 1) * (2 ^ n) ^ (p - 1)) := by
                let x := (2 ^ n) ^ (p - 1)
                calc (2 * L_S * x) * (2 * L_S * x)
                    = (2 * L_S) * (x * (2 * L_S * x)) := Nat.mul_assoc _ _ _
                  _ = (2 * L_S) * ((2 * L_S) * (x * x)) := by rw [Nat.mul_left_comm x (2 * L_S) x]
                  _ = ((2 * L_S) * (2 * L_S)) * (x * x) := (Nat.mul_assoc _ _ _).symm
                  _ = (4 * L_S * L_S) * (x * x) := by
                        congr 1
                        rw [Nat.mul_assoc 2 L_S (2 * L_S), Nat.mul_left_comm L_S 2 L_S,
                            ← Nat.mul_assoc 2 2, ← Nat.mul_assoc (2 * 2) L_S L_S]
          _ ≤ 4 * L_S * L_S * (2 ^ n) ^ (2 * p - 1) := Nat.mul_le_mul_left _ hpow_le
      have hbnd2 : (polyEvalDyadic (chebS (d0 - 1)) p a n).natAbs * (polyEvalDyadic (chebS (d0 + 1)) p a n).natAbs ≤
          2 * M_S * L_S * (2 ^ n) ^ (2 * p - 1) := by
        have hm := Nat.mul_le_mul hnorm_prev hlip_d1'
        have hpow_eq : (2 ^ n) ^ p * (2 ^ n) ^ (p - 1) = (2 ^ n) ^ (2 * p - 1) := by
          rw [← Nat.pow_add, show p + (p - 1) = 2 * p - 1 by omega]
        calc (polyEvalDyadic (chebS (d0 - 1)) p a n).natAbs * (polyEvalDyadic (chebS (d0 + 1)) p a n).natAbs
            ≤ (M_S * (2 ^ n) ^ p) * (2 * L_S * (2 ^ n) ^ (p - 1)) := hm
          _ = (2 * M_S * L_S) * ((2 ^ n) ^ p * (2 ^ n) ^ (p - 1)) := by
                let x := (2 ^ n) ^ p; let y := (2 ^ n) ^ (p - 1)
                calc (M_S * x) * (2 * L_S * y)
                    = M_S * (x * (2 * L_S * y)) := Nat.mul_assoc _ _ _
                  _ = M_S * ((2 * L_S) * (x * y)) := by rw [Nat.mul_left_comm x (2 * L_S) y]
                  _ = (M_S * (2 * L_S)) * (x * y) := (Nat.mul_assoc _ _ _).symm
                  _ = (2 * M_S * L_S) * (x * y) := by
                        congr 1; rw [Nat.mul_left_comm M_S 2 L_S, Nat.mul_assoc]
          _ = 2 * M_S * L_S * (2 ^ n) ^ (2 * p - 1) := by rw [hpow_eq]
      have h2p_split : (2 ^ n) ^ (2 * p) = 2 ^ n * (2 ^ n) ^ (2 * p - 1) := by
        have : 2 * p = (2 * p - 1) + 1 := by omega
        conv => lhs; rw [this]
        rw [Nat.pow_succ, Nat.mul_comm]
      have hstrict : (4 * L_S * L_S + 2 * M_S * L_S) * (2 ^ n) ^ (2 * p - 1) < 2 ^ n * (2 ^ n) ^ (2 * p - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.one_le_pow _ _ h2n_pos)
      rw [Nat.add_mul] at hstrict
      omega
  -- Therefore 0 < S_p(a + 2) ≤ 2 * L_S * (2^n)^(p - 1)!
  have hSp_bound : (polyEvalDyadic (chebS p) p (a + 2) n).natAbs ≤ 2 * L_S * (2 ^ n) ^ (p - 1) := by
    have hlip_p := polyEvalDyadic_lipschitz (chebS p) p a n (by omega) ha_le
    have hbp := hb_pos p (by omega) (Nat.le_refl p)
    have hap : polyEvalDyadic (chebS p) p a n ≤ 0 := hd0_eq_p ▸ hd0_nonpos
    have habs : (polyEvalDyadic (chebS p) p (a + 2) n).natAbs ≤
        (polyEvalDyadic (chebS p) p (a + 2) n - polyEvalDyadic (chebS p) p a n).natAbs := by omega
    exact Nat.le_trans habs (Nat.le_trans hlip_p (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hL_S_bound p (Nat.le_refl p)))))
  -- Evaluate F + c = S_p * G at (a + 2, n) with degree D_tot!
  have heval_eq : polyEvalDyadic F D_tot (a + 2) n + c * ((2 : Int) ^ n) ^ D_tot =
      polyEvalDyadic (chebS p) p (a + 2) n * polyEvalDyadic G (D_tot - p) (a + 2) n := by
    have h1 := polyEvalDyadic_congr hG D_tot (a + 2) n
    rw [polyEvalDyadic_add, polyEvalDyadic_const] at h1
    have hDtot_ge : D_tot ≥ p := by omega
    have h2 := polyEvalDyadic_mul (chebS p) G p (D_tot - p) (a + 2) n
      (fun k hk => chebS_coeff_gt p k (by omega))
      (fun k hk => hG_deg k (by omega))
    rw [show p + (D_tot - p) = D_tot by omega] at h2
    rw [← h2]; exact h1
  -- Show polyEvalDyadic F D_tot (a + 2) n ≥ 0!
  have hF_nn : polyEvalDyadic F D_tot (a + 2) n ≥ 0 := by
    have hps : ∀ (x : Int) (k : Nat), x * x ^ k = x ^ (k + 1) := fun x k => by
      rw [Int.pow_succ, Int.mul_comm]
    -- Lift from D_F to D_tot
    have hstep_F : ∀ (d : Nat), polyEvalDyadic F (D_F + d) (a + 2) n =
        ((2 : Int) ^ n) ^ d * polyEvalDyadic F D_F (a + 2) n := by
      intro d; induction d with
      | zero => simp
      | succ d' ihd =>
        rw [show D_F + (d' + 1) = (D_F + d') + 1 by omega,
            polyEvalDyadic_step_D F (D_F + d') (a + 2) n (fun k hk => hF_deg k (by omega)), ihd,
            ← Int.mul_assoc, hps]
    have hDtot_F : D_tot = D_F + (D_tot - D_F) := by omega
    rw [hDtot_F, hstep_F]
    apply Int.mul_nonneg
    · have : (2 ^ n) ^ (D_tot - D_F) ≥ 1 := Nat.one_le_pow _ _ h2n_pos
      have hcast : (((2 ^ n) ^ (D_tot - D_F) : Nat) : Int) = ((2 : Int) ^ n) ^ (D_tot - D_F) := by
        rw [Int.natCast_pow, Int.natCast_pow]; rfl
      omega
    · dsimp [F]
      rw [polyEvalDyadic_mul _ _ (2 * L) D_ds (a + 2) n h4u_deg hds_deg]
      apply Int.mul_nonneg
      · -- (4 - u^2)^L ≥ 0 at u = (a + 2) / 2^n ≤ 2!
        rw [polyEvalDyadic_pow [4, 0, -1] 2 L (a + 2) n (fun k hk => by
          cases k with | zero => omega | succ k1 => cases k1 with | zero => omega | succ k2 => cases k2 with | zero => omega | succ _ => rfl)]
        have h4u_nn : polyEvalDyadic [4, 0, -1] 2 (a + 2) n ≥ 0 := by
          unfold polyEvalDyadic
          simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
                     List.map_cons, List.map_nil, listSumInt_cons, listSumInt_nil, Int.add_zero]
          have hc0 : coeff [4, 0, -1] 0 = 4 := rfl
          have hc1 : coeff [4, 0, -1] 1 = 0 := rfl
          have hc2 : coeff [4, 0, -1] 2 = -1 := rfl
          rw [hc0, hc1, hc2]
          simp only [Nat.sub_zero, Nat.sub_self, Int.pow_zero, Int.mul_one, Int.zero_mul, Int.zero_add]
          have hsq : (a + 2) * (a + 2) ≤ (2 * 2 ^ n) * (2 * 2 ^ n) := Nat.mul_le_mul ha_le ha_le
          have hcast1 : ((a + 2 : Nat) : Int) ^ 2 = (((a + 2) * (a + 2) : Nat) : Int) := by
            rw [Int.natCast_mul]; simp [Int.pow_succ]
          have hcast2 : 4 * ((2 : Int) ^ n) ^ 2 = (((2 * 2 ^ n) * (2 * 2 ^ n) : Nat) : Int) := by
            rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_pow]
            simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
            have : (2 : Int) * (2 : Int) ^ n * (2 * (2 : Int) ^ n) = 4 * ((2 : Int) ^ n * (2 : Int) ^ n) := by
              rw [Int.mul_assoc 2, Int.mul_left_comm ((2 : Int) ^ n) 2, ← Int.mul_assoc 2 2]; rfl
            exact this.symm
          rw [hcast1, hcast2]; omega
        have hpow_nn : ∀ (x : Int) (e : Nat), x ≥ 0 → x ^ e ≥ 0 := by
          intro x e hx; induction e with
          | zero => simp
          | succ e' ihe => rw [Int.pow_succ]; exact Int.mul_nonneg ihe hx
        exact hpow_nn _ L h4u_nn
      · -- ∏_{d ∈ ds} S_d(a + 2) ≥ 0 (in fact > 0)!
        have hprod_nn : ∀ (es : List Nat), (∀ d ∈ es, 1 ≤ d ∧ d < p) →
            polyEvalDyadic (polyListProd (es.map chebS)) (listSumNat (es.map (fun d => d - 1))) (a + 2) n ≥ 0 := by
          intro es hes
          induction es with
          | nil =>
            simp only [List.map_nil, polyListProd, listSumNat_nil]
            rw [polyEvalDyadic_const]; simp
          | cons d rest ih =>
            simp only [List.map_cons, polyListProd, listSumNat_cons]
            have hd_b := hes d (by simp)
            have hrest_deg : ∀ k > listSumNat (rest.map (fun r => r - 1)),
                coeff (polyListProd (rest.map chebS)) k = 0 := by
              have hgen : ∀ (fs : List Nat), (∀ r ∈ fs, 1 ≤ r ∧ r < p) →
                  ∀ k > listSumNat (fs.map (fun r => r - 1)), coeff (polyListProd (fs.map chebS)) k = 0 := by
                intro fs hfs
                induction fs with
                | nil => intro k hk; cases k with | zero => simp at hk | succ _ => rfl
                | cons r rs ihr =>
                  intro k hk; simp only [List.map_cons, polyListProd, listSumNat_cons] at hk ⊢; rw [coeff_mul]
                  have h0 : ∀ M : List Nat,
                      listSumInt (M.map (fun i => coeff (chebS r) i * coeff (polyListProd (rs.map chebS)) (k - i))) = 0 := by
                    intro M; induction M with
                    | nil => rfl
                    | cons x xs ihM =>
                      simp only [List.map_cons, listSumInt_cons, ihM, Int.add_zero]
                      by_cases hx : x ≥ r
                      · rw [chebS_coeff_gt r x hx, Int.zero_mul]
                      · have hr1 := (hfs r (by simp)).1
                        rw [ihr (fun s hs => hfs s (by simp [hs])) (k - x) (by omega), Int.mul_zero]
                  exact h0 _
              exact hgen rest (fun r hr => hes r (by simp [hr]))
            rw [polyEvalDyadic_mul (chebS d) (polyListProd (rest.map chebS)) (d - 1) _ (a + 2) n
              (fun k hk => chebS_coeff_gt d k (by omega)) hrest_deg]
            apply Int.mul_nonneg
            · -- Since polyEvalDyadic (chebS d) p (a + 2) n > 0 and it equals (2^n)^(p - (d-1)) * polyEvalDyadic (chebS d) (d-1) (a+2) n!
              have hbp := hb_pos d hd_b.1 (by omega)
              have hstep_d : ∀ (e : Nat), polyEvalDyadic (chebS d) ((d - 1) + e) (a + 2) n =
                  ((2 : Int) ^ n) ^ e * polyEvalDyadic (chebS d) (d - 1) (a + 2) n := by
                intro e; induction e with
                | zero => simp
                | succ e' ihe =>
                  rw [show (d - 1) + (e' + 1) = ((d - 1) + e') + 1 by omega,
                      polyEvalDyadic_step_D (chebS d) ((d - 1) + e') (a + 2) n (fun k hk => chebS_coeff_gt d k (by omega)),
                      ihe, ← Int.mul_assoc, hps]
              have hp_eq : p = (d - 1) + (p - (d - 1)) := by omega
              rw [hp_eq, hstep_d] at hbp
              have h2pos : ((2 : Int) ^ n) ^ (p - (d - 1)) > 0 := by
                have : (2 ^ n) ^ (p - (d - 1)) ≥ 1 := Nat.one_le_pow _ _ h2n_pos
                have hcast : (((2 ^ n) ^ (p - (d - 1)) : Nat) : Int) = ((2 : Int) ^ n) ^ (p - (d - 1)) := by
                  rw [Int.natCast_pow, Int.natCast_pow]; rfl
                omega
              by_cases hnn : polyEvalDyadic (chebS d) (d - 1) (a + 2) n ≥ 0
              · exact hnn
              · exfalso
                have := Int.mul_nonpos_of_nonneg_of_nonpos
                  (by omega : ((2 : Int) ^ n) ^ (p - (d - 1)) ≥ 0)
                  (by omega : polyEvalDyadic (chebS d) (d - 1) (a + 2) n ≤ 0)
                omega
            · exact ih (fun r hr => hes r (by simp [hr]))
        exact hprod_nn ds hds
  -- Final contradiction: LHS ≥ (2^n)^D_tot, while |RHS| ≤ 2 * L_S * M_G * (2^n)^(D_tot - 1) < (2^n)^D_tot!
  have hG_bnd : (polyEvalDyadic G (D_tot - p) (a + 2) n).natAbs ≤ M_G * (2 ^ n) ^ (D_tot - p) :=
    Nat.le_trans (polyEvalDyadic_abs_le G (D_tot - p) (a + 2) n ha_le)
      (Nat.mul_le_mul_right _ (by omega))
  have hrhs_bnd : (polyEvalDyadic (chebS p) p (a + 2) n * polyEvalDyadic G (D_tot - p) (a + 2) n).natAbs ≤
      2 * L_S * M_G * (2 ^ n) ^ (D_tot - 1) := by
    rw [Int.natAbs_mul]
    have hm := Nat.mul_le_mul hSp_bound hG_bnd
    have hpow_eq : (2 ^ n) ^ (p - 1) * (2 ^ n) ^ (D_tot - p) = (2 ^ n) ^ (D_tot - 1) := by
      rw [← Nat.pow_add, show p - 1 + (D_tot - p) = D_tot - 1 by omega]
    calc (polyEvalDyadic (chebS p) p (a + 2) n).natAbs * (polyEvalDyadic G (D_tot - p) (a + 2) n).natAbs
        ≤ (2 * L_S * (2 ^ n) ^ (p - 1)) * (M_G * (2 ^ n) ^ (D_tot - p)) := hm
      _ = (2 * L_S * M_G) * ((2 ^ n) ^ (p - 1) * (2 ^ n) ^ (D_tot - p)) := by
            let x := (2 ^ n) ^ (p - 1); let y := (2 ^ n) ^ (D_tot - p)
            calc (2 * L_S * x) * (M_G * y)
                = (2 * L_S) * (x * (M_G * y)) := Nat.mul_assoc _ _ _
              _ = (2 * L_S) * (M_G * (x * y)) := by rw [Nat.mul_left_comm x M_G y]
              _ = (2 * L_S * M_G) * (x * y) := (Nat.mul_assoc _ _ _).symm
      _ = 2 * L_S * M_G * (2 ^ n) ^ (D_tot - 1) := by rw [hpow_eq]
  have hlhs_ge : (2 ^ n) ^ D_tot ≤ (polyEvalDyadic F D_tot (a + 2) n + c * ((2 : Int) ^ n) ^ D_tot).natAbs := by
    have h2pos : ((2 : Int) ^ n) ^ D_tot ≥ 0 := by
      have : (2 ^ n) ^ D_tot ≥ 1 := Nat.one_le_pow _ _ h2n_pos
      have hcast : (((2 ^ n) ^ D_tot : Nat) : Int) = ((2 : Int) ^ n) ^ D_tot := by
        rw [Int.natCast_pow, Int.natCast_pow]; rfl
      omega
    have hc_ge : c * ((2 : Int) ^ n) ^ D_tot ≥ ((2 : Int) ^ n) ^ D_tot := by
      have := Int.mul_le_mul_of_nonneg_right hc h2pos
      rwa [Int.one_mul] at this
    have hcast : (((2 ^ n) ^ D_tot : Nat) : Int) = ((2 : Int) ^ n) ^ D_tot := by
      rw [Int.natCast_pow, Int.natCast_pow]; rfl
    omega
  rw [heval_eq] at hlhs_ge
  have hsplit : (2 ^ n) ^ D_tot = 2 ^ n * (2 ^ n) ^ (D_tot - 1) := by
    have : D_tot = (D_tot - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hstrict : 2 * L_S * M_G * (2 ^ n) ^ (D_tot - 1) < 2 ^ n * (2 ^ n) ^ (D_tot - 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.one_le_pow _ _ h2n_pos)
  omega

end A309012
