/-
  A309012/CaseMod4Eq1.lean
  ========================
  Proof of OEIS A309012 for all primes `p ≡ 1 (mod 4)`:
    - Case 1: `p ≡ 1 (mod 16)` → `N16 p % 2 = 0`
    - Case 2: `p ≡ 9 (mod 16)` → `N16 p % 2 = legPosCount p % 2`
    - Case 3a: `p ≡ 5 (mod 8)` → `N16 p % 2 = ((p - 3) / 8) % 2`
  Via the Cross-Fiber Vandermonde Identity, Discriminant of `T^t - 1`,
  and the 5-line Williams–Currie Lemma for `2^((p-1)/4) mod p`.
-/
import A309012.HalfRangeDiff

namespace A309012

/-! ### Section 1: Polynomial Vanishing Mod `p`, Factorization of `X^n - c`, and Discriminant of `T^t - 1` -/

/-- Drop the last element of a list. -/
def dropLastInt : List Int → List Int
  | [] => []
  | [_] => []
  | a :: b :: rest => a :: dropLastInt (b :: rest)

theorem dropLastInt_length (P : List Int) : (dropLastInt P).length = P.length - 1 := by
  induction P with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      simp only [dropLastInt, List.length_cons] at ih ⊢
      omega

theorem polyEvalInt_append_single (P : List Int) (c x : Int) :
    polyEvalInt (P ++ [c]) x = polyEvalInt P x + c * x ^ P.length := by
  induction P with
  | nil => simp [polyEvalInt]
  | cons a ps ih =>
    simp only [List.cons_append, polyEvalInt, ih, List.length_cons, Int.mul_add, Int.pow_succ]
    rw [← Int.mul_assoc, Int.mul_comm x c, Int.mul_assoc, Int.mul_comm x (x ^ ps.length)]
    omega

theorem list_eq_dropLast_append (P : List Int) (hP : P ≠ []) :
    P = dropLastInt P ++ [P.getLast hP] := by
  induction P with
  | nil => exact absurd rfl hP
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      have hne : b :: rest' ≠ [] := by simp
      have ih' := ih hne
      simp only [dropLastInt, List.cons_append, List.getLast_cons hne]
      exact congrArg (a :: ·) ih'

theorem polyEvalInt_cong_zero_of_all_dvd {p : Nat} (P : List Int)
    (hdvd : ∀ c ∈ P, (p : Int) ∣ c) (x : Int) :
    polyEvalInt P x ≡ 0 [MOD p] := by
  induction P with
  | nil => exact cong_refl p 0
  | cons c cs ih =>
    simp only [polyEvalInt]
    have hc : c ≡ 0 [MOD p] := (cong_zero_iff_dvd c).mpr (hdvd c (by simp))
    have hcs : polyEvalInt cs x ≡ 0 [MOD p] := ih (fun d hd => hdvd d (by simp [hd]))
    have hmul := cong_mul (cong_refl p x) hcs
    have hadd := cong_add hc hmul
    simpa using hadd

/-- If a polynomial `P` of length `≤ R.length` vanishes mod `p` at all points of a
    `Nodup` list `R ⊆ nzRange p`, then every coefficient of `P` is divisible by `p`. -/
theorem poly_all_coeff_dvd_of_roots {p : Nat} (hp : IsPrime p)
    (R : List Nat) (hR_nd : R.Nodup) (hR_sub : ∀ r ∈ R, r ∈ nzRange p) :
    ∀ (n : Nat) (P : List Int), P.length = n → n ≤ R.length →
      (∀ r ∈ R, polyEvalInt P (r : Int) ≡ 0 [MOD p]) →
      ∀ c ∈ P, (p : Int) ∣ c := by
  intro n
  induction n with
  | zero =>
    intro P hlen _ _ c hc
    cases P with
    | nil => simp at hc
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro P hlen hle hroots
    have hne : P ≠ [] := by intro h; subst h; simp at hlen
    let lead := P.getLast hne
    have hsplit : P = dropLastInt P ++ [lead] := list_eq_dropLast_append P hne
    by_cases hd : (p : Int) ∣ lead
    · -- Leading coeff divisible by p: drop it and apply IH!
      have hlen' : (dropLastInt P).length = k := by rw [dropLastInt_length]; omega
      have hroots' : ∀ r ∈ R, polyEvalInt (dropLastInt P) (r : Int) ≡ 0 [MOD p] := by
        intro r hr
        have hr0 := hroots r hr
        rw [hsplit, polyEvalInt_append_single] at hr0
        have hlead0 : lead * (r : Int) ^ (dropLastInt P).length ≡ 0 [MOD p] := by
          have := cong_mul ((cong_zero_iff_dvd lead).mpr hd) (cong_refl p ((r : Int) ^ (dropLastInt P).length))
          simpa using this
        have hsub := cong_sub hr0 hlead0
        simpa using hsub
      have hdvd' := ih (dropLastInt P) hlen' (by omega) hroots'
      intro c hc
      rw [hsplit, List.mem_append, List.mem_singleton] at hc
      rcases hc with hc1 | rfl
      · exact hdvd' c hc1
      · exact hd
    · -- Leading coeff NOT divisible by p: scale by inverse to make monic, contradicting monic_poly_roots_le!
      exfalso
      rcases exists_inv_mod_prime hp hd with ⟨invL, hinvL⟩
      -- Build monic polynomial Q = dropLastInt (polyScaleInt invL P) ++ [1]
      let Ps := polyScaleInt invL P
      have hPs_len : Ps.length = k + 1 := by rw [polyScaleInt_length, hlen]
      have hPs_ne : Ps ≠ [] := by intro h; rw [h] at hPs_len; simp at hPs_len
      have hPs_last : Ps.getLast hPs_ne = invL * lead := by
        have hgen : ∀ (L : List Int) (hL : L ≠ []),
            (polyScaleInt invL L).getLast (by
              intro h; have := congrArg List.length h; rw [polyScaleInt_length] at this
              cases L with | nil => exact hL rfl | cons _ _ => simp at this) =
            invL * L.getLast hL := by
          intro L hL
          induction L with
          | nil => exact absurd rfl hL
          | cons a rest ihL =>
            cases rest with
            | nil => rfl
            | cons b rest' =>
              have hne' : b :: rest' ≠ [] := by simp
              simp only [polyScaleInt, List.getLast_cons hne']
              exact ihL hne'
        exact hgen P hne
      let Q := dropLastInt Ps ++ [1]
      have hQ_len : Q.length = k + 1 := by
        simp [Q, dropLastInt_length, hPs_len]
      have hQ_last : Q.getLast (by intro h; rw [h] at hQ_len; simp at hQ_len) = 1 := by
        simp [Q]
      have hQ_roots : ∀ r ∈ R, polyEvalInt Q (r : Int) ≡ 0 [MOD p] := by
        intro r hr
        have hr0 : polyEvalInt Ps (r : Int) ≡ 0 [MOD p] := by
          dsimp [Ps]; rw [polyEvalInt_scale]
          have := cong_mul (cong_refl p invL) (hroots r hr)
          simpa using this
        have hPs_split : Ps = dropLastInt Ps ++ [invL * lead] := by
          have := list_eq_dropLast_append Ps hPs_ne
          rw [hPs_last] at this; exact this
        rw [hPs_split, polyEvalInt_append_single] at hr0
        dsimp [Q]; rw [polyEvalInt_append_single]
        have hinv1 : invL * lead ≡ 1 [MOD p] := by
          rw [Int.mul_comm]; exact hinvL
        have hdiff := cong_mul (cong_symm hinv1) (cong_refl p ((r : Int) ^ (dropLastInt Ps).length))
        have hsum := cong_add (cong_refl p (polyEvalInt (dropLastInt Ps) (r : Int))) hdiff
        exact cong_trans hsum hr0
      have hle_k := monic_poly_roots_le hp k Q hQ_len hQ_last R hR_nd hR_sub hQ_roots
      omega

/-- Multiply a polynomial by `(X - r)`. -/
def polyMulLinear (r : Int) (P : List Int) : List Int :=
  polyAddInt (0 :: P) (polyScaleInt (-r) P)

theorem polyEvalInt_mulLinear (r : Int) (P : List Int) (x : Int) :
    polyEvalInt (polyMulLinear r P) x = (x - r) * polyEvalInt P x := by
  unfold polyMulLinear
  rw [polyEvalInt_add, polyEvalInt_scale]
  simp only [polyEvalInt, Int.zero_add, Int.sub_mul, Int.neg_mul]
  omega

theorem polyMulLinear_length (r : Int) (P : List Int) :
    (polyMulLinear r P).length = P.length + 1 := by
  unfold polyMulLinear
  rw [polyAddInt_length, polyScaleInt_length]
  simp only [List.length_cons]
  omega

theorem polyMulLinear_getLast (r : Int) (P : List Int) (hP : P ≠ []) :
    (polyMulLinear r P).getLast (by
      intro h; have := congrArg List.length h; rw [polyMulLinear_length] at this; simp at this) =
    P.getLast hP := by
  unfold polyMulLinear
  have hlt : (polyScaleInt (-r) P).length < (0 :: P).length := by
    rw [polyScaleInt_length]; simp
  have h := polyAddInt_getLast_of_lt (P := 0 :: P) (Q := polyScaleInt (-r) P) (by simp) hlt
  rw [h, List.getLast_cons hP]

/-- Monic polynomial `∏_{r ∈ R} (X - r)`. -/
def polyFromRoots : List Nat → List Int
  | [] => [1]
  | r :: rs => polyMulLinear (r : Int) (polyFromRoots rs)

theorem polyFromRoots_length (R : List Nat) : (polyFromRoots R).length = R.length + 1 := by
  induction R with
  | nil => rfl
  | cons r rs ih => simp [polyFromRoots, polyMulLinear_length, ih]

theorem polyFromRoots_getLast (R : List Nat) :
    (polyFromRoots R).getLast (by intro h; have := congrArg List.length h; rw [polyFromRoots_length] at this; simp at this) = 1 := by
  induction R with
  | nil => rfl
  | cons r rs ih =>
    have hne : polyFromRoots rs ≠ [] := by
      intro h; have := congrArg List.length h; rw [polyFromRoots_length] at this; simp at this
    simpa [polyFromRoots] using (polyMulLinear_getLast (r : Int) (polyFromRoots rs) hne).trans ih

theorem polyEvalInt_fromRoots (R : List Nat) (x : Int) :
    polyEvalInt (polyFromRoots R) x = listProdInt (R.map (fun r : Nat => x - (r : Int))) := by
  induction R with
  | nil => simp [polyFromRoots, polyEvalInt]
  | cons r rs ih =>
    simp [polyFromRoots, polyEvalInt_mulLinear, ih]

/-- Polynomial `X^k - c` for `k ≥ 1`. -/
def polyXPowSubC (k : Nat) (c : Int) : List Int :=
  (-c) :: (List.replicate (k - 1) 0 ++ [1])

theorem polyXPowSubC_length {k : Nat} (hk : k ≥ 1) (c : Int) :
    (polyXPowSubC k c).length = k + 1 := by
  unfold polyXPowSubC; simp; omega

theorem polyXPowSubC_getLast (k : Nat) (c : Int) :
    (polyXPowSubC k c).getLast (by simp [polyXPowSubC]) = 1 := by
  unfold polyXPowSubC
  rw [List.getLast_cons (by simp)]
  simp

theorem polyEvalInt_XPowSubC {k : Nat} (hk : k ≥ 1) (c x : Int) :
    polyEvalInt (polyXPowSubC k c) x = x ^ k - c := by
  unfold polyXPowSubC
  simp only [polyEvalInt]
  rw [polyEvalInt_replicate_zero]
  have h1 : x * x ^ (k - 1) = x ^ k := by
    have hk' : k = (k - 1) + 1 := by omega
    conv => rhs; rw [hk']
    rw [Int.pow_succ, Int.mul_comm]
  rw [h1]; omega

/-- Subtract two equal-length monic polynomials to get a polynomial of length `n` (one shorter). -/
def polySubEqualLen (P Q : List Int) : List Int :=
  polyAddInt P (polyScaleInt (-1) Q)

theorem polyEvalInt_subEqualLen (P Q : List Int) (x : Int) :
    polyEvalInt (polySubEqualLen P Q) x = polyEvalInt P x - polyEvalInt Q x := by
  unfold polySubEqualLen
  rw [polyEvalInt_add, polyEvalInt_scale]
  omega

theorem polySubEqualLen_length (P Q : List Int) (h : P.length = Q.length) :
    (polySubEqualLen P Q).length = P.length := by
  unfold polySubEqualLen
  rw [polyAddInt_length, polyScaleInt_length, h]; omega

theorem polySubEqualLen_getLast (P Q : List Int) (hP : P ≠ []) (hlen : P.length = Q.length) :
    (polySubEqualLen P Q).getLast (by
      intro h; have := congrArg List.length h; rw [polySubEqualLen_length P Q hlen] at this
      cases P with | nil => exact hP rfl | cons _ _ => simp at this) =
    P.getLast hP - Q.getLast (by intro h; subst h; simp at hlen; cases P with | nil => exact hP rfl | cons _ _ => simp at hlen) := by
  induction P generalizing Q with
  | nil => exact absurd rfl hP
  | cons a ps ih =>
    cases Q with
    | nil => simp at hlen
    | cons b qs =>
      cases ps with
      | nil =>
        cases qs with
        | nil => simp [polySubEqualLen, polyAddInt, polyScaleInt]; omega
        | cons _ _ => simp at hlen
      | cons a' ps' =>
        cases qs with
        | nil => simp at hlen
        | cons b' qs' =>
          have hlen' : (a' :: ps').length = (b' :: qs').length := by
            simp only [List.length_cons] at hlen ⊢; omega
          have hne_sub' : (a' + -1 * b') :: polyAddInt ps' (polyScaleInt (-1) qs') ≠ [] := by simp
          have hstep : ((a + -1 * b) :: (a' + -1 * b') :: polyAddInt ps' (polyScaleInt (-1) qs')).getLast (by simp) =
              ((a' + -1 * b') :: polyAddInt ps' (polyScaleInt (-1) qs')).getLast hne_sub' :=
            List.getLast_cons hne_sub'
          have hstepP : (a :: a' :: ps').getLast hP = (a' :: ps').getLast (by simp) := List.getLast_cons (by simp)
          have hstepQ : (b :: b' :: qs').getLast (by simp) = (b' :: qs').getLast (by simp) := List.getLast_cons (by simp)
          change ((a + -1 * b) :: (a' + -1 * b') :: polyAddInt ps' (polyScaleInt (-1) qs')).getLast (by simp) = _
          rw [hstep, hstepP, hstepQ]
          exact ih (b' :: qs') (by simp) hlen'

/-- Factorization of `X^n - c` mod `p`: if `R` is a `Nodup` list of `n ≥ 1` roots of `X^n ≡ c` in `nzRange p`,
    then for ALL `y : Int`, `∏_{r ∈ R} (y - r) ≡ y^n - c [MOD p]`. -/
theorem poly_prod_linear_cong {p : Nat} (hp : IsPrime p)
    (R : List Nat) (hR_ne : R.length ≥ 1) (hR_nd : R.Nodup)
    (hR_sub : ∀ r ∈ R, r ∈ nzRange p) (c : Int)
    (hR_roots : ∀ r ∈ R, (r : Int) ^ R.length ≡ c [MOD p]) (y : Int) :
    listProdInt (R.map (fun r : Nat => y - (r : Int))) ≡ y ^ R.length - c [MOD p] := by
  let P := polyXPowSubC R.length c
  let Q := polyFromRoots R
  let D := polySubEqualLen P Q
  have hlen : P.length = Q.length := by
    rw [polyXPowSubC_length hR_ne, polyFromRoots_length]
  have hP_ne : P ≠ [] := by simp [P, polyXPowSubC]
  have hD_len : D.length = R.length + 1 := by
    rw [polySubEqualLen_length P Q hlen, polyXPowSubC_length hR_ne]
  have hD_ne : D ≠ [] := by intro h; rw [h] at hD_len; simp at hD_len
  have hD_last : D.getLast hD_ne = 0 := by
    dsimp [D]
    rw [polySubEqualLen_getLast P Q hP_ne hlen, polyXPowSubC_getLast, polyFromRoots_getLast]
    omega
  let D' := dropLastInt D
  have hD'_len : D'.length = R.length := by rw [dropLastInt_length, hD_len]; omega
  have hD'_eval : ∀ x : Int, polyEvalInt D' x = x ^ R.length - c - listProdInt (R.map (fun r : Nat => x - (r : Int))) := by
    intro x
    have hs := list_eq_dropLast_append D hD_ne
    have he := congrArg (fun L => polyEvalInt L x) hs
    rw [polyEvalInt_append_single, hD_last] at he
    simp only [Int.zero_mul, Int.add_zero] at he
    rw [← he]
    dsimp [D]
    rw [polyEvalInt_subEqualLen, polyEvalInt_XPowSubC hR_ne, polyEvalInt_fromRoots]
  have hD'_roots : ∀ r ∈ R, polyEvalInt D' (r : Int) ≡ 0 [MOD p] := by
    intro r hr
    rw [hD'_eval]
    have hprod0 : listProdInt (R.map (fun s : Nat => (r : Int) - (s : Int))) = 0 := by
      have hgen : ∀ (L : List Nat), r ∈ L → listProdInt (L.map (fun s : Nat => (r : Int) - (s : Int))) = 0 := by
        intro L hL
        induction L with
        | nil => simp at hL
        | cons s ss ih =>
          simp only [List.map_cons, listProdInt_cons]
          rcases List.mem_cons.mp hL with rfl | hss
          · have : (r : Int) - (r : Int) = 0 := by omega
            rw [this, Int.zero_mul]
          · rw [ih hss, Int.mul_zero]
      exact hgen R hr
    rw [hprod0, Int.sub_zero]
    have h1 := cong_sub (hR_roots r hr) (cong_refl p c)
    have h0 : c - c = 0 := by omega
    rw [h0] at h1; exact h1
  have hdvd := poly_all_coeff_dvd_of_roots hp R hR_nd hR_sub R.length D' hD'_len (Nat.le_refl _) hD'_roots
  have hy0 := polyEvalInt_cong_zero_of_all_dvd D' hdvd y
  rw [hD'_eval] at hy0
  have hadd := cong_add hy0 (cong_refl p (listProdInt (R.map (fun r : Nat => y - (r : Int)))))
  have hl : y ^ R.length - c - listProdInt (R.map (fun r : Nat => y - (r : Int))) +
            listProdInt (R.map (fun r : Nat => y - (r : Int))) = y ^ R.length - c := by omega
  rw [hl, Int.zero_add] at hadd
  exact cong_symm hadd

/-- Geometric quotient polynomial `G(X) = ∑_{j=0}^{t-1} r^(t-1-j) X^j` so `(X - r) * G(X) = X^t - r^t`. -/
def geomPoly (r : Int) : Nat → List Int
  | 0 => []
  | n + 1 => (r ^ n) :: geomPoly r n

theorem geomPoly_length (r : Int) (n : Nat) : (geomPoly r n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [geomPoly, ih]

theorem geomPoly_getLast (r : Int) (n : Nat) (hn : n ≥ 1) :
    (geomPoly r n).getLast (by intro h; have := congrArg List.length h; rw [geomPoly_length] at this; simp at this; omega) = 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [geomPoly]
    | succ k' =>
      simp only [geomPoly]
      exact ih (by omega)

theorem polyEvalInt_geomPoly_mul (r x : Int) (n : Nat) :
    (x - r) * polyEvalInt (geomPoly r n) x = x ^ n - r ^ n := by
  induction n with
  | zero => simp [geomPoly, polyEvalInt]
  | succ k ih =>
    simp only [geomPoly, polyEvalInt, Int.mul_add]
    rw [Int.mul_left_comm (x - r) x, ih, Int.sub_mul, Int.mul_sub, Int.pow_succ, Int.pow_succ]
    rw [Int.mul_comm x (x ^ k), Int.mul_comm r (r ^ k)]
    omega

theorem polyEvalInt_geomPoly_self (r : Int) (n : Nat) :
    polyEvalInt (geomPoly r n) r = (n : Int) * r ^ (n - 1) := by
  induction n with
  | zero => simp [geomPoly, polyEvalInt]
  | succ k ih =>
    simp only [geomPoly, polyEvalInt, ih]
    cases k with
    | zero => simp
    | succ k' =>
      have h1 : r * ((k' + 1 : Nat) : Int) * r ^ k' = ((k' + 1 : Nat) : Int) * r ^ (k' + 1) := by
        rw [Int.mul_comm r ((k' + 1 : Nat) : Int), Int.mul_assoc, Int.pow_succ, Int.mul_comm r (r ^ k')]
      have h2 : r * (((k' + 1 : Nat) : Int) * r ^ k') = ((k' + 1 : Nat) : Int) * r ^ (k' + 1) := by
        rw [← Int.mul_assoc, h1]
      simp only [Nat.add_sub_cancel]
      rw [h2]
      have h3 : ((k' + 2 : Nat) : Int) = 1 + ((k' + 1 : Nat) : Int) := by omega
      change r ^ (k' + 1) + ((k' + 1 : Nat) : Int) * r ^ (k' + 1) = ((k' + 2 : Nat) : Int) * r ^ (k' + 1)
      rw [h3, Int.add_mul, Int.one_mul]

/-- Derivative evaluation at a `t`-th root of unity `r ∈ R`:
    `r * ∏_{s ∈ R.erase r} (r - s) ≡ t [MOD p]`. -/
theorem root_derivative_prod_cong {p : Nat} (hp : IsPrime p)
    (R : List Nat) (hR_ne : R.length ≥ 1) (hR_nd : R.Nodup)
    (hR_sub : ∀ s ∈ R, s ∈ nzRange p)
    (hR_roots : ∀ s ∈ R, (s : Int) ^ R.length ≡ 1 [MOD p])
    {r : Nat} (hr : r ∈ R) :
    (r : Int) * listProdInt ((R.erase r).map (fun s : Nat => (r : Int) - (s : Int))) ≡ (R.length : Int) [MOD p] := by
  let t := R.length
  let R' := R.erase r
  have hperm : R.Perm (r :: R') := List.perm_cons_erase hr
  have hR'_nd : R'.Nodup := (List.nodup_cons.mp (hperm.nodup_iff.mp hR_nd)).2
  have hr_notin : r ∉ R' := (List.nodup_cons.mp (hperm.nodup_iff.mp hR_nd)).1
  have hR'_len : R'.length = t - 1 := by
    have := hperm.length_eq; simp only [List.length_cons] at this; omega
  have hR'_sub : ∀ s ∈ R', s ∈ nzRange p := fun s hs => hR_sub s (hperm.mem_iff.mpr (by simp [hs]))
  let P := geomPoly (r : Int) t
  let Q := polyFromRoots R'
  have hP_len : P.length = t := geomPoly_length (r : Int) t
  have hQ_len : Q.length = t := by rw [polyFromRoots_length, hR'_len]; omega
  let D := polySubEqualLen P Q
  have hD_len : D.length = t := by rw [polySubEqualLen_length P Q (hP_len.trans hQ_len.symm), hP_len]
  have hP_ne : P ≠ [] := by intro h; rw [h] at hP_len; simp at hP_len; omega
  have hD_ne : D ≠ [] := by intro h; rw [h] at hD_len; simp at hD_len; omega
  have hD_last : D.getLast hD_ne = 0 := by
    dsimp [D]
    rw [polySubEqualLen_getLast P Q hP_ne (hP_len.trans hQ_len.symm),
        geomPoly_getLast (r : Int) t hR_ne, polyFromRoots_getLast R']
    omega
  let D' := dropLastInt D
  have hD'_len : D'.length = R'.length := by rw [dropLastInt_length, hD_len, hR'_len]
  have hD'_eval : ∀ x : Int, polyEvalInt D' x = polyEvalInt P x - listProdInt (R'.map (fun s : Nat => x - (s : Int))) := by
    intro x
    have hs := list_eq_dropLast_append D hD_ne
    have he := congrArg (fun L => polyEvalInt L x) hs
    rw [polyEvalInt_append_single, hD_last] at he
    simp only [Int.zero_mul, Int.add_zero] at he
    rw [← he]; dsimp [D]; rw [polyEvalInt_subEqualLen, polyEvalInt_fromRoots]
  have hD'_roots : ∀ s ∈ R', polyEvalInt D' (s : Int) ≡ 0 [MOD p] := by
    intro s hs
    have hs_in : s ∈ R := hperm.mem_iff.mpr (by simp [hs])
    have hs_ne_r : s ≠ r := fun heq => hr_notin (heq ▸ hs)
    have hsr_nd : ¬ ((p : Int) ∣ ((s : Int) - (r : Int))) := by
      have hs_b := mem_nzRange.mp (hR_sub s hs_in)
      have hr_b := mem_nzRange.mp (hR_sub r hr)
      intro hd
      have hcong : (s : Int) ≡ (r : Int) [MOD p] := hd
      have hp_pos : p > 0 := by have := hp.1; omega
      rw [cong_nat_iff hp_pos, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcong
      exact hs_ne_r hcong
    have hmul0 : ((s : Int) - (r : Int)) * polyEvalInt D' (s : Int) ≡ 0 [MOD p] := by
      rw [hD'_eval, Int.mul_sub, polyEvalInt_geomPoly_mul]
      have h1 : (s : Int) ^ t - (r : Int) ^ t ≡ 0 [MOD p] := by
        have := cong_sub (hR_roots s hs_in) (hR_roots r hr)
        have h0 : (1 : Int) - 1 = 0 := by omega
        rw [h0] at this; exact this
      have hprod0 : listProdInt (R'.map (fun u : Nat => (s : Int) - (u : Int))) = 0 := by
        have hgen : ∀ (L : List Nat), s ∈ L → listProdInt (L.map (fun u : Nat => (s : Int) - (u : Int))) = 0 := by
          intro L hL
          induction L with
          | nil => simp at hL
          | cons u us ih =>
            simp only [List.map_cons, listProdInt_cons]
            rcases List.mem_cons.mp hL with rfl | hus
            · have h0 : (s : Int) - (s : Int) = 0 := by omega
              rw [h0, Int.zero_mul]
            · rw [ih hus, Int.mul_zero]
        exact hgen R' hs
      rw [hprod0, Int.mul_zero, Int.sub_zero]; exact h1
    exact cong_cancel_left hp hsr_nd (by simpa [Int.mul_zero] using hmul0)
  have hdvd := poly_all_coeff_dvd_of_roots hp R' hR'_nd hR'_sub R'.length D' hD'_len (Nat.le_refl _) hD'_roots
  have hr0 := polyEvalInt_cong_zero_of_all_dvd D' hdvd (r : Int)
  rw [hD'_eval, polyEvalInt_geomPoly_self] at hr0
  have h1 : listProdInt (R'.map (fun s : Nat => (r : Int) - (s : Int))) ≡ (t : Int) * (r : Int) ^ (t - 1) [MOD p] := by
    have hadd := cong_add hr0 (cong_refl p (listProdInt (R'.map (fun s : Nat => (r : Int) - (s : Int)))))
    have hl : (t : Int) * (r : Int) ^ (t - 1) - listProdInt (R'.map (fun s : Nat => (r : Int) - (s : Int))) +
              listProdInt (R'.map (fun s : Nat => (r : Int) - (s : Int))) = (t : Int) * (r : Int) ^ (t - 1) := by omega
    rw [hl, Int.zero_add] at hadd
    exact cong_symm hadd
  have hmul := cong_mul (cong_refl p (r : Int)) h1
  have hrpow : (r : Int) * ((t : Int) * (r : Int) ^ (t - 1)) = (t : Int) * (r : Int) ^ t := by
    rw [Int.mul_left_comm, Int.mul_comm (r : Int) ((r : Int) ^ (t - 1))]
    have ht' : t = (t - 1) + 1 := by omega
    have hrp : (r : Int) ^ t = (r : Int) ^ (t - 1) * (r : Int) := by
      conv => lhs; rw [ht']
      rw [Int.pow_succ]
    rw [hrp]
  rw [hrpow] at hmul
  have h2 := cong_mul (cong_refl p (t : Int)) (hR_roots r hr)
  rw [Int.mul_one] at h2
  exact cong_trans hmul h2

/-- Combinatorial identity: for any `Nodup` list `R`,
    `∏_{r ∈ R} ∏_{s ∈ R.erase r} (r - s) = (-1)^(R.length * (R.length - 1) / 2) * ∏_{(a, b) ∈ orderedPairs R} (b - a)^2`. -/
theorem double_diff_prod_eq_disc (R : List Nat) (hnd : R.Nodup) :
    listProdInt (R.map (fun r : Nat => listProdInt ((R.erase r).map (fun s : Nat => (r : Int) - (s : Int))))) =
      (-1 : Int) ^ (R.length * (R.length - 1) / 2) *
      listProdInt ((orderedPairs R).map (fun ab => ((ab.2 : Int) - (ab.1 : Int)) ^ 2)) := by
  induction R with
  | nil => simp [orderedPairs]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hx_notin, hxs_nd⟩
    simp only [List.map_cons, listProdInt_cons, orderedPairs, List.map_append, listProdInt_append]
    have herase_x : (x :: xs).erase x = xs := by simp
    rw [herase_x]
    -- For r ∈ xs, (x :: xs).erase r = x :: (xs.erase r)
    have hmap_xs : xs.map (fun r : Nat => listProdInt (((x :: xs).erase r).map (fun s : Nat => (r : Int) - (s : Int)))) =
        xs.map (fun r : Nat => ((r : Int) - (x : Int)) * listProdInt ((xs.erase r).map (fun s : Nat => (r : Int) - (s : Int)))) := by
      apply List.map_congr_left
      intro r hr
      have hne : x ≠ r := fun h => hx_notin (h ▸ hr)
      have heq : (x :: xs).erase r = x :: xs.erase r := by
        simp [beq_eq_false_iff_ne.mpr hne]
      rw [heq, List.map_cons, listProdInt_cons]
    rw [hmap_xs, listProdInt_map_mul, ih hxs_nd]
    -- Compare ∏_{s ∈ xs} (x - s) with (-1)^xs.length * ∏_{s ∈ xs} (s - x)
    have hflip : listProdInt (xs.map (fun s : Nat => (x : Int) - (s : Int))) =
        (-1 : Int) ^ xs.length * listProdInt (xs.map (fun s : Nat => (s : Int) - (x : Int))) := by
      have : xs.map (fun s : Nat => (x : Int) - (s : Int)) = xs.map (fun s : Nat => (-1 : Int) * ((s : Int) - (x : Int))) := by
        apply List.map_congr_left; intro s _; omega
      rw [this, listProdInt_map_mul, listProdInt_map_const]
    have hsq_xs : listProdInt (xs.map (fun s : Nat => (s : Int) - (x : Int))) *
                  listProdInt (xs.map (fun s : Nat => (s : Int) - (x : Int))) =
                  listProdInt ((xs.map (fun y => (x, y))).map (fun ab => ((ab.2 : Int) - (ab.1 : Int)) ^ 2)) := by
      rw [List.map_map, ← listProdInt_map_mul]
      congr 1; apply List.map_congr_left; intro s _; simp [Int.pow_succ]
    rw [hflip]
    -- Exponent arithmetic: xs.length + xs.length * (xs.length - 1) / 2 = (xs.length + 1) * xs.length / 2
    have hexp : xs.length + xs.length * (xs.length - 1) / 2 = (xs.length + 1) * xs.length / 2 := by
      have h1 : 2 * (xs.length * (xs.length - 1) / 2) = xs.length * (xs.length - 1) := by
        cases hlen : xs.length with
        | zero => simp
        | succ k =>
          have : (k + 1) * k % 2 = 0 := by
            by_cases hk : k % 2 = 0
            · have hk2 : k = 2 * (k / 2) := by omega
              have hprod : (k + 1) * k = 2 * ((k + 1) * (k / 2)) := by
                calc (k + 1) * k = (k + 1) * (2 * (k / 2)) := by rw [← hk2]
                  _ = ((k + 1) * 2) * (k / 2) := (Nat.mul_assoc _ _ _).symm
                  _ = (2 * (k + 1)) * (k / 2) := by rw [Nat.mul_comm (k + 1) 2]
                  _ = 2 * ((k + 1) * (k / 2)) := Nat.mul_assoc _ _ _
              rw [hprod]; omega
            · have hk2 : k + 1 = 2 * ((k + 1) / 2) := by omega
              have hprod : (k + 1) * k = 2 * (((k + 1) / 2) * k) := by
                calc (k + 1) * k = (2 * ((k + 1) / 2)) * k := by rw [← hk2]
                  _ = 2 * (((k + 1) / 2) * k) := Nat.mul_assoc _ _ _
              rw [hprod]; omega
          simp only [Nat.add_sub_cancel]; omega
      have h2 : (xs.length + 1) * xs.length = 2 * xs.length + xs.length * (xs.length - 1) := by
        cases xs.length with
        | zero => simp
        | succ k =>
          simp only [Nat.add_sub_cancel]
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
          omega
      omega
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [← hexp, Int.pow_add, ← hsq_xs]
    let A := (-1 : Int) ^ xs.length
    let B := listProdInt (xs.map (fun s : Nat => (s : Int) - (x : Int)))
    let C := (-1 : Int) ^ (xs.length * (xs.length - 1) / 2)
    let D := listProdInt ((orderedPairs xs).map (fun ab => ((ab.2 : Int) - (ab.1 : Int)) ^ 2))
    change (A * B) * (B * (C * D)) = (A * C) * ((B * B) * D)
    calc (A * B) * (B * (C * D))
        = A * (B * (B * (C * D))) := Int.mul_assoc _ _ _
      _ = A * ((B * B) * (C * D)) := by rw [Int.mul_assoc B B]
      _ = A * (C * ((B * B) * D)) := by
            rw [← Int.mul_assoc (B * B) C D, Int.mul_comm (B * B) C, Int.mul_assoc]
      _ = (A * C) * ((B * B) * D) := by rw [← Int.mul_assoc]

/-- Discriminant of `T^t - 1` mod `p`:
    if `W` is the `Nodup` list of all `t ≥ 1` distinct `t`-th roots of unity in `nzRange p`, then
    `∏_{(a, b) ∈ orderedPairs W} (b - a)^2 ≡ (-1)^(t * (t + 1) / 2 - 1) * t^t [MOD p]`. -/
theorem disc_roots_of_unity {p : Nat} (hp : IsPrime p)
    (W : List Nat) (hW_ne : W.length ≥ 1) (hW_nd : W.Nodup)
    (hW_sub : ∀ w ∈ W, w ∈ nzRange p)
    (hW_roots : ∀ w ∈ W, (w : Int) ^ W.length ≡ 1 [MOD p]) :
    listProdInt ((orderedPairs W).map (fun ab => ((ab.2 : Int) - (ab.1 : Int)) ^ 2)) ≡
      (-1 : Int) ^ (W.length * (W.length + 1) / 2 - 1) * (W.length : Int) ^ W.length [MOD p] := by
  let t := W.length
  -- Product of r * ∏_{s ∈ W.erase r} (r - s) over r ∈ W ≡ t^t
  have hprod_deriv :
      listProdInt (W.map (fun r : Nat => (r : Int))) *
      listProdInt (W.map (fun r : Nat => listProdInt ((W.erase r).map (fun s : Nat => (r : Int) - (s : Int))))) ≡
      (t : Int) ^ t [MOD p] := by
    rw [← listProdInt_map_mul]
    have h1 := cong_listProdInt W
      (fun r : Nat => (r : Int) * listProdInt ((W.erase r).map (fun s : Nat => (r : Int) - (s : Int))))
      (fun _ => (t : Int))
      (fun r hr => root_derivative_prod_cong hp W hW_ne hW_nd hW_sub hW_roots hr)
    rw [listProdInt_map_const] at h1
    exact h1
  -- Product of roots: ∏_{r ∈ W} r ≡ (-1)^(t - 1) [MOD p] (evaluating ∏ (0 - r) ≡ 0^t - 1)
  have hprod_roots : listProdInt (W.map (fun r : Nat => (r : Int))) ≡ (-1 : Int) ^ (t - 1) [MOD p] := by
    have h0 := poly_prod_linear_cong hp W hW_ne hW_nd hW_sub 1 hW_roots 0
    have h0pow : (0 : Int) ^ t = 0 := by
      have ht' : t = (t - 1) + 1 := by omega
      rw [ht', Int.pow_succ]; simp
    rw [h0pow, Int.zero_sub] at h0
    have hneg : W.map (fun r : Nat => (0 : Int) - (r : Int)) = W.map (fun r : Nat => (-1 : Int) * (r : Int)) := by
      apply List.map_congr_left; intro r _; omega
    rw [hneg, listProdInt_map_mul, listProdInt_map_const] at h0
    have hm := cong_mul (cong_refl p ((-1 : Int) ^ t)) h0
    have hsq : (-1 : Int) ^ t * (-1 : Int) ^ t = 1 := by
      rw [← Int.pow_add, show t + t = 2 * t by omega, neg_one_pow_two_mul]
    rw [← Int.mul_assoc, hsq, Int.one_mul] at hm
    have hrhs : (-1 : Int) ^ t * (-1 : Int) = (-1 : Int) ^ (t - 1) := by
      have ht' : t = (t - 1) + 1 := by omega
      rw [ht', Int.pow_succ, Int.mul_assoc]
      simp
    rw [hrhs] at hm
    exact hm
  -- Combine with double_diff_prod_eq_disc
  rw [double_diff_prod_eq_disc W hW_nd] at hprod_deriv
  let D := listProdInt ((orderedPairs W).map (fun ab => ((ab.2 : Int) - (ab.1 : Int)) ^ 2))
  have hcomb : ((-1 : Int) ^ (t - 1) * (-1 : Int) ^ (t * (t - 1) / 2)) * D ≡ (t : Int) ^ t [MOD p] := by
    have h1 := cong_mul (cong_symm hprod_roots) (cong_refl p ((-1 : Int) ^ (t * (t - 1) / 2) * D))
    rw [← Int.mul_assoc] at h1
    exact cong_trans h1 hprod_deriv
  rw [← Int.pow_add] at hcomb
  have hexp : (t - 1) + t * (t - 1) / 2 = t * (t + 1) / 2 - 1 := by
    have h2 : t * (t - 1) % 2 = 0 := by
      by_cases ht : t % 2 = 0
      · have : t = 2 * (t / 2) := by omega
        rw [this, Nat.mul_assoc]; omega
      · have : t - 1 = 2 * ((t - 1) / 2) := by omega
        rw [this, ← Nat.mul_assoc, Nat.mul_comm t 2, Nat.mul_assoc]; omega
    have h3 : t * (t + 1) = 2 * t + t * (t - 1) := by
      cases ht : t with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
        omega
    omega
  rw [hexp] at hcomb
  have hm := cong_mul (cong_refl p ((-1 : Int) ^ (t * (t + 1) / 2 - 1))) hcomb
  have hsq : (-1 : Int) ^ (t * (t + 1) / 2 - 1) * (-1 : Int) ^ (t * (t + 1) / 2 - 1) = 1 := by
    rw [← Int.pow_add, show (t * (t + 1) / 2 - 1) + (t * (t + 1) / 2 - 1) = 2 * (t * (t + 1) / 2 - 1) by omega,
        neg_one_pow_two_mul]
  rw [← Int.mul_assoc, hsq, Int.one_mul] at hm
  exact hm

/-! ### Section 2: Master Cross-Fiber Identity for `p ≡ 1 (mod 4)` -/

/-- Master parity congruence for `p ≡ 1 (mod 4)`:
    if `d ≥ 2` is an even divisor of `(p - 1) / 2` such that `x^16 % p = y^16 % p ↔ x^(2*d) % p = y^(2*d) % p`
    on `halfRange p` (which holds with `d = 8, 4, 2` for `p ≡ 1, 9 (mod 16)` and `p ≡ 5 (mod 8)`),
    then writing `t = ((p - 1) / 2) / d`:
    `(-1)^(N16 p) ≡ (-1)^((d / 2) * (t * (t + 1) / 2)) * (2 * d)^((p - 1) / 4) [MOD p]`. -/
theorem master_parity_mod4_eq1 {p d : Nat} (hp : IsPrime p) (hp4 : p % 4 = 1)
    (hd2 : d ≥ 2) (hdeven : d % 2 = 0) (hd_dvd : d ∣ (p - 1) / 2)
    (hfiber_eq : ∀ i ∈ halfRange p, ∀ j ∈ halfRange p,
      i ^ 16 % p = j ^ 16 % p ↔ i ^ (2 * d) % p = j ^ (2 * d) % p) :
    let t := ((p - 1) / 2) / d
    (-1 : Int) ^ (N16 p) ≡
      (-1 : Int) ^ ((d / 2) * (t * (t + 1) / 2)) * ((2 * d : Nat) : Int) ^ ((p - 1) / 4) [MOD p] := by
  have hp_pos : p > 0 := by have := hp.1; omega
  have hp5 : p ≥ 5 := by have := hp.1; omega
  let m := (p - 1) / 2
  let t := m / d
  have hdt : d * t = m := Nat.mul_div_cancel' hd_dvd
  have ht1 : t ≥ 1 := by
    by_cases h : t ≥ 1
    · exact h
    · exfalso
      have ht0 : t = 0 := Nat.eq_zero_of_not_pos h
      rw [ht0, Nat.mul_zero] at hdt
      have hm_pos : m ≥ 2 := by dsimp [m]; omega
      omega
  -- Construct primitive root g (normalized to Nat) and the list W of t distinct t-th roots of unity
  rcases exists_primitive_root hp with ⟨gInt, hgInt_nd, hgInt_ord⟩
  let g : Nat := (gInt % (p : Int)).toNat
  have hg_cong : (g : Int) ≡ gInt [MOD p] := by
    have hnn : 0 ≤ gInt % (p : Int) := Int.emod_nonneg gInt (by omega)
    have hcast : (g : Int) = gInt % (p : Int) := Int.toNat_of_nonneg hnn
    rw [hcast]
    exact (cong_iff_emod_eq hp_pos _ _).mpr (by rw [Int.emod_emod])
  have hg_ord : HasOrder p (g : Int) (p - 1) := by
    refine ⟨hgInt_ord.1, cong_trans (cong_pow hg_cong (p - 1)) hgInt_ord.2.1, ?_⟩
    intro k hk1 hk2 hpow
    exact hgInt_ord.2.2 k hk1 hk2 (cong_trans (cong_pow (cong_symm hg_cong) k) hpow)
  have hg_nd : ¬ ((p : Int) ∣ (g : Int)) := by
    intro hdg
    rcases hg_cong with ⟨q, hq⟩
    rcases hdg with ⟨r, hr⟩
    exact hgInt_nd ⟨r - q, by rw [Int.mul_sub]; omega⟩
  let W : List Nat := (List.range t).map (fun k => (g ^ (2 * d * k)) % p)
  have hW_len : W.length = t := by simp [W]
  have h2dt : 2 * d * t = p - 1 := by
    have : 2 * m = p - 1 := by omega
    rw [← this, ← hdt, Nat.mul_assoc]
  have hW_nd : W.Nodup := by
    apply nodup_map_of_injOn List.nodup_range
    intro k1 hk1 k2 hk2 heq
    rw [List.mem_range] at hk1 hk2
    have hc : (g : Int) ^ (2 * d * k1) ≡ (g : Int) ^ (2 * d * k2) [MOD p] := by
      have h1 := cong_natMod p (g ^ (2 * d * k1))
      have h2 := cong_natMod p (g ^ (2 * d * k2))
      rw [heq] at h1
      have h3 := cong_trans (cong_symm h1) h2
      simpa [Int.natCast_pow] using h3
    by_cases hle : k1 ≤ k2
    · have hpow : (g : Int) ^ (2 * d * k2) = (g : Int) ^ (2 * d * k1) * (g : Int) ^ (2 * d * (k2 - k1)) := by
        rw [← Int.pow_add]; congr 1; rw [← Nat.mul_add, Nat.add_sub_cancel' hle]
      rw [hpow] at hc
      have h1 := cong_cancel_left hp (prime_not_dvd_pow hp hg_nd (2 * d * k1))
        (show (g : Int) ^ (2 * d * k1) * (g : Int) ^ (2 * d * (k2 - k1)) ≡ (g : Int) ^ (2 * d * k1) * 1 [MOD p] by
          rw [Int.mul_one]; exact cong_symm hc)
      have hdvd := order_dvd_of_pow_cong_one hg_ord h1
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero =>
        rw [Nat.mul_zero] at hq
        have : k2 - k1 = 0 := by
          by_cases hz : k2 - k1 = 0
          · exact hz
          · exfalso; have : 2 * d * (k2 - k1) ≥ 2 * d := Nat.le_mul_of_pos_right _ (by omega); omega
        omega
      | succ q' =>
        have hge : (p - 1) * (q' + 1) ≥ p - 1 := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have hlt : 2 * d * (k2 - k1) < 2 * d * t := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
    · have hpow : (g : Int) ^ (2 * d * k1) = (g : Int) ^ (2 * d * k2) * (g : Int) ^ (2 * d * (k1 - k2)) := by
        rw [← Int.pow_add]; congr 1; rw [← Nat.mul_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow] at hc
      have h1 := cong_cancel_left hp (prime_not_dvd_pow hp hg_nd (2 * d * k2))
        (show (g : Int) ^ (2 * d * k2) * (g : Int) ^ (2 * d * (k1 - k2)) ≡ (g : Int) ^ (2 * d * k2) * 1 [MOD p] by
          rw [Int.mul_one]; exact hc)
      have hdvd := order_dvd_of_pow_cong_one hg_ord h1
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero =>
        rw [Nat.mul_zero] at hq
        have : k1 - k2 = 0 := by
          by_cases hz : k1 - k2 = 0
          · exact hz
          · exfalso; have : 2 * d * (k1 - k2) ≥ 2 * d := Nat.le_mul_of_pos_right _ (by omega); omega
        omega
      | succ q' =>
        have hge : (p - 1) * (q' + 1) ≥ p - 1 := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have hlt : 2 * d * (k1 - k2) < 2 * d * t := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
  have hW_sub : ∀ w ∈ W, w ∈ nzRange p := by
    intro w hw
    rw [List.mem_map] at hw
    rcases hw with ⟨k, _, rfl⟩
    have hlt : g ^ (2 * d * k) % p < p := Nat.mod_lt _ hp_pos
    have hne0 : g ^ (2 * d * k) % p ≠ 0 := by
      intro h0
      have hd : p ∣ g ^ (2 * d * k) := Nat.dvd_of_mod_eq_zero h0
      have hd' : (p : Int) ∣ (g : Int) ^ (2 * d * k) := by
        rw [← Int.natCast_pow]; exact (dvd_int_ofNat_iff p _).mpr hd
      exact prime_not_dvd_pow hp hg_nd _ hd'
    exact mem_nzRange.mpr ⟨by omega, by omega⟩
  have hW_roots : ∀ w ∈ W, (w : Int) ^ W.length ≡ 1 [MOD p] := by
    intro w hw
    rw [hW_len]
    rw [List.mem_map] at hw
    rcases hw with ⟨k, _, rfl⟩
    have h1 := cong_pow (cong_natMod p (g ^ (2 * d * k))) t
    rw [Int.natCast_pow, ← Int.pow_mul,
        show 2 * d * k * t = (p - 1) * k by
          rw [Nat.mul_assoc (2 * d) k t, Nat.mul_comm k t, ← Nat.mul_assoc (2 * d) t k, h2dt],
        Int.pow_mul] at h1
    have h2 := cong_pow hg_ord.2.1 k
    rw [Int.one_pow] at h2
    exact cong_trans h1 h2
  -- Every x ∈ halfRange p has x^(2*d) % p ∈ W
  have hmem_W : ∀ x ∈ halfRange p, x ^ (2 * d) % p ∈ W := by
    intro x hx
    have hx_b := mem_halfRange.mp hx
    have hx_nd : ¬ ((p : Int) ∣ (x : Int)) := prime_not_dvd_of_lt hx_b.1 (by omega)
    let w := x ^ (2 * d) % p
    have hw_lt : w < p := Nat.mod_lt _ hp_pos
    have hw_ne0 : w ≠ 0 := by
      intro h0
      have hd : (p : Int) ∣ (x : Int) ^ (2 * d) := by
        rw [← Int.natCast_pow]; exact (dvd_int_ofNat_iff p _).mpr (Nat.dvd_of_mod_eq_zero h0)
      exact prime_not_dvd_pow hp hx_nd _ hd
    have hw_nz : w ∈ nzRange p := mem_nzRange.mpr ⟨by omega, by omega⟩
    have hw_pow : (w : Int) ^ t ≡ 1 [MOD p] := by
      have h1 := cong_pow (cong_natMod p (x ^ (2 * d))) t
      rw [Int.natCast_pow, ← Int.pow_mul, h2dt] at h1
      exact cong_trans h1 (fermat_little hp hx_nd)
    -- Since W has t distinct roots of X^t - 1, any root in nzRange p lies in W
    have h0 := poly_prod_linear_cong hp W (by omega) hW_nd hW_sub 1 hW_roots (w : Int)
    rw [hW_len] at h0
    have hzero : listProdInt (W.map (fun r : Nat => (w : Int) - (r : Int))) ≡ 0 [MOD p] := by
      have hsub := cong_sub hw_pow (cong_refl p 1)
      have : (1 : Int) - 1 = 0 := by omega
      rw [this] at hsub
      exact cong_trans h0 hsub
    rw [cong_zero_iff_dvd] at hzero
    -- Since p is prime, p ∣ (w - r) for some r ∈ W, hence w = r ∈ W
    have hex : ∀ (L : List Nat), (∀ r ∈ L, r ∈ nzRange p) →
        (p : Int) ∣ listProdInt (L.map (fun r : Nat => (w : Int) - (r : Int))) → w ∈ L := by
      intro L hL hd
      induction L with
      | nil =>
        simp only [List.map_nil, listProdInt_nil] at hd
        have := (dvd_int_ofNat_iff p 1).mp hd
        rcases this with ⟨q, hq⟩
        cases q with
        | zero => omega
        | succ q' => have : p * (q' + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos _); omega
      | cons r rs ih =>
        simp only [List.map_cons, listProdInt_cons] at hd
        rcases prime_dvd_mul_int hp hd with hwr | hrest
        · have hr_b := mem_nzRange.mp (hL r (by simp))
          have hc : (w : Int) ≡ (r : Int) [MOD p] := hwr
          rw [cong_nat_iff hp_pos, Nat.mod_eq_of_lt hw_lt, Nat.mod_eq_of_lt (by omega)] at hc
          subst hc; simp
        · exact List.mem_cons_of_mem r (ih (fun s hs => hL s (by simp [hs])) hrest)
    exact hex W hW_sub hzero
  -- Define fibers F w = (halfRange p).filter (fun x => decide (x^(2*d) % p = w))
  let F : Nat → List Nat := fun w => (halfRange p).filter (fun x => decide (x ^ (2 * d) % p = w))
  -- For each w ∈ W, F w has length d and ∏_{x ∈ F w} (y^2 - x^2) ≡ (y^2)^d - w [MOD p]!
  have hF_size_and_prod : ∀ w ∈ W,
      (F w).length = d ∧
      ∀ y : Int, listProdInt ((F w).map (fun x : Nat => y - (x : Int) ^ 2)) ≡ y ^ d - (w : Int) [MOD p] := by
    intro w hw
    rw [List.mem_map] at hw
    rcases hw with ⟨k, hk, rfl⟩
    -- Explicit d elements in F w: halfBar p (g^(k + j * t)) for j = 0, ..., d - 1
    let elems := (List.range d).map (fun j => halfBar p (g ^ (k + j * t)))
    have helems_mem : ∀ x ∈ elems, x ∈ F (g ^ (2 * d * k) % p) := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨j, _, rfl⟩
      rw [List.mem_filter]
      have hgk_nd : ¬ (p ∣ g ^ (k + j * t)) := by
        intro hd
        have : (p : Int) ∣ (g : Int) ^ (k + j * t) := by
          rw [← Int.natCast_pow]; exact (dvd_int_ofNat_iff p _).mpr hd
        exact prime_not_dvd_pow hp hg_nd _ this
      refine ⟨halfBar_mem_halfRange hp (by omega) hgk_nd, decide_eq_true ?_⟩
      have hsq := halfBar_sq_cong (p := p) (x := g ^ (k + j * t)) hp_pos
      have hpow := cong_pow hsq d
      rw [← Int.pow_mul, ← Int.pow_mul, Int.natCast_pow, ← Int.pow_mul] at hpow
      have hexp : (k + j * t) * (2 * d) = 2 * d * k + (p - 1) * j := by
        rw [Nat.add_mul, Nat.mul_comm k (2 * d), Nat.mul_assoc j t (2 * d),
            Nat.mul_comm t (2 * d), h2dt, Nat.mul_comm j (p - 1)]
      rw [hexp, Int.pow_add] at hpow
      have hflt : (g : Int) ^ ((p - 1) * j) ≡ 1 [MOD p] := by
        rw [Int.pow_mul]; simpa [Int.one_pow] using cong_pow hg_ord.2.1 j
      have h2 := cong_trans hpow (cong_mul (cong_refl p ((g : Int) ^ (2 * d * k))) hflt)
      rw [Int.mul_one] at h2
      rw [← Int.natCast_pow, ← Int.natCast_pow, cong_nat_iff hp_pos] at h2
      exact h2
    have helems_nd : elems.Nodup := by
      apply nodup_map_of_injOn List.nodup_range
      intro j1 hj1 j2 hj2 heq
      rw [List.mem_range] at hj1 hj2
      have hsq1 := halfBar_sq_cong (p := p) (x := g ^ (k + j1 * t)) hp_pos
      have hsq2 := halfBar_sq_cong (p := p) (x := g ^ (k + j2 * t)) hp_pos
      rw [heq] at hsq1
      have hc := cong_trans (cong_symm hsq1) hsq2
      rw [Int.natCast_pow, Int.natCast_pow, ← Int.pow_mul, ← Int.pow_mul] at hc
      by_cases hle : j1 ≤ j2
      · have hpow : (g : Int) ^ ((k + j2 * t) * 2) =
            (g : Int) ^ ((k + j1 * t) * 2) * (g : Int) ^ (2 * t * (j2 - j1)) := by
          rw [← Int.pow_add]; congr 1
          have : (k + j2 * t) * 2 = (k + j1 * t) * 2 + (j2 - j1) * t * 2 := by
            rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]; congr 1
            rw [← Nat.add_mul, ← Nat.add_mul, Nat.add_sub_cancel' hle]
          rw [this, Nat.mul_comm (j2 - j1) t, Nat.mul_comm (t * (j2 - j1)) 2, Nat.mul_assoc]
        rw [hpow] at hc
        have h1 := cong_cancel_left hp (prime_not_dvd_pow hp hg_nd _)
          (show (g : Int) ^ ((k + j1 * t) * 2) * (g : Int) ^ (2 * t * (j2 - j1)) ≡
                (g : Int) ^ ((k + j1 * t) * 2) * 1 [MOD p] by rw [Int.mul_one]; exact cong_symm hc)
        have hdvd := order_dvd_of_pow_cong_one hg_ord h1
        rcases hdvd with ⟨q, hq⟩
        cases q with
        | zero =>
          rw [Nat.mul_zero] at hq
          by_cases hz : j2 - j1 = 0
          · omega
          · exfalso; have : 2 * t * (j2 - j1) ≥ 2 * t := Nat.le_mul_of_pos_right _ (by omega); omega
        | succ q' =>
          have hge : (p - 1) * (q' + 1) ≥ p - 1 := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          have hlt : 2 * t * (j2 - j1) < 2 * t * d := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          have h2td : 2 * t * d = p - 1 := by rw [Nat.mul_assoc, Nat.mul_comm t d, ← Nat.mul_assoc, h2dt]
          omega
      · have hpow : (g : Int) ^ ((k + j1 * t) * 2) =
            (g : Int) ^ ((k + j2 * t) * 2) * (g : Int) ^ (2 * t * (j1 - j2)) := by
          rw [← Int.pow_add]; congr 1
          have : (k + j1 * t) * 2 = (k + j2 * t) * 2 + (j1 - j2) * t * 2 := by
            rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]; congr 1
            rw [← Nat.add_mul, ← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
          rw [this, Nat.mul_comm (j1 - j2) t, Nat.mul_comm (t * (j1 - j2)) 2, Nat.mul_assoc]
        rw [hpow] at hc
        have h1 := cong_cancel_left hp (prime_not_dvd_pow hp hg_nd _)
          (show (g : Int) ^ ((k + j2 * t) * 2) * (g : Int) ^ (2 * t * (j1 - j2)) ≡
                (g : Int) ^ ((k + j2 * t) * 2) * 1 [MOD p] by rw [Int.mul_one]; exact hc)
        have hdvd := order_dvd_of_pow_cong_one hg_ord h1
        rcases hdvd with ⟨q, hq⟩
        cases q with
        | zero =>
          rw [Nat.mul_zero] at hq
          by_cases hz : j1 - j2 = 0
          · omega
          · exfalso; have : 2 * t * (j1 - j2) ≥ 2 * t := Nat.le_mul_of_pos_right _ (by omega); omega
        | succ q' =>
          have hge : (p - 1) * (q' + 1) ≥ p - 1 := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          have hlt : 2 * t * (j1 - j2) < 2 * t * d := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          have h2td : 2 * t * d = p - 1 := by rw [Nat.mul_assoc, Nat.mul_comm t d, ← Nat.mul_assoc, h2dt]
          omega
    -- Squares of elements in F w are distinct roots of X^d - w in nzRange p, so |F w| ≤ d!
    let sqs := (F (g ^ (2 * d * k) % p)).map (fun x => (x * x) % p)
    have hsqs_nd : sqs.Nodup := by
      apply nodup_map_of_injOn ((nodup_halfRange p).filter _)
      intro x1 hx1 x2 hx2 heq
      have hx1_m := (List.mem_filter.mp hx1).1
      have hx2_m := (List.mem_filter.mp hx2).1
      have hc : (x1 : Int) ^ 2 ≡ (x2 : Int) ^ 2 [MOD p] := by
        have h1 := cong_natMod p (x1 * x1)
        have h2 := cong_natMod p (x2 * x2)
        rw [heq] at h1
        have h3 := cong_trans (cong_symm h1) h2
        simpa [Int.natCast_mul, Int.pow_succ] using h3
      have hbar := (halfBar_eq_iff hp (by omega)).mpr (by
        have hdiff : ((x1 : Int) - (x2 : Int)) * ((x1 : Int) + (x2 : Int)) ≡ 0 [MOD p] := by
          have hfac : ((x1 : Int) - (x2 : Int)) * ((x1 : Int) + (x2 : Int)) = (x1 : Int) ^ 2 - (x2 : Int) ^ 2 := by
            simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.sub_mul, Int.mul_add]
            rw [Int.mul_comm (x2 : Int) (x1 : Int)]; omega
          rw [hfac]; have hsub := cong_sub hc (cong_refl p ((x2 : Int) ^ 2))
          have h0 : (x2 : Int) ^ 2 - (x2 : Int) ^ 2 = 0 := by omega
          rw [h0] at hsub; exact hsub
        rw [cong_zero_iff_dvd] at hdiff
        rcases prime_dvd_mul_int hp hdiff with h1 | h2
        · left; exact h1
        · right; unfold Cong; have h0 : (x1 : Int) - -(x2 : Int) = (x1 : Int) + (x2 : Int) := by omega
          rw [h0]; exact h2)
      rw [halfBar_of_mem_halfRange hx1_m, halfBar_of_mem_halfRange hx2_m] at hbar
      exact hbar
    have hsqs_sub : ∀ s ∈ sqs, s ∈ nzRange p := by
      intro s hs
      rw [List.mem_map] at hs
      rcases hs with ⟨x, hx, rfl⟩
      have hx_b := mem_halfRange.mp (List.mem_filter.mp hx).1
      have hne0 : (x * x) % p ≠ 0 := by
        intro h0
        rcases prime_dvd_mul_nat hp (Nat.dvd_of_mod_eq_zero h0) with h | h <;>
          exact prime_not_dvd_of_lt hx_b.1 (by omega) ((dvd_int_ofNat_iff p x).mpr h)
      have hlt : (x * x) % p < p := Nat.mod_lt _ hp_pos
      exact mem_nzRange.mpr ⟨by omega, by omega⟩
    have hsqs_roots : ∀ s ∈ sqs, (s : Int) ^ d ≡ (g ^ (2 * d * k) % p : Nat) [MOD p] := by
      intro s hs
      rw [List.mem_map] at hs
      rcases hs with ⟨x, hx, rfl⟩
      have hxf := (List.mem_filter.mp hx).2
      have hxeq : x ^ (2 * d) % p = g ^ (2 * d * k) % p := by simpa using hxf
      have h1 := cong_pow (cong_natMod p (x * x)) d
      have h2 : ((x * x : Nat) : Int) ^ d = (x : Int) ^ (2 * d) := by
        rw [Int.natCast_mul, show (x : Int) * (x : Int) = (x : Int) ^ 2 by simp [Int.pow_succ], ← Int.pow_mul]
      rw [h2] at h1
      have h3 : (x : Int) ^ (2 * d) ≡ (g ^ (2 * d * k) % p : Nat) [MOD p] := by
        rw [← Int.natCast_pow, cong_nat_iff hp_pos, Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)]
        exact hxeq
      exact cong_trans h1 h3
    have hle_d : sqs.length ≤ d := by
      apply monic_poly_roots_le hp d (polyXPowSubC d (g ^ (2 * d * k) % p : Nat))
        (polyXPowSubC_length (by omega) _) (polyXPowSubC_getLast _ _) sqs hsqs_nd hsqs_sub
      intro s hs
      rw [polyEvalInt_XPowSubC (by omega)]
      have h1 := cong_sub (hsqs_roots s hs) (cong_refl p (g ^ (2 * d * k) % p : Nat))
      have h0 : ((g ^ (2 * d * k) % p : Nat) : Int) - ((g ^ (2 * d * k) % p : Nat) : Int) = 0 := by omega
      rw [h0] at h1; exact h1
    have hge_d : d ≤ (F (g ^ (2 * d * k) % p)).length := by
      have := sublist_length_le_of_nodup helems_nd helems_mem
      simpa [elems] using this
    have hlen_eq : (F (g ^ (2 * d * k) % p)).length = d := by
      have : sqs.length = (F (g ^ (2 * d * k) % p)).length := by simp [sqs]
      omega
    refine ⟨hlen_eq, ?_⟩
    intro y
    have hsqslen : sqs.length = d := by simp [sqs, hlen_eq]
    have hpoly := poly_prod_linear_cong hp sqs (by omega) hsqs_nd hsqs_sub
      (g ^ (2 * d * k) % p : Nat) (by rw [hsqslen]; exact hsqs_roots) y
    rw [hsqslen] at hpoly
    -- Replace each (y - (x*x % p)) with (y - x^2) mod p
    have hmap_cong : listProdInt ((F (g ^ (2 * d * k) % p)).map (fun x : Nat => y - (x : Int) ^ 2)) ≡
        listProdInt (sqs.map (fun s : Nat => y - (s : Int))) [MOD p] := by
      dsimp [sqs]; rw [List.map_map]
      apply cong_listProdInt
      intro x _
      have h1 := cong_natMod p (x * x)
      rw [Int.natCast_mul, show (x : Int) * (x : Int) = (x : Int) ^ 2 by simp [Int.pow_succ]] at h1
      exact cong_sub (cong_refl p y) (cong_symm h1)
    exact cong_trans hmap_cong hpoly
  -- Partition orderedPairs (halfRange p) into sameFiberPairs and crossPairs
  let crossPairs := (orderedPairs (halfRange p)).filter
    (fun ij => !decide (ij.1 ^ (2 * d) % p = ij.2 ^ (2 * d) % p))
  have hpart_prod := listProdInt_filter_partition (orderedPairs (halfRange p))
    (fun ij => decide (ij.1 ^ (2 * d) % p = ij.2 ^ (2 * d) % p))
    (fun ij => (ij.2 : Int) ^ 2 - (ij.1 : Int) ^ 2)
  -- Express crossPairs product as (-1)^(N16 p) * directed cross product
  let dirVal := fun ij : Nat × Nat =>
    if ij.1 ^ 16 % p < ij.2 ^ 16 % p then (ij.2 : Int) ^ 2 - (ij.1 : Int) ^ 2
    else (ij.1 : Int) ^ 2 - (ij.2 : Int) ^ 2
  have hcross_sign :
      listProdInt (crossPairs.map (fun ij => (ij.2 : Int) ^ 2 - (ij.1 : Int) ^ 2)) =
      (-1 : Int) ^ (N16 p) * listProdInt (crossPairs.map dirVal) := by
    have hmap : crossPairs.map (fun ij => (ij.2 : Int) ^ 2 - (ij.1 : Int) ^ 2) =
        crossPairs.map (fun ij => (if decide (ij.1 ^ 16 % p > ij.2 ^ 16 % p) = true then (-1 : Int) else 1) * dirVal ij) := by
      apply List.map_congr_left
      intro ij hij
      rw [List.mem_filter] at hij
      have hmem := mem_orderedPairs_of_mem hij.1
      have hne2d : ij.1 ^ (2 * d) % p ≠ ij.2 ^ (2 * d) % p := by simpa using hij.2
      have hne16 : ij.1 ^ 16 % p ≠ ij.2 ^ 16 % p := fun h => hne2d ((hfiber_eq _ hmem.1 _ hmem.2).mp h)
      dsimp [dirVal]
      by_cases hgt : ij.1 ^ 16 % p > ij.2 ^ 16 % p
      · have hlt : ¬ (ij.1 ^ 16 % p < ij.2 ^ 16 % p) := by omega
        simp [hgt, hlt]; omega
      · have hlt : ij.1 ^ 16 % p < ij.2 ^ 16 % p := by omega
        simp [hgt, hlt]
    rw [hmap, listProdInt_map_mul, listProdInt_map_neg_one_pow]
    congr 2
    -- Show (crossPairs.filter (fun ij => decide (ij.1^16 % p > ij.2^16 % p))).length = N16 p
    unfold N16
    rw [invCount_eq_filter_orderedPairs]
    congr 1
    dsimp [crossPairs]
    rw [List.filter_filter]
    apply List.filter_congr
    intro ij hij
    have hmem := mem_orderedPairs_of_mem hij
    by_cases hgt : ij.1 ^ 16 % p > ij.2 ^ 16 % p
    · have hne16 : ij.1 ^ 16 % p ≠ ij.2 ^ 16 % p := by omega
      have hne2d : ij.1 ^ (2 * d) % p ≠ ij.2 ^ (2 * d) % p := fun h => hne16 ((hfiber_eq _ hmem.1 _ hmem.2).mpr h)
      simp [hgt, hne2d]
    · simp [hgt]
  -- Now partition crossPairs across orderedPairs W!
  -- For each (w1, w2) ∈ orderedPairs W, pick direction based on 16th-power order
  let fib16Val : Nat → Nat := fun w => match F w with | [] => 0 | x :: _ => x ^ 16 % p
  have hfib16_eq : ∀ w ∈ W, ∀ x ∈ F w, x ^ 16 % p = fib16Val w := by
    intro w _ x hx
    dsimp [fib16Val]
    cases hFw : F w with
    | nil => rw [hFw] at hx; simp at hx
    | cons x0 rest =>
      have hx0_in : x0 ∈ F w := by rw [hFw]; simp
      have hx_f := List.mem_filter.mp hx
      have hx0_f := List.mem_filter.mp hx0_in
      have heq2d : x ^ (2 * d) % p = x0 ^ (2 * d) % p := by
        have h1 : x ^ (2 * d) % p = w := by simpa using hx_f.2
        have h2 : x0 ^ (2 * d) % p = w := by simpa using hx0_f.2
        exact h1.trans h2.symm
      exact (hfiber_eq x hx_f.1 x0 hx0_f.1).mpr heq2d
  let orderedFiberProd := fun (w1 w2 : Nat) =>
    let ab := if fib16Val w1 < fib16Val w2 then (w1, w2) else (w2, w1)
    ((F ab.1).map (fun x => (F ab.2).map (fun y => (min x y, max x y)))).flatten
  let allCross := ((orderedPairs W).map (fun ww => orderedFiberProd ww.1 ww.2)).flatten
  -- Helper: fiber membership characterizes x^(2*d) % p
  have hmem_F_iff : ∀ w x, x ∈ F w ↔ x ∈ halfRange p ∧ x ^ (2 * d) % p = w := by
    intro w x; simp [F]
  -- Helper: for distinct w1, w2 ∈ W, fib16Val w1 ≠ fib16Val w2
  have hfib16_ne : ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → fib16Val w1 ≠ fib16Val w2 := by
    intro w1 hw1 w2 hw2 hne
    have hlen1 := (hF_size_and_prod w1 hw1).1
    have hlen2 := (hF_size_and_prod w2 hw2).1
    cases hF1 : F w1 with
    | nil => rw [hF1] at hlen1; simp at hlen1; omega
    | cons x1 _ =>
      cases hF2 : F w2 with
      | nil => rw [hF2] at hlen2; simp at hlen2; omega
      | cons x2 _ =>
        have hx1 : x1 ∈ F w1 := by rw [hF1]; simp
        have hx2 : x2 ∈ F w2 := by rw [hF2]; simp
        rw [hmem_F_iff] at hx1 hx2
        dsimp [fib16Val]; rw [hF1, hF2]
        intro heq
        have := (hfiber_eq x1 hx1.1 x2 hx2.1).mp heq
        omega
  -- Prove allCross.Perm crossPairs
  have hallCross_perm : allCross.Perm crossPairs := by
    apply perm_of_nodup_mem_iff
    · -- Nodup of allCross
      have hpair_nodup : ∀ w1 w2, w1 ≠ w2 → (orderedFiberProd w1 w2).Nodup := by
        intro w1 w2 hne
        dsimp [orderedFiberProd]
        let a := (if fib16Val w1 < fib16Val w2 then (w1, w2) else (w2, w1)).1
        let b := (if fib16Val w1 < fib16Val w2 then (w1, w2) else (w2, w1)).2
        have hab_ne : a ≠ b := by
          dsimp [a, b]; split
          · exact hne
          · exact hne.symm
        have hgen : ∀ (L1 L2 : List Nat), L1.Nodup → L2.Nodup →
            (∀ x ∈ L1, ∀ y ∈ L2, x ≠ y) →
            (L1.map (fun x => L2.map (fun y => (min x y, max x y)))).flatten.Nodup := by
          intro L1 L2 h1 h2 hdisj
          induction L1 with
          | nil => simp
          | cons x xs ih =>
            rw [List.nodup_cons] at h1
            simp only [List.map_cons, List.flatten_cons, List.nodup_append]
            refine ⟨nodup_map_of_injOn h2 (fun y1 hy1 y2 hy2 heq => by
                have hmin := (Prod.mk.inj heq).1
                have hmax := (Prod.mk.inj heq).2
                omega),
              ih h1.2 (fun z hz y hy => hdisj z (by simp [hz]) y hy), ?_⟩
            intro p1 hp1 p2 hp2 heq
            subst heq
            rw [List.mem_map] at hp1
            rw [List.mem_flatten] at hp2
            rcases hp1 with ⟨y1, hy1, rfl⟩
            rcases hp2 with ⟨M, hM, hpM⟩
            rw [List.mem_map] at hM
            rcases hM with ⟨x2, hx2, rfl⟩
            rw [List.mem_map] at hpM
            rcases hpM with ⟨y2, hy2, heq'⟩
            have hmin := (Prod.mk.inj heq').1
            have hmax := (Prod.mk.inj heq').2
            have hx_ne_x2 : x ≠ x2 := fun h => h1.1 (h ▸ hx2)
            have hx_ne_y2 : x ≠ y2 := hdisj x (by simp) y2 hy2
            omega
        exact hgen (F a) (F b) ((nodup_halfRange p).filter _) ((nodup_halfRange p).filter _)
          (fun x hx y hy heq => by
            subst heq
            rw [hmem_F_iff] at hx hy
            exact hab_ne (hx.2.symm.trans hy.2))
      have hflat : ∀ (Ps : List (Nat × Nat)), Ps.Nodup →
          (∀ ww ∈ Ps, ww ∈ orderedPairs W) →
          (Ps.map (fun ww => orderedFiberProd ww.1 ww.2)).flatten.Nodup := by
        intro Ps hPs_nd hPs_sub
        induction Ps with
        | nil => simp
        | cons ww rest ih =>
          rw [List.nodup_cons] at hPs_nd
          simp only [List.map_cons, List.flatten_cons, List.nodup_append]
          have hww_in := hPs_sub ww (by simp)
          have hww_ne : ww.1 ≠ ww.2 := by
            -- Since W.Nodup, orderedPairs W has no diagonal pairs
            have hgen_ne : ∀ (L : List Nat), L.Nodup → ∀ ab ∈ orderedPairs L, ab.1 ≠ ab.2 := by
              intro L hL ab hab
              induction L with
              | nil => simp [orderedPairs] at hab
              | cons u us ihL =>
                rw [List.nodup_cons] at hL
                rw [mem_orderedPairs_cons] at hab
                rcases hab with ⟨h1, h2⟩ | h
                · intro heq; rw [← heq, h1] at h2; exact hL.1 h2
                · exact ihL hL.2 h
            exact hgen_ne W hW_nd ww hww_in
          refine ⟨hpair_nodup ww.1 ww.2 hww_ne, ih hPs_nd.2 (fun z hz => hPs_sub z (by simp [hz])), ?_⟩
          intro ij hij1 ij' hij2 heq
          subst heq
          rw [List.mem_flatten] at hij2
          rcases hij2 with ⟨M, hM, hijM⟩
          rw [List.mem_map] at hM
          rcases hM with ⟨ww', hww', rfl⟩
          -- Extract fibers of ij.1 and ij.2 from hij1 and hijM
          have hfib_of : ∀ (u v : Nat), ij ∈ orderedFiberProd u v →
              (ij.1 ^ (2 * d) % p = u ∧ ij.2 ^ (2 * d) % p = v) ∨
              (ij.1 ^ (2 * d) % p = v ∧ ij.2 ^ (2 * d) % p = u) := by
            intro u v hij
            dsimp [orderedFiberProd] at hij
            rw [List.mem_flatten] at hij
            rcases hij with ⟨M1, hM1, hijM1⟩
            rw [List.mem_map] at hM1
            rcases hM1 with ⟨x, hx, rfl⟩
            rw [List.mem_map] at hijM1
            rcases hijM1 with ⟨y, hy, hij_eq⟩
            rw [hmem_F_iff] at hx hy
            rw [← hij_eq]
            by_cases hxy : x ≤ y
            · rw [Nat.min_eq_left hxy, Nat.max_eq_right hxy]
              split at hx <;> split at hy <;> simp_all
            · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
              split at hx <;> split at hy <;> simp_all
          have h1 := hfib_of ww.1 ww.2 hij1
          have h2 := hfib_of ww'.1 ww'.2 hijM
          -- Since both ww and ww' are in orderedPairs W (which is Nodup), {ww.1, ww.2} = {ww'.1, ww'.2} → ww = ww'
          have hord_antisym : ∀ (L : List Nat), L.Nodup → ∀ a b, (a, b) ∈ orderedPairs L → (b, a) ∉ orderedPairs L := by
            intro L hL a b hab hba
            induction L with
            | nil => simp [orderedPairs] at hab
            | cons u us ihL =>
              rw [List.nodup_cons] at hL
              rw [mem_orderedPairs_cons] at hab hba
              rcases hab with ⟨h1, h2⟩ | hab'
              · rcases hba with ⟨h3, h4⟩ | hba'
                · dsimp only at h1 h3; rw [h1, h3] at h2; exact hL.1 h2
                · dsimp only at h1; subst h1; exact hL.1 (mem_orderedPairs_of_mem hba').2
              · rcases hba with ⟨h3, h4⟩ | hba'
                · dsimp only at h3; subst h3; exact hL.1 (mem_orderedPairs_of_mem hab').2
                · exact ihL hL.2 hab' hba'
          have hww'_in := hPs_sub ww' (by simp [hww'])
          rcases h1 with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases h2 with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
          · have : ww = ww' := by cases ww; cases ww'; simp_all
            subst this; exact hPs_nd.1 hww'
          · have heq1 : ww'.1 = ww.2 := hb2.symm.trans ha2
            have heq2 : ww'.2 = ww.1 := hb1.symm.trans ha1
            have hmem' : (ww.2, ww.1) ∈ orderedPairs W := by
              have : (ww.2, ww.1) = ww' := by cases ww'; simp_all
              rw [this]; exact hww'_in
            exact hord_antisym W hW_nd ww.1 ww.2 hww_in hmem'
          · have heq1 : ww'.1 = ww.2 := hb1.symm.trans ha1
            have heq2 : ww'.2 = ww.1 := hb2.symm.trans ha2
            have hmem' : (ww.2, ww.1) ∈ orderedPairs W := by
              have : (ww.2, ww.1) = ww' := by cases ww'; simp_all
              rw [this]; exact hww'_in
            exact hord_antisym W hW_nd ww.1 ww.2 hww_in hmem'
          · have : ww = ww' := by cases ww; cases ww'; simp_all
            subst this; exact hPs_nd.1 hww'
      exact hflat (orderedPairs W) (nodup_orderedPairs hW_nd) (fun _ h => h)
    · exact (nodup_orderedPairs (nodup_halfRange p)).filter _
    · -- Membership equivalence
      intro ij
      constructor
      · intro hij
        dsimp [allCross] at hij
        rw [List.mem_flatten] at hij
        rcases hij with ⟨M, hM, hijM⟩
        rw [List.mem_map] at hM
        rcases hM with ⟨ww, hww, rfl⟩
        have hww_ne : ww.1 ≠ ww.2 := by
          have hgen_ne : ∀ (L : List Nat), L.Nodup → ∀ ab ∈ orderedPairs L, ab.1 ≠ ab.2 := by
            intro L hL ab hab
            induction L with
            | nil => simp [orderedPairs] at hab
            | cons u us ihL =>
              rw [List.nodup_cons] at hL; rw [mem_orderedPairs_cons] at hab
              rcases hab with ⟨h1, h2⟩ | h
              · intro heq; rw [← heq, h1] at h2; exact hL.1 h2
              · exact ihL hL.2 h
          exact hgen_ne W hW_nd ww hww
        dsimp [orderedFiberProd] at hijM
        rw [List.mem_flatten] at hijM
        rcases hijM with ⟨M1, hM1, hijM1⟩
        rw [List.mem_map] at hM1
        rcases hM1 with ⟨x, hx, rfl⟩
        rw [List.mem_map] at hijM1
        rcases hijM1 with ⟨y, hy, rfl⟩
        rw [hmem_F_iff] at hx hy
        have hx_b := mem_halfRange.mp hx.1
        have hy_b := mem_halfRange.mp hy.1
        have hne_fib : x ^ (2 * d) % p ≠ y ^ (2 * d) % p := by
          rw [hx.2, hy.2]
          split
          · exact hww_ne
          · exact hww_ne.symm
        have hne_xy : x ≠ y := fun h => hne_fib (by rw [h])
        dsimp [crossPairs]
        rw [List.mem_filter, mem_orderedPairs_halfRange]
        by_cases hlt : x < y
        · rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
          exact ⟨⟨hx_b.1, hlt, hy_b.2⟩, by simp [hne_fib]⟩
        · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
          exact ⟨⟨hy_b.1, by omega, hx_b.2⟩, by simp [hne_fib.symm]⟩
      · intro hij
        rcases ij with ⟨i, j⟩
        dsimp [crossPairs] at hij
        rw [List.mem_filter, mem_orderedPairs_halfRange] at hij
        rcases hij with ⟨⟨hi1, hij_lt, hj2⟩, hne_b⟩
        have hne_fib : i ^ (2 * d) % p ≠ j ^ (2 * d) % p := by simpa using hne_b
        have hi_m : i ∈ halfRange p := mem_halfRange.mpr ⟨hi1, by omega⟩
        have hj_m : j ∈ halfRange p := mem_halfRange.mpr ⟨by omega, hj2⟩
        let wi := i ^ (2 * d) % p
        let wj := j ^ (2 * d) % p
        have hwi : wi ∈ W := hmem_W i hi_m
        have hwj : wj ∈ W := hmem_W j hj_m
        -- Either (wi, wj) ∈ orderedPairs W or (wj, wi) ∈ orderedPairs W
        have hor : (wi, wj) ∈ orderedPairs W ∨ (wj, wi) ∈ orderedPairs W := by
          have hgen : ∀ (L : List Nat), wi ∈ L → wj ∈ L → wi ≠ wj →
              (wi, wj) ∈ orderedPairs L ∨ (wj, wi) ∈ orderedPairs L := by
            intro L h1 h2 hne
            induction L with
            | nil => simp at h1
            | cons u us ih =>
              rcases List.mem_cons.mp h1 with h1e | h1' <;> rcases List.mem_cons.mp h2 with h2e | h2'
              · exact absurd (h1e.trans h2e.symm) hne
              · left; rw [mem_orderedPairs_cons]; exact Or.inl ⟨h1e, h2'⟩
              · right; rw [mem_orderedPairs_cons]; exact Or.inl ⟨h2e, h1'⟩
              · rcases ih h1' h2' with h | h
                · left; rw [mem_orderedPairs_cons]; exact Or.inr h
                · right; rw [mem_orderedPairs_cons]; exact Or.inr h
          exact hgen W hwi hwj hne_fib
        have hmem_of : ∀ (w1 w2 : Nat), (w1, w2) ∈ orderedPairs W →
            (w1 = wi ∧ w2 = wj ∨ w1 = wj ∧ w2 = wi) → (i, j) ∈ allCross := by
          intro w1 w2 hww hcases
          dsimp [allCross]; rw [List.mem_flatten]
          refine ⟨orderedFiberProd w1 w2, List.mem_map.mpr ⟨(w1, w2), hww, rfl⟩, ?_⟩
          dsimp [orderedFiberProd]; rw [List.mem_flatten]
          have hi_F : i ∈ F wi := (hmem_F_iff wi i).mpr ⟨hi_m, rfl⟩
          have hj_F : j ∈ F wj := (hmem_F_iff wj j).mpr ⟨hj_m, rfl⟩
          by_cases hlt16 : fib16Val w1 < fib16Val w2
          · simp only [hlt16, ↓reduceIte]
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine ⟨(F wj).map (fun y => (min i y, max i y)), List.mem_map.mpr ⟨i, hi_F, rfl⟩, ?_⟩
              rw [List.mem_map]; refine ⟨j, hj_F, ?_⟩
              rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
            · refine ⟨(F wi).map (fun y => (min j y, max j y)), List.mem_map.mpr ⟨j, hj_F, rfl⟩, ?_⟩
              rw [List.mem_map]; refine ⟨i, hi_F, ?_⟩
              rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
          · simp only [hlt16, ↓reduceIte]
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine ⟨(F wi).map (fun y => (min j y, max j y)), List.mem_map.mpr ⟨j, hj_F, rfl⟩, ?_⟩
              rw [List.mem_map]; refine ⟨i, hi_F, ?_⟩
              rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
            · refine ⟨(F wj).map (fun y => (min i y, max i y)), List.mem_map.mpr ⟨i, hi_F, rfl⟩, ?_⟩
              rw [List.mem_map]; refine ⟨j, hj_F, ?_⟩
              rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
        rcases hor with h | h
        · exact hmem_of wi wj h (Or.inl ⟨rfl, rfl⟩)
        · exact hmem_of wj wi h (Or.inr ⟨rfl, rfl⟩)
  -- Evaluate listProdInt (allCross.map dirVal) ≡ ∏_{(w1, w2) ∈ orderedPairs W} (w2 - w1)^d [MOD p]!
  have hdir_prod :
      listProdInt (crossPairs.map dirVal) ≡
      listProdInt ((orderedPairs W).map (fun ww => ((ww.2 : Int) - (ww.1 : Int)) ^ d)) [MOD p] := by
    rw [← listProdInt_perm (hallCross_perm.map dirVal)]
    have hflat_prod : ∀ (Ps : List (Nat × Nat)), (∀ ww ∈ Ps, ww ∈ orderedPairs W) →
        listProdInt ((Ps.map (fun ww => orderedFiberProd ww.1 ww.2)).flatten.map dirVal) ≡
        listProdInt (Ps.map (fun ww => ((ww.2 : Int) - (ww.1 : Int)) ^ d)) [MOD p] := by
      intro Ps hPs
      induction Ps with
      | nil => simp; exact cong_refl p 1
      | cons ww rest ih =>
        simp only [List.map_cons, List.flatten_cons, List.map_append, listProdInt_append, listProdInt_cons]
        have hww_in := hPs ww (by simp)
        have hww_mem := mem_orderedPairs_of_mem hww_in
        have hww_ne : ww.1 ≠ ww.2 := by
          have hgen_ne : ∀ (L : List Nat), L.Nodup → ∀ ab ∈ orderedPairs L, ab.1 ≠ ab.2 := by
            intro L hL ab hab
            induction L with
            | nil => simp [orderedPairs] at hab
            | cons u us ihL =>
              rw [List.nodup_cons] at hL; rw [mem_orderedPairs_cons] at hab
              rcases hab with ⟨h1, h2⟩ | h
              · intro heq; rw [← heq, h1] at h2; exact hL.1 h2
              · exact ihL hL.2 h
          exact hgen_ne W hW_nd ww hww_in
        have hhead : listProdInt ((orderedFiberProd ww.1 ww.2).map dirVal) ≡
            ((ww.2 : Int) - (ww.1 : Int)) ^ d [MOD p] := by
          let a := (if fib16Val ww.1 < fib16Val ww.2 then (ww.1, ww.2) else (ww.2, ww.1)).1
          let b := (if fib16Val ww.1 < fib16Val ww.2 then (ww.1, ww.2) else (ww.2, ww.1)).2
          have haW : a ∈ W := by
            dsimp [a]; split
            · exact hww_mem.1
            · exact hww_mem.2
          have hbW : b ∈ W := by
            dsimp [b]; split
            · exact hww_mem.2
            · exact hww_mem.1
          have hab_lt : fib16Val a < fib16Val b := by
            have hne16 := hfib16_ne ww.1 hww_mem.1 ww.2 hww_mem.2 hww_ne
            dsimp [a, b]; split
            · rename_i hlt; exact hlt
            · rename_i hge; dsimp only; omega
          -- For every x ∈ F a and y ∈ F b, dirVal (min x y, max x y) = y^2 - x^2
          have hdir_xy : ∀ x ∈ F a, ∀ y ∈ F b,
              dirVal (min x y, max x y) = (y : Int) ^ 2 - (x : Int) ^ 2 := by
            intro x hx y hy
            have hx16 := hfib16_eq a haW x hx
            have hy16 := hfib16_eq b hbW y hy
            dsimp [dirVal]
            by_cases hxy : x ≤ y
            · rw [Nat.min_eq_left hxy, Nat.max_eq_right hxy, hx16, hy16]
              simp only [hab_lt, ↓reduceIte]
            · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega), hx16, hy16]
              have hnot : ¬ (fib16Val b < fib16Val a) := by omega
              simp only [hnot, ↓reduceIte]
          -- Compute ∏_{x ∈ F a} ∏_{y ∈ F b} (y^2 - x^2) ≡ (b - a)^d [MOD p]
          have hdouble : listProdInt ((orderedFiberProd ww.1 ww.2).map dirVal) ≡
              ((b : Int) - (a : Int)) ^ d [MOD p] := by
            change listProdInt (((F a).map (fun x => (F b).map (fun y => (min x y, max x y)))).flatten.map dirVal) ≡ _ [MOD p]
            have hfl : ∀ (L1 : List Nat), (∀ x ∈ L1, x ∈ F a) →
                listProdInt ((L1.map (fun x => (F b).map (fun y => (min x y, max x y)))).flatten.map dirVal) =
                listProdInt (L1.map (fun x : Nat => listProdInt ((F b).map (fun y : Nat => (y : Int) ^ 2 - (x : Int) ^ 2)))) := by
              intro L1 hL1
              induction L1 with
              | nil => simp
              | cons x xs ihL =>
                simp only [List.map_cons, List.flatten_cons, List.map_append, listProdInt_append, listProdInt_cons]
                rw [ihL (fun z hz => hL1 z (by simp [hz])), List.map_map]
                congr 2
                apply List.map_congr_left
                intro y hy; exact hdir_xy x (hL1 x (by simp)) y hy
            rw [hfl (F a) (fun _ h => h)]
            -- Swap order: ∏_{x ∈ F a} ∏_{y ∈ F b} (y^2 - x^2) = ∏_{y ∈ F b} ∏_{x ∈ F a} (y^2 - x^2)
            have hswap : ∀ (L1 L2 : List Nat) (f : Nat → Nat → Int),
                listProdInt (L1.map (fun x => listProdInt (L2.map (fun y => f x y)))) =
                listProdInt (L2.map (fun y => listProdInt (L1.map (fun x => f x y)))) := by
              intro L1 L2 f
              induction L1 with
              | nil =>
                simp only [List.map_nil, listProdInt_nil]
                have : L2.map (fun _ => (1 : Int)) = L2.map (fun _ => (1 : Int)) := rfl
                rw [listProdInt_map_const, Int.one_pow]
              | cons x xs ihL =>
                simp only [List.map_cons, listProdInt_cons, ihL, ← listProdInt_map_mul]
            rw [hswap (F a) (F b) (fun x y => (y : Int) ^ 2 - (x : Int) ^ 2)]
            have hinner : ∀ y ∈ F b,
                listProdInt ((F a).map (fun x : Nat => (y : Int) ^ 2 - (x : Int) ^ 2)) ≡ (b : Int) - (a : Int) [MOD p] := by
              intro y hy
              have h1 := (hF_size_and_prod a haW).2 ((y : Int) ^ 2)
              have hy_f := (hmem_F_iff b y).mp hy
              have hy2d : ((y : Int) ^ 2) ^ d ≡ (b : Int) [MOD p] := by
                rw [← Int.pow_mul, ← Int.natCast_pow, cong_nat_iff hp_pos, hy_f.2]
                exact (Nat.mod_eq_of_lt (by have := mem_nzRange.mp (hW_sub b hbW); omega)).symm
              exact cong_trans h1 (cong_sub hy2d (cong_refl p (a : Int)))
            have h2 := cong_listProdInt (F b) _ (fun _ => (b : Int) - (a : Int)) hinner
            rw [listProdInt_map_const, (hF_size_and_prod b hbW).1] at h2
            exact h2
          -- Since d is even, (b - a)^d = (ww.2 - ww.1)^d!
          have heven_pow : ((b : Int) - (a : Int)) ^ d = ((ww.2 : Int) - (ww.1 : Int)) ^ d := by
            dsimp [a, b]; split
            · rfl
            · have hneg : ((ww.1 : Int) - (ww.2 : Int)) = (-1 : Int) * ((ww.2 : Int) - (ww.1 : Int)) := by omega
              rw [hneg, Int.mul_pow, show d = 2 * (d / 2) by omega, neg_one_pow_two_mul, Int.one_mul]
          rw [heven_pow] at hdouble
          exact hdouble
        exact cong_mul hhead (ih (fun z hz => hPs z (by simp [hz])))
    exact hflat_prod (orderedPairs W) (fun _ h => h)
  -- Evaluate ∏_{(w1, w2) ∈ orderedPairs W} (w2 - w1)^d ≡ (-1)^((d/2)*(t*(t+1)/2 - 1)) * t^((p-1)/4) [MOD p]
  have hdisc_d :
      listProdInt ((orderedPairs W).map (fun ww => ((ww.2 : Int) - (ww.1 : Int)) ^ d)) ≡
      (-1 : Int) ^ ((d / 2) * (t * (t + 1) / 2 - 1)) * (t : Int) ^ ((p - 1) / 4) [MOD p] := by
    have hpow_d : listProdInt ((orderedPairs W).map (fun ww => ((ww.2 : Int) - (ww.1 : Int)) ^ d)) =
        (listProdInt ((orderedPairs W).map (fun ww => ((ww.2 : Int) - (ww.1 : Int)) ^ 2))) ^ (d / 2) := by
      have hgen : ∀ (L : List (Nat × Nat)),
          listProdInt (L.map (fun ww => ((ww.2 : Int) - (ww.1 : Int)) ^ d)) =
          (listProdInt (L.map (fun ww => ((ww.2 : Int) - (ww.1 : Int)) ^ 2))) ^ (d / 2) := by
        intro L
        induction L with
        | nil => simp [Int.one_pow]
        | cons u us ih =>
          simp only [List.map_cons, listProdInt_cons, Int.mul_pow, ← ih]
          congr 1
          rw [← Int.pow_mul, show 2 * (d / 2) = d by omega]
      exact hgen (orderedPairs W)
    rw [hpow_d]
    have hdisc := disc_roots_of_unity hp W (by omega) hW_nd hW_sub hW_roots
    rw [hW_len] at hdisc
    have hpow := cong_pow hdisc (d / 2)
    rw [Int.mul_pow, ← Int.pow_mul, ← Int.pow_mul] at hpow
    have h1 : (t * (t + 1) / 2 - 1) * (d / 2) = (d / 2) * (t * (t + 1) / 2 - 1) := Nat.mul_comm _ _
    have h2 : t * (d / 2) = (p - 1) / 4 := by
      have : 2 * (t * (d / 2)) = m := by
        rw [Nat.mul_comm t (d / 2), ← Nat.mul_assoc, show 2 * (d / 2) = d by omega, hdt]
      omega
    rw [h1, h2] at hpow
    exact hpow
  -- Substitute t ≡ -(2*d)^(-1) [MOD p], i.e. (2*d) * t ≡ -1 [MOD p]!
  have h2dt_cong : ((2 * d : Nat) : Int) * (t : Int) ≡ -1 [MOD p] := by
    have : (2 * d) * t = p - 1 := h2dt
    have hcast : ((2 * d : Nat) : Int) * (t : Int) = ((p - 1 : Nat) : Int) := by
      rw [← Int.natCast_mul, this]
    rw [hcast]; exact ⟨1, by omega⟩
  -- Assemble full congruence: B ≡ (-1)^(N16 p) * C(d) * cross
  have hB := full_diff_sq_prod_mod4_eq1 hp hp4
  have hC := intra_fiber_prod_mod4_eq1 hp hp4 hd2 hdeven hd_dvd
  have hcross_cong : listProdInt (crossPairs.map (fun ij => (ij.2 : Int) ^ 2 - (ij.1 : Int) ^ 2)) ≡
      (-1 : Int) ^ (N16 p) * ((-1 : Int) ^ ((d / 2) * (t * (t + 1) / 2 - 1)) * (t : Int) ^ ((p - 1) / 4)) [MOD p] := by
    rw [hcross_sign]
    exact cong_mul (cong_refl p _) (cong_trans hdir_prod hdisc_d)
  have htotal : -(fact m : Int) ≡
      ((-1 : Int) ^ (d / 2 - 1 + (p - 1) / 4) * (fact m : Int)) *
      ((-1 : Int) ^ (N16 p) * ((-1 : Int) ^ ((d / 2) * (t * (t + 1) / 2 - 1)) * (t : Int) ^ ((p - 1) / 4))) [MOD p] := by
    have h1 := cong_mul hC hcross_cong
    unfold sameFiberPairs at h1
    dsimp [crossPairs] at h1
    rw [← hpart_prod] at h1
    exact cong_trans (cong_symm hB) h1
  -- Multiply both sides by (2*d)^((p-1)/4) and cancel (fact m)
  have hmul2d := cong_mul htotal (cong_refl p (((2 * d : Nat) : Int) ^ ((p - 1) / 4)))
  have h2dt_pow : (t : Int) ^ ((p - 1) / 4) * ((2 * d : Nat) : Int) ^ ((p - 1) / 4) ≡ (-1 : Int) ^ ((p - 1) / 4) [MOD p] := by
    rw [← Int.mul_pow, Int.mul_comm]
    exact cong_pow h2dt_cong ((p - 1) / 4)
  -- Rearrange RHS to group (t * 2d)^((p-1)/4) and (fact m)
  let s1 := d / 2 - 1 + (p - 1) / 4
  let s2 := (d / 2) * (t * (t + 1) / 2 - 1)
  have hrhs_rearr :
      ((-1 : Int) ^ s1 * (fact m : Int)) * ((-1 : Int) ^ (N16 p) * ((-1 : Int) ^ s2 * (t : Int) ^ ((p - 1) / 4))) *
      ((2 * d : Nat) : Int) ^ ((p - 1) / 4) =
      ((-1 : Int) ^ (s1 + s2 + N16 p) * ((t : Int) ^ ((p - 1) / 4) * ((2 * d : Nat) : Int) ^ ((p - 1) / 4))) * (fact m : Int) := by
    have hpow_rhs : (-1 : Int) ^ (s1 + s2 + N16 p) = (-1 : Int) ^ s1 * (-1 : Int) ^ s2 * (-1 : Int) ^ (N16 p) := by
      rw [Int.pow_add, Int.pow_add]
    rw [hpow_rhs]
    let a1 := (-1 : Int) ^ s1
    let a2 := (-1 : Int) ^ s2
    let a3 := (-1 : Int) ^ (N16 p)
    let mf := (fact m : Int)
    let tp := (t : Int) ^ ((p - 1) / 4)
    let dp := ((2 * d : Nat) : Int) ^ ((p - 1) / 4)
    change (a1 * mf) * (a3 * (a2 * tp)) * dp = (a1 * a2 * a3 * (tp * dp)) * mf
    calc (a1 * mf) * (a3 * (a2 * tp)) * dp
        = ((a1 * mf) * ((a3 * a2) * tp)) * dp := by rw [Int.mul_assoc a3 a2 tp]
      _ = (a1 * (mf * ((a2 * a3) * tp))) * dp := by rw [Int.mul_comm a3 a2, Int.mul_assoc a1 mf]
      _ = (a1 * ((a2 * a3) * (tp * mf))) * dp := by rw [Int.mul_comm mf ((a2 * a3) * tp), Int.mul_assoc (a2 * a3) tp mf]
      _ = ((a1 * a2 * a3) * (tp * mf)) * dp := by rw [← Int.mul_assoc a1 (a2 * a3), ← Int.mul_assoc a1 a2 a3]
      _ = (a1 * a2 * a3) * ((tp * mf) * dp) := by rw [Int.mul_assoc]
      _ = (a1 * a2 * a3) * ((tp * dp) * mf) := by rw [Int.mul_assoc tp mf dp, Int.mul_comm mf dp, ← Int.mul_assoc tp dp mf]
      _ = (a1 * a2 * a3 * (tp * dp)) * mf := by rw [← Int.mul_assoc]
  rw [hrhs_rearr] at hmul2d
  have hstep := cong_trans hmul2d
    (cong_mul (cong_mul (cong_refl p ((-1 : Int) ^ (s1 + s2 + N16 p))) h2dt_pow) (cong_refl p (fact m : Int)))
  have hlhs_rearr : -(fact m : Int) * ((2 * d : Nat) : Int) ^ ((p - 1) / 4) =
      (-((2 * d : Nat) : Int) ^ ((p - 1) / 4)) * (fact m : Int) := by
    rw [Int.neg_mul, Int.neg_mul, Int.mul_comm]
  rw [hlhs_rearr] at hstep
  have hcancel := cong_cancel_right hp (prime_not_dvd_fact hp (by omega)) hstep
  rw [← Int.pow_add] at hcancel
  -- Simplify exponent s1 + s2 + N16 p + (p - 1) / 4
  -- Notice: (d/2 - 1) + (d/2)*(t*(t+1)/2 - 1) = (d/2)*(t*(t+1)/2) - 1!
  have ht_tri_ge1 : t * (t + 1) / 2 ≥ 1 := by
    have : t * (t + 1) ≥ 2 := by
      have : t + 1 ≥ 2 := by omega
      have h1 : t * (t + 1) ≥ 1 * 2 := Nat.mul_le_mul ht1 this
      omega
    omega
  have hexp_simpl : s1 + s2 + N16 p + (p - 1) / 4 =
      2 * ((p - 1) / 4) + ((d / 2) * (t * (t + 1) / 2) + N16 p) - 1 := by
    dsimp [s1, s2]
    have hdist : (d / 2) * (t * (t + 1) / 2 - 1) + (d / 2) = (d / 2) * (t * (t + 1) / 2) := by
      have := Nat.mul_sub (d / 2) (t * (t + 1) / 2) 1
      rw [Nat.mul_one] at this
      have hle : d / 2 ≤ (d / 2) * (t * (t + 1) / 2) := Nat.le_mul_of_pos_right _ ht_tri_ge1
      omega
    omega
  -- Multiply both sides by -1 (i.e. negate) and isolate (-1)^(N16 p)
  have hneg_cancel := cong_neg hcancel
  rw [Int.neg_neg] at hneg_cancel
  have hneg_pow : -((-1 : Int) ^ (s1 + s2 + N16 p + (p - 1) / 4)) =
      (-1 : Int) ^ ((d / 2) * (t * (t + 1) / 2) + N16 p) := by
    have hplus : -((-1 : Int) ^ (s1 + s2 + N16 p + (p - 1) / 4)) =
        (-1 : Int) ^ (s1 + s2 + N16 p + (p - 1) / 4 + 1) := by
      rw [Int.pow_succ]; omega
    rw [hplus]
    have hadd1 : s1 + s2 + N16 p + (p - 1) / 4 + 1 =
        2 * ((p - 1) / 4) + ((d / 2) * (t * (t + 1) / 2) + N16 p) := by
      have : (d / 2) * (t * (t + 1) / 2) ≥ 1 := Nat.mul_pos (by omega) ht_tri_ge1
      omega
    rw [hadd1, Int.pow_add, neg_one_pow_two_mul, Int.one_mul]
  rw [hneg_pow, Int.pow_add] at hneg_cancel
  -- Multiply both sides by (-1)^((d/2)*(t*(t+1)/2))
  have hfinal := cong_mul (cong_refl p ((-1 : Int) ^ ((d / 2) * (t * (t + 1) / 2)))) (cong_symm hneg_cancel)
  have hsq_sign : (-1 : Int) ^ ((d / 2) * (t * (t + 1) / 2)) * (-1 : Int) ^ ((d / 2) * (t * (t + 1) / 2)) = 1 := by
    rw [← Int.pow_add, show (d / 2) * (t * (t + 1) / 2) + (d / 2) * (t * (t + 1) / 2) =
      2 * ((d / 2) * (t * (t + 1) / 2)) by omega, neg_one_pow_two_mul]
  rw [← Int.mul_assoc, hsq_sign, Int.one_mul] at hfinal
  exact hfinal

/-! ### Section 3: The 5-Line Williams–Currie Lemma (`p ≡ 1 (mod 8)`) -/

/-- For every prime `p ≡ 1 (mod 8)`,
    `2^((p - 1) / 4) ≡ (-1)^(legPosCount p) [MOD p]`. -/
theorem two_pow_quarter_mod8_eq1 {p : Nat} (hp : IsPrime p) (hp8 : p % 8 = 1) :
    (2 : Int) ^ ((p - 1) / 4) ≡ (-1 : Int) ^ (legPosCount p) [MOD p] := by
  have hp_pos : p > 0 := by have := hp.1; omega
  have hodd : p % 2 = 1 := by omega
  have h2nd : ¬ (p ∣ 2) := by
    have hp9 : p ≥ 9 := by have := hp.1; omega
    intro hd; exact prime_not_dvd_of_lt (by omega) (by omega) ((dvd_int_ofNat_iff p 2).mpr hd)
  let Q := (halfRange p).filter (isQRBool p)
  have hQ_nd : Q.Nodup := (nodup_halfRange p).filter _
  -- Step 1: |Q| = (p - 1) / 4 (since -1 is QR, x ∈ halfRange is QR iff p - x is QR)
  have hQR_neg : ∀ x, 1 ≤ x → x < p → (IsQR p x ↔ IsQR p (p - x)) := by
    have hneg1_qr : IsQR p (p - 1) := by
      have hsq := half_fact_sq_mod4_eq1 hp (by omega)
      have hpm1_lt : p - 1 < p := by omega
      have hpm1_ne0 : p - 1 ≠ 0 := by have := hp.1; omega
      refine ⟨by rw [Nat.mod_eq_of_lt hpm1_lt]; exact hpm1_ne0, (fact ((p - 1) / 2)) % p, Nat.mod_lt _ hp_pos, ?_⟩
      have h1 := cong_pow (cong_natMod p (fact ((p - 1) / 2))) 2
      have h2 := cong_trans h1 hsq
      have h3 : (-1 : Int) ≡ ((p - 1 : Nat) : Int) [MOD p] := ⟨-1, by omega⟩
      have h4 := cong_trans h2 h3
      have hcast : ((fact ((p - 1) / 2) % p : Nat) : Int) ^ 2 =
          (((fact ((p - 1) / 2) % p) * (fact ((p - 1) / 2) % p) : Nat) : Int) := by
        rw [Int.natCast_mul]; simp [Int.pow_succ]
      rw [hcast, cong_nat_iff hp_pos] at h4
      exact h4
    intro x hx1 hx2
    have hmul_qr : ∀ u v, 1 ≤ u → u < p → 1 ≤ v → v < p → IsQR p u → IsQR p v → IsQR p ((u * v) % p) := by
      intro u v hu1 hu2 hv1 hv2 ⟨_, a, _, ha⟩ ⟨_, b, _, hb⟩
      have hne0 : (u * v) % p ≠ 0 := by
        intro h0
        rcases prime_dvd_mul_nat hp (Nat.dvd_of_mod_eq_zero h0) with h | h
        · exact prime_not_dvd_of_lt hu1 hu2 ((dvd_int_ofNat_iff p u).mpr h)
        · exact prime_not_dvd_of_lt hv1 hv2 ((dvd_int_ofNat_iff p v).mpr h)
      refine ⟨by rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)]; exact hne0, (a * b) % p, Nat.mod_lt _ hp_pos, ?_⟩
      have ha' : ((a * a : Nat) : Int) ≡ (u : Int) [MOD p] := (cong_nat_iff hp_pos _ _).mpr ha
      have hb' : ((b * b : Nat) : Int) ≡ (v : Int) [MOD p] := (cong_nat_iff hp_pos _ _).mpr hb
      have hab : (((a * b) % p * ((a * b) % p) : Nat) : Int) ≡ ((u * v) % p : Nat) [MOD p] := by
        have h1 := cong_mul (cong_natMod p (a * b)) (cong_natMod p (a * b))
        have hre : ((a * b : Nat) : Int) * ((a * b : Nat) : Int) = ((a * a : Nat) : Int) * ((b * b : Nat) : Int) := by
          simp only [Int.natCast_mul]
          rw [Int.mul_assoc (a : Int) (b : Int), Int.mul_left_comm (b : Int) (a : Int), ← Int.mul_assoc]
        rw [hre] at h1
        have h2 := cong_trans h1 (cong_mul ha' hb')
        rw [← Int.natCast_mul] at h2
        exact cong_trans h2 (cong_symm (cong_natMod p (u * v)))
      rw [cong_nat_iff hp_pos] at hab
      exact hab
    have hpx_eq : ((p - 1) * x) % p = p - x := by
      have hc : (((p - 1) * x : Nat) : Int) ≡ ((p - x : Nat) : Int) [MOD p] := ⟨x - 1, by
        have h1 : ((p - 1) * x : Nat) + x = p * x := by
          rw [Nat.sub_mul, Nat.one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left x (by omega))
        have h2 : (p : Int) * ((x : Int) - 1) = (p : Int) * (x : Int) - (p : Int) := by
          rw [Int.mul_sub, Int.mul_one]
        omega⟩
      have hpx_lt : p - x < p := by omega
      rw [cong_nat_iff hp_pos, Nat.mod_eq_of_lt hpx_lt] at hc
      exact hc
    constructor
    · intro hx; rw [← hpx_eq]; exact hmul_qr (p - 1) x (by omega) (by omega) hx1 hx2 hneg1_qr hx
    · intro hpx
      have h := hmul_qr (p - 1) (p - x) (by omega) (by omega) (by omega) (by omega) hneg1_qr hpx
      have hback : ((p - 1) * (p - x)) % p = x := by
        have hc : (((p - 1) * (p - x) : Nat) : Int) ≡ (x : Int) [MOD p] := ⟨((p - x : Nat) : Int) - 1, by
          have h1 : (p - 1) * (p - x) + (p - x) = p * (p - x) := by
            rw [Nat.sub_mul, Nat.one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))
          have h2 : (p : Int) * (((p - x : Nat) : Int) - 1) = (p : Int) * ((p - x : Nat) : Int) - (p : Int) := by
            rw [Int.mul_sub, Int.mul_one]
          omega⟩
        rw [cong_nat_iff hp_pos, Nat.mod_eq_of_lt hx2] at hc
        exact hc
      rw [hback] at h; exact h
  -- Total QRs in nzRange p is (p - 1) / 2 (bijection with halfRange p via x ↦ x^2 % p)
  have hQR_total : ((nzRange p).filter (isQRBool p)).length = (p - 1) / 2 := by
    let sqs := (halfRange p).map (fun x => (x * x) % p)
    have hsqs_nd : sqs.Nodup := by
      apply nodup_map_of_injOn (nodup_halfRange p)
      intro x1 hx1 x2 hx2 heq
      have hc : (x1 : Int) ^ 2 ≡ (x2 : Int) ^ 2 [MOD p] := by
        have h1 := cong_natMod p (x1 * x1)
        have h2 := cong_natMod p (x2 * x2)
        rw [heq] at h1
        simpa [Int.natCast_mul, Int.pow_succ] using cong_trans (cong_symm h1) h2
      have hbar := (halfBar_eq_iff hp hodd).mpr (by
        have hdiff : ((x1 : Int) - (x2 : Int)) * ((x1 : Int) + (x2 : Int)) ≡ 0 [MOD p] := by
          have hfac : ((x1 : Int) - (x2 : Int)) * ((x1 : Int) + (x2 : Int)) = (x1 : Int) ^ 2 - (x2 : Int) ^ 2 := by
            simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.sub_mul, Int.mul_add]
            rw [Int.mul_comm (x2 : Int) (x1 : Int)]; omega
          rw [hfac]; have hsub := cong_sub hc (cong_refl p ((x2 : Int) ^ 2))
          have h0 : (x2 : Int) ^ 2 - (x2 : Int) ^ 2 = 0 := by omega
          rw [h0] at hsub; exact hsub
        rw [cong_zero_iff_dvd] at hdiff
        rcases prime_dvd_mul_int hp hdiff with h1 | h2
        · left; exact h1
        · right; unfold Cong; have h0 : (x1 : Int) - -(x2 : Int) = (x1 : Int) + (x2 : Int) := by omega
          rw [h0]; exact h2)
      rw [halfBar_of_mem_halfRange hx1, halfBar_of_mem_halfRange hx2] at hbar
      exact hbar
    have hperm : sqs.Perm ((nzRange p).filter (isQRBool p)) := by
      apply perm_of_nodup_mem_iff hsqs_nd ((nodup_nzRange p).filter _)
      intro k
      rw [List.mem_map, List.mem_filter, isQRBool_eq_true_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx_b := mem_halfRange.mp hx
        have hne0 : (x * x) % p ≠ 0 := by
          intro h0
          rcases prime_dvd_mul_nat hp (Nat.dvd_of_mod_eq_zero h0) with h | h <;>
            exact prime_not_dvd_of_lt hx_b.1 (by omega) ((dvd_int_ofNat_iff p x).mpr h)
        have hlt : (x * x) % p < p := Nat.mod_lt _ hp_pos
        exact ⟨mem_nzRange.mpr ⟨by omega, by omega⟩,
          ⟨by rw [Nat.mod_eq_of_lt hlt]; exact hne0, x, by omega, by rw [Nat.mod_eq_of_lt hlt]⟩⟩
      · rintro ⟨hk_nz, ⟨_, x, hx_lt, hxx⟩⟩
        have hk_b := mem_nzRange.mp hk_nz
        have hx_ne0 : x ≠ 0 := by
          intro h0; subst h0; simp at hxx; rw [Nat.mod_eq_of_lt (by omega)] at hxx; omega
        have hx_nd : ¬ (p ∣ x) := fun h => prime_not_dvd_of_lt (by omega) hx_lt ((dvd_int_ofNat_iff p x).mpr h)
        refine ⟨halfBar p x, halfBar_mem_halfRange hp hodd hx_nd, ?_⟩
        have hsq := halfBar_sq_cong (p := p) (x := x) hp_pos
        have hc : ((halfBar p x * halfBar p x : Nat) : Int) ≡ (k : Int) [MOD p] := by
          have h1 : ((halfBar p x * halfBar p x : Nat) : Int) = (halfBar p x : Int) ^ 2 := by
            rw [Int.natCast_mul]; simp [Int.pow_succ]
          have h2 : (x : Int) ^ 2 = ((x * x : Nat) : Int) := by
            rw [Int.natCast_mul]; simp [Int.pow_succ]
          rw [h1]; rw [h2] at hsq
          exact cong_trans hsq ((cong_nat_iff hp_pos _ _).mpr hxx)
        have hk_lt : k < p := by omega
        rw [cong_nat_iff hp_pos, Nat.mod_eq_of_lt hk_lt] at hc
        exact hc
    rw [← hperm.length_eq]; simp [sqs, length_halfRange]
  -- Partition nzRange QRs into Q and Q.map (p - ·)
  have hQ_len : Q.length = (p - 1) / 4 := by
    have hperm_qr : (Q ++ Q.map (fun x => p - x)).Perm ((nzRange p).filter (isQRBool p)) := by
      apply perm_of_nodup_mem_iff
      · rw [List.nodup_append]
        refine ⟨hQ_nd, nodup_map_of_injOn hQ_nd (fun x hx y hy hxy => by
            have hxb := mem_halfRange.mp (List.mem_filter.mp hx).1
            have hyb := mem_halfRange.mp (List.mem_filter.mp hy).1
            omega), ?_⟩
        intro a ha b hb hab
        subst hab
        rw [List.mem_filter] at ha
        rw [List.mem_map] at hb
        rcases hb with ⟨x, hx, rfl⟩
        have hxb := mem_halfRange.mp (List.mem_filter.mp hx).1
        have hab' := mem_halfRange.mp ha.1
        omega
      · exact (nodup_nzRange p).filter _
      · intro k
        rw [List.mem_append, List.mem_filter, List.mem_map, List.mem_filter]
        constructor
        · rintro (⟨hk, hqr⟩ | ⟨x, hx, rfl⟩)
          · have hkb := mem_halfRange.mp hk
            exact ⟨mem_nzRange.mpr ⟨hkb.1, by omega⟩, hqr⟩
          · rw [List.mem_filter] at hx
            have hxb := mem_halfRange.mp hx.1
            refine ⟨mem_nzRange.mpr ⟨by omega, by omega⟩, ?_⟩
            rw [isQRBool_eq_true_iff] at hx ⊢
            exact (hQR_neg x hxb.1 (by omega)).mp hx.2
        · rintro ⟨hk_nz, hqr⟩
          have hkb := mem_nzRange.mp hk_nz
          by_cases hle : k ≤ (p - 1) / 2
          · exact Or.inl ⟨mem_halfRange.mpr ⟨hkb.1, hle⟩, hqr⟩
          · right
            refine ⟨p - k, ?_, by omega⟩
            rw [List.mem_filter]
            refine ⟨mem_halfRange.mpr ⟨by omega, by omega⟩, ?_⟩
            rw [isQRBool_eq_true_iff] at hqr ⊢
            exact (hQR_neg k hkb.1 (by omega)).mp hqr
    have hl := hperm_qr.length_eq
    rw [List.length_append, List.length_map, hQR_total] at hl
    omega
  -- Step 2: x ↦ halfBar p (2 * x) is a bijection Q → Q!
  have h2_qr : IsQR p 2 := by
    have h2leg := two_legendre_mod8_eq1 hp hp8
    exact (euler_criterion hp hodd h2nd).mp h2leg
  have hQ_bij : (Q.map (fun x => halfBar p (2 * x))).Perm Q := by
    apply perm_of_nodup_subset_length
    · apply nodup_map_of_injOn hQ_nd
      intro x hx y hy hxy
      have hperm2 := halfBar_mul_perm hp hodd h2nd
      have hnd2 : ((halfRange p).map (fun z => halfBar p (2 * z))).Nodup :=
        hperm2.nodup_iff.mpr (nodup_halfRange p)
      -- Use injectivity of halfBar p (2 * ·) on halfRange p directly
      have hx' := mem_halfRange.mp (List.mem_filter.mp hx).1
      have hy' := mem_halfRange.mp (List.mem_filter.mp hy).1
      rw [halfBar_eq_iff hp hodd] at hxy
      rcases hxy with hpos | hneg
      · have h1 : (2 : Int) * (x : Int) ≡ (2 : Int) * (y : Int) [MOD p] := by
          simpa [Int.natCast_mul] using hpos
        have h2 := cong_cancel_left hp (fun h => h2nd ((dvd_int_ofNat_iff p 2).mp h)) h1
        rw [cong_nat_iff hp_pos, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
        exact h2
      · have h1 : (2 : Int) * (x : Int) ≡ (2 : Int) * (-(y : Int)) [MOD p] := by
          simpa [Int.natCast_mul, Int.mul_neg] using hneg
        have h2 := cong_cancel_left hp (fun h => h2nd ((dvd_int_ofNat_iff p 2).mp h)) h1
        have hsum : ((x + y : Nat) : Int) ≡ 0 [MOD p] := by
          have := cong_add h2 (cong_refl p (y : Int))
          have h0 : -(y : Int) + (y : Int) = 0 := by omega
          rw [h0] at this; simpa [Int.natCast_add] using this
        rw [cong_zero_iff_dvd, dvd_int_ofNat_iff] at hsum
        exact absurd ((dvd_int_ofNat_iff p (x + y)).mpr hsum) (prime_not_dvd_of_lt (by omega) (by omega))
    · exact hQ_nd
    · intro z hz
      rw [List.mem_map] at hz
      rcases hz with ⟨x, hx, rfl⟩
      rw [List.mem_filter] at hx ⊢
      have hxb := mem_halfRange.mp hx.1
      have h2x_nd : ¬ (p ∣ (2 * x)) := by
        intro hd
        rcases prime_dvd_mul_nat hp hd with h1 | h2
        · exact h2nd h1
        · exact prime_not_dvd_of_lt hxb.1 (by omega) ((dvd_int_ofNat_iff p x).mpr h2)
      refine ⟨halfBar_mem_halfRange hp hodd h2x_nd, ?_⟩
      rw [isQRBool_eq_true_iff] at hx ⊢
      -- 2*x is QR (product of 2 and x), and halfBar p (2*x) is either 2*x or p - 2*x (both QR!)
      have h2x_qr : IsQR p (2 * x) := by
        rcases h2_qr with ⟨_, a, _, ha⟩
        rcases hx.2 with ⟨_, b, _, hb⟩
        have hne0 : (2 * x) % p ≠ 0 := fun h0 => h2x_nd (Nat.dvd_of_mod_eq_zero h0)
        refine ⟨hne0, (a * b) % p, Nat.mod_lt _ hp_pos, ?_⟩
        have ha' : ((a * a : Nat) : Int) ≡ (2 : Int) [MOD p] := (cong_nat_iff hp_pos _ _).mpr ha
        have hb' : ((b * b : Nat) : Int) ≡ (x : Int) [MOD p] := (cong_nat_iff hp_pos _ _).mpr hb
        have h1 := cong_mul (cong_natMod p (a * b)) (cong_natMod p (a * b))
        have hre : ((a * b : Nat) : Int) * ((a * b : Nat) : Int) = ((a * a : Nat) : Int) * ((b * b : Nat) : Int) := by
          simp only [Int.natCast_mul]
          rw [Int.mul_assoc (a : Int) (b : Int), Int.mul_left_comm (b : Int) (a : Int), ← Int.mul_assoc]
        rw [hre] at h1
        have h2 := cong_trans h1 (cong_mul ha' hb')
        have hcast_lhs : (((a * b) % p : Nat) : Int) * (((a * b) % p : Nat) : Int) =
            ((((a * b) % p) * ((a * b) % p) : Nat) : Int) := by rw [Int.natCast_mul]
        have hcast_rhs : (2 : Int) * (x : Int) = ((2 * x : Nat) : Int) := by rw [Int.natCast_mul]; rfl
        rw [hcast_lhs, hcast_rhs, cong_nat_iff hp_pos] at h2
        exact h2
      unfold halfBar
      dsimp only
      rw [Nat.mod_eq_of_lt (by omega)]
      split
      · exact h2x_qr
      · exact (hQR_neg (2 * x) (by omega) (by omega)).mp h2x_qr
    · simp
  -- Step 3: Multiply halfBar p (2 * x) over x ∈ Q
  have hprod_eq : listProdInt (Q.map (fun x => (halfBar p (2 * x) : Int))) =
      listProdInt (Q.map (fun x : Nat => (x : Int))) := by
    have h := (hQ_bij.map (fun x : Nat => (x : Int)))
    rw [List.map_map] at h
    exact listProdInt_perm h
  have hterm : ∀ x ∈ Q,
      (halfBar p (2 * x) : Int) ≡
        ((if decide (x > (p - 1) / 4) = true then (-1 : Int) else 1) * (2 : Int)) * (x : Int) [MOD p] := by
    intro x hx
    have hxb := mem_halfRange.mp (List.mem_filter.mp hx).1
    unfold halfBar
    rw [Nat.mod_eq_of_lt (by omega)]
    by_cases hgt : x > (p - 1) / 4
    · have hnot : ¬ (2 * x ≤ (p - 1) / 2) := by omega
      simp only [hnot, decide_eq_true hgt, ↓reduceIte]
      exact ⟨1, by omega⟩
    · have hle : 2 * x ≤ (p - 1) / 2 := by omega
      simp only [hle, decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
      exact ⟨0, by omega⟩
  have hprod_cong := cong_listProdInt Q _ _ hterm
  rw [hprod_eq, listProdInt_map_mul, listProdInt_map_mul, listProdInt_map_neg_one_pow,
      listProdInt_map_const, hQ_len] at hprod_cong
  -- Cancel prod_{x ∈ Q} x
  have hQ_prod_nd : ¬ ((p : Int) ∣ listProdInt (Q.map (fun x : Nat => (x : Int)))) := by
    apply prime_not_dvd_listProdInt hp
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    have hxb := mem_halfRange.mp (List.mem_filter.mp hx).1
    exact prime_not_dvd_of_lt hxb.1 (by omega)
  have hcancel := cong_cancel_right hp hQ_prod_nd
    (show 1 * listProdInt (Q.map (fun x : Nat => (x : Int))) ≡
          ((-1 : Int) ^ (Q.filter (fun x => decide (x > (p - 1) / 4))).length * (2 : Int) ^ ((p - 1) / 4)) *
          listProdInt (Q.map (fun x : Nat => (x : Int))) [MOD p] by
      rw [Int.one_mul]; exact hprod_cong)
  -- Step 4: |Q_2| + |Q_1| = |Q| = (p - 1) / 4 (EVEN!), so |Q_2| % 2 = legPosCount p % 2!
  let Q2 := Q.filter (fun x => decide (x > (p - 1) / 4))
  let Q1 := Q.filter (fun x => !decide (x > (p - 1) / 4))
  have hQ1_eq : Q1.length = legPosCount p := by
    unfold legPosCount
    have hperm1 : Q1.Perm ((quarterRange p).filter (isQRBool p)) := by
      apply perm_of_nodup_mem_iff (hQ_nd.filter _) ((nodup_quarterRange p).filter _)
      intro x
      dsimp [Q1, Q]
      rw [List.mem_filter, List.mem_filter, List.mem_filter, mem_halfRange, mem_quarterRange]
      constructor
      · rintro ⟨⟨⟨h1, _⟩, hqr⟩, hle⟩
        have hle' : ¬ (x > (p - 1) / 4) := by simpa using hle
        exact ⟨⟨h1, by omega⟩, hqr⟩
      · rintro ⟨⟨h1, h2⟩, hqr⟩
        exact ⟨⟨⟨h1, by omega⟩, hqr⟩, by simp; omega⟩
    exact hperm1.length_eq
  have hsum_len : Q2.length + Q1.length = Q.length := by
    have hgen : ∀ (L : List Nat) (P : Nat → Bool),
        (L.filter P).length + (L.filter (fun x => !P x)).length = L.length := by
      intro L P
      induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons]
        cases h : P x <;> simp <;> omega
    exact hgen Q _
  have hpar_Q2 : Q2.length % 2 = (legPosCount p) % 2 := by
    rw [hQ1_eq, hQ_len] at hsum_len; omega
  have hneg_eq : (-1 : Int) ^ Q2.length = (-1 : Int) ^ (legPosCount p) := by
    rw [neg_one_pow_eq_ite Q2.length, neg_one_pow_eq_ite (legPosCount p), hpar_Q2]
  have hm := cong_mul (cong_refl p ((-1 : Int) ^ Q2.length)) (cong_symm hcancel)
  have hsq : (-1 : Int) ^ Q2.length * (-1 : Int) ^ Q2.length = 1 := by
    rw [← Int.pow_add, show Q2.length + Q2.length = 2 * Q2.length by omega, neg_one_pow_two_mul]
  rw [← Int.mul_assoc, hsq, Int.one_mul, Int.mul_one, hneg_eq] at hm
  exact hm

/-! ### Section 4: Main Theorems for Cases 1, 2, and 3a -/

/-- **Case 1 (`p ≡ 1 (mod 16)`):** `N16 p` is even (`2 ∣ N16 p`). -/
theorem a309012_mod16_eq1 {p : Nat} (hp : IsPrime p) (hp16 : p % 16 = 1) :
    N16 p % 2 = 0 := by
  have hp4 : p % 4 = 1 := by omega
  have hodd : p % 2 = 1 := by omega
  have h8_dvd : 8 ∣ (p - 1) / 2 := ⟨(p - 1) / 16, by omega⟩
  have hm := master_parity_mod4_eq1 hp hp4 (d := 8) (by omega) (by omega) h8_dvd
    (fun _ _ _ _ => Iff.rfl)
  dsimp only at hm
  -- (8 / 2) = 4 is even, and (2 * 8)^((p-1)/4) = 2^(p-1) ≡ 1 [MOD p]!
  have hsign : (-1 : Int) ^ ((8 / 2) * (((p - 1) / 2 / 8) * (((p - 1) / 2 / 8) + 1) / 2)) = 1 := by
    have : (8 / 2) * (((p - 1) / 2 / 8) * (((p - 1) / 2 / 8) + 1) / 2) =
        2 * (2 * (((p - 1) / 2 / 8) * (((p - 1) / 2 / 8) + 1) / 2)) := by
      rw [show (8 / 2) = 2 * 2 by rfl, Nat.mul_assoc]
    rw [this, neg_one_pow_two_mul]
  have hpow16 : ((2 * 8 : Nat) : Int) ^ ((p - 1) / 4) ≡ 1 [MOD p] := by
    have h16 : ((2 * 8 : Nat) : Int) = (2 : Int) ^ 4 := by decide
    rw [h16, ← Int.pow_mul, show 4 * ((p - 1) / 4) = p - 1 by omega]
    have h2nd : ¬ ((p : Int) ∣ (2 : Int)) := by
      have hp17 : p ≥ 17 := by have := hp.1; omega
      exact prime_not_dvd_of_lt (p := p) (x := 2) (by omega) (by omega)
    exact fermat_little hp h2nd
  rw [hsign, Int.one_mul] at hm
  have h1 := cong_trans hm hpow16
  have h0 : (1 : Int) = (-1 : Int) ^ 0 := rfl
  rw [h0] at h1
  exact (neg_one_pow_cong_iff hp hodd (N16 p) 0).mp h1

/-- **Case 2 (`p ≡ 9 (mod 16)`):** `N16 p ≡ legPosCount p (mod 2)`. -/
theorem a309012_mod16_eq9 {p : Nat} (hp : IsPrime p) (hp16 : p % 16 = 9) :
    N16 p % 2 = legPosCount p % 2 := by
  have hp4 : p % 4 = 1 := by omega
  have hp8 : p % 8 = 1 := by omega
  have hodd : p % 2 = 1 := by omega
  have hp_pos : p > 0 := by have := hp.1; omega
  have h4_dvd : 4 ∣ (p - 1) / 2 := ⟨(p - 1) / 8, by omega⟩
  have hfib : ∀ i ∈ halfRange p, ∀ j ∈ halfRange p,
      i ^ 16 % p = j ^ 16 % p ↔ i ^ (2 * 4) % p = j ^ (2 * 4) % p := by
    intro i hi j hj
    have hi_b := mem_halfRange.mp hi
    have hj_b := mem_halfRange.mp hj
    constructor
    · intro h16
      -- i^16 ≡ j^16 and i^(p-1) ≡ j^(p-1) where (p-1)/8 is odd → i^8 ≡ j^8
      have hc16 : (i : Int) ^ 16 ≡ (j : Int) ^ 16 [MOD p] := by
        rw [← Int.natCast_pow, ← Int.natCast_pow, cong_nat_iff hp_pos]; exact h16
      let t := (p - 1) / 8
      have ht_odd : t % 2 = 1 := by omega
      have h8t : 8 * t = p - 1 := by omega
      have hflt_i := fermat_little hp (prime_not_dvd_of_lt hi_b.1 (by omega))
      have hflt_j := fermat_little hp (prime_not_dvd_of_lt hj_b.1 (by omega))
      have hc8t : (i : Int) ^ (8 * t) ≡ (j : Int) ^ (8 * t) [MOD p] := by
        rw [h8t]; exact cong_trans hflt_i (cong_symm hflt_j)
      -- Write 8 * t = 16 * (t / 2) + 8
      have hexp : 8 * t = 16 * (t / 2) + 8 := by omega
      rw [hexp, Int.pow_add, Int.pow_add] at hc8t
      have hc16k : (i : Int) ^ (16 * (t / 2)) ≡ (j : Int) ^ (16 * (t / 2)) [MOD p] := by
        rw [Int.pow_mul, Int.pow_mul]; exact cong_pow hc16 (t / 2)
      have hstep := cong_trans (cong_mul (cong_symm hc16k) (cong_refl p ((i : Int) ^ 8))) hc8t
      have hj_nd : ¬ ((p : Int) ∣ (j : Int) ^ (16 * (t / 2))) :=
        prime_not_dvd_pow hp (prime_not_dvd_of_lt hj_b.1 (by omega)) _
      have hc8 := cong_cancel_left hp hj_nd hstep
      rw [← Int.natCast_pow, ← Int.natCast_pow, cong_nat_iff hp_pos] at hc8
      exact hc8
    · intro h8
      have hc8 : (i : Int) ^ 8 ≡ (j : Int) ^ 8 [MOD p] := by
        rw [← Int.natCast_pow, ← Int.natCast_pow, cong_nat_iff hp_pos]; exact h8
      have hc16 := cong_pow hc8 2
      rw [← Int.pow_mul, ← Int.pow_mul, ← Int.natCast_pow, ← Int.natCast_pow, cong_nat_iff hp_pos] at hc16
      exact hc16
  have hm := master_parity_mod4_eq1 hp hp4 (d := 4) (by omega) (by omega) h4_dvd hfib
  dsimp only at hm
  -- (4 / 2) = 2 is even!
  have hsign : (-1 : Int) ^ ((4 / 2) * (((p - 1) / 2 / 4) * (((p - 1) / 2 / 4) + 1) / 2)) = 1 := by
    rw [show (4 / 2) = 2 by rfl, neg_one_pow_two_mul]
  -- (2 * 4)^((p-1)/4) = 2^(3*(p-1)/4) = 2^((p-1)/2) * 2^((p-1)/4) ≡ 1 * (-1)^(legPosCount p)
  have hpow8 : ((2 * 4 : Nat) : Int) ^ ((p - 1) / 4) ≡ (-1 : Int) ^ (legPosCount p) [MOD p] := by
    have h8 : ((2 * 4 : Nat) : Int) = (2 : Int) ^ 3 := by decide
    rw [h8, ← Int.pow_mul, show 3 * ((p - 1) / 4) = (p - 1) / 2 + (p - 1) / 4 by omega, Int.pow_add]
    have h2leg := two_legendre_mod8_eq1 hp hp8
    have hwc := two_pow_quarter_mod8_eq1 hp hp8
    simpa [Int.one_mul] using cong_mul h2leg hwc
  rw [hsign, Int.one_mul] at hm
  exact (neg_one_pow_cong_iff hp hodd (N16 p) (legPosCount p)).mp (cong_trans hm hpow8)

/-- **Case 3a (`p ≡ 5 (mod 8)`):** `N16 p ≡ (p - 3) / 8 (mod 2)`. -/
theorem a309012_mod8_eq5 {p : Nat} (hp : IsPrime p) (hp8 : p % 8 = 5) :
    N16 p % 2 = ((p - 3) / 8) % 2 := by
  have hp4 : p % 4 = 1 := by omega
  have hodd : p % 2 = 1 := by omega
  have hp_pos : p > 0 := by have := hp.1; omega
  have h2_dvd : 2 ∣ (p - 1) / 2 := ⟨(p - 1) / 4, by omega⟩
  have hfib : ∀ i ∈ halfRange p, ∀ j ∈ halfRange p,
      i ^ 16 % p = j ^ 16 % p ↔ i ^ (2 * 2) % p = j ^ (2 * 2) % p := by
    intro i hi j hj
    have hi_b := mem_halfRange.mp hi
    have hj_b := mem_halfRange.mp hj
    constructor
    · intro h16
      have hc16 : (i : Int) ^ 16 ≡ (j : Int) ^ 16 [MOD p] := by
        rw [← Int.natCast_pow, ← Int.natCast_pow, cong_nat_iff hp_pos]; exact h16
      let t := (p - 1) / 4
      have h4t : 4 * t = p - 1 := by omega
      have hflt_i := fermat_little hp (prime_not_dvd_of_lt hi_b.1 (by omega))
      have hflt_j := fermat_little hp (prime_not_dvd_of_lt hj_b.1 (by omega))
      have hc4t : (i : Int) ^ (4 * t) ≡ (j : Int) ^ (4 * t) [MOD p] := by
        rw [h4t]; exact cong_trans hflt_i (cong_symm hflt_j)
      -- Either t % 4 = 1 (so 4*t = 16*(t/4) + 4) or t % 4 = 3 (so 4*t + 4 = 16*(t/4 + 1))
      by_cases ht1 : t % 4 = 1
      · have hexp : 4 * t = 16 * (t / 4) + 4 := by omega
        rw [hexp, Int.pow_add, Int.pow_add] at hc4t
        have hc16k : (i : Int) ^ (16 * (t / 4)) ≡ (j : Int) ^ (16 * (t / 4)) [MOD p] := by
          rw [Int.pow_mul, Int.pow_mul]; exact cong_pow hc16 (t / 4)
        have hstep := cong_trans (cong_mul (cong_symm hc16k) (cong_refl p ((i : Int) ^ 4))) hc4t
        have hj_nd : ¬ ((p : Int) ∣ (j : Int) ^ (16 * (t / 4))) :=
          prime_not_dvd_pow hp (prime_not_dvd_of_lt hj_b.1 (by omega)) _
        have hc4 := cong_cancel_left hp hj_nd hstep
        rw [← Int.natCast_pow, ← Int.natCast_pow, cong_nat_iff hp_pos] at hc4
        exact hc4
      · have ht3 : t % 4 = 3 := by omega
        have hexp : 16 * (t / 4 + 1) = 4 * t + 4 := by omega
        have hc16k : (i : Int) ^ (16 * (t / 4 + 1)) ≡ (j : Int) ^ (16 * (t / 4 + 1)) [MOD p] := by
          rw [Int.pow_mul, Int.pow_mul]; exact cong_pow hc16 (t / 4 + 1)
        rw [hexp, Int.pow_add, Int.pow_add] at hc16k
        have hstep := cong_trans (cong_mul (cong_symm hc4t) (cong_refl p ((i : Int) ^ 4))) hc16k
        have hj_nd : ¬ ((p : Int) ∣ (j : Int) ^ (4 * t)) :=
          prime_not_dvd_pow hp (prime_not_dvd_of_lt hj_b.1 (by omega)) _
        have hc4 := cong_cancel_left hp hj_nd hstep
        rw [← Int.natCast_pow, ← Int.natCast_pow, cong_nat_iff hp_pos] at hc4
        exact hc4
    · intro h4
      have hc4 : (i : Int) ^ 4 ≡ (j : Int) ^ 4 [MOD p] := by
        rw [← Int.natCast_pow, ← Int.natCast_pow, cong_nat_iff hp_pos]; exact h4
      have hc16 := cong_pow hc4 4
      rw [← Int.pow_mul, ← Int.pow_mul, ← Int.natCast_pow, ← Int.natCast_pow, cong_nat_iff hp_pos] at hc16
      exact hc16
  have hm := master_parity_mod4_eq1 hp hp4 (d := 2) (by omega) (by omega) h2_dvd hfib
  -- (2 * 2)^((p-1)/4) = 2^((p-1)/2) ≡ -1 [MOD p]
  have hpow4 : ((2 * 2 : Nat) : Int) ^ ((p - 1) / 4) ≡ -1 [MOD p] := by
    have h4 : ((2 * 2 : Nat) : Int) = (2 : Int) ^ 2 := by decide
    rw [h4, ← Int.pow_mul, show 2 * ((p - 1) / 4) = (p - 1) / 2 by omega]
    exact two_legendre_mod8_eq5 hp hp8
  have hcomb := cong_trans hm (cong_mul (cong_refl p _) hpow4)
  -- (-1)^(t*(t+1)/2) * (-1) = (-1)^((p-3)/8)!
  let k := (p - 3) / 8
  have ht_eq : (p - 1) / 2 / 2 = 2 * k + 1 := by omega
  have htri : (2 * k + 1) * ((2 * k + 1) + 1) / 2 = (2 * k + 1) * (k + 1) := by
    have h2 : (2 * k + 1) * ((2 * k + 1) + 1) = 2 * ((2 * k + 1) * (k + 1)) := by
      rw [show (2 * k + 1) + 1 = 2 * (k + 1) by omega, ← Nat.mul_assoc, Nat.mul_comm (2 * k + 1) 2, Nat.mul_assoc]
    rw [h2]; omega
  have hpar_tri : ((2 * k + 1) * (k + 1) + 1) % 2 = k % 2 := by
    have : (2 * k + 1) * (k + 1) + 1 = 2 * (k * (k + 1) + 1) + k := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
    omega
  have hrhs_eq : (-1 : Int) ^ ((2 / 2) * (((p - 1) / 2 / 2) * (((p - 1) / 2 / 2) + 1) / 2)) * (-1 : Int) =
      (-1 : Int) ^ k := by
    rw [ht_eq, htri, show (2 / 2) = 1 by rfl, Nat.one_mul]
    have h1 : (-1 : Int) ^ ((2 * k + 1) * (k + 1)) * (-1 : Int) = (-1 : Int) ^ ((2 * k + 1) * (k + 1) + 1) := by
      rw [Int.pow_succ]
    rw [h1, neg_one_pow_eq_ite, neg_one_pow_eq_ite k, hpar_tri]
  rw [hrhs_eq] at hcomb
  exact (neg_one_pow_cong_iff hp hodd (N16 p) k).mp hcomb

end A309012
