import A400778.CommRing
import A400778.FinCount

/-!
# Matrices and Determinants over a Commutative Ring

Pure Lean 4 (no Mathlib) matrix & determinant library supporting:
- Laplace expansion definition of `det`
- Row multilinearity, alternating property, adjacent & general row swaps
- Permutations (`Perm n`), sign via inversion parity, Leibniz formula
- Multiplicativity `det (A * B) = det A * det B` and transpose `det Aᵀ = det A`
- Ring homomorphism compatibility `φ (det A) = det (matMap φ A)`
- Block-triangular, direct-sum, diagonal, triangular determinant formulas
- Integer/ring inverse of ±1-diagonal triangular matrices
- Scaled Sylvester identity `c^p * det (cI - YX) = c^q * det (cI - XY)`
- Alternating tridiagonal determinant recurrence `g_1 = 1, g_2 = 4, g_k = 4 g_{k-1} - p g_{k-2}`
-/

namespace A400778

/-- `m × n` matrices over `R`. -/
abbrev Mat (R : Type) (m n : Nat) := Fin m → Fin n → R

section MatrixOps

variable {R : Type} [CRing R]

def matId (n : Nat) : Mat R n n :=
  fun i j => if i = j then CRing.one else CRing.zero

def matZero (m n : Nat) : Mat R m n :=
  fun _ _ => CRing.zero

def matAdd {m n : Nat} (A B : Mat R m n) : Mat R m n :=
  fun i j => CRing.add (A i j) (B i j)

def matSub {m n : Nat} (A B : Mat R m n) : Mat R m n :=
  fun i j => CRing.sub (A i j) (B i j)

def matNeg {m n : Nat} (A : Mat R m n) : Mat R m n :=
  fun i j => CRing.neg (A i j)

def matSmul {m n : Nat} (c : R) (A : Mat R m n) : Mat R m n :=
  fun i j => CRing.mul c (A i j)

def matTrans {m n : Nat} (A : Mat R m n) : Mat R n m :=
  fun i j => A j i

def matDiag {n : Nat} (d : Fin n → R) : Mat R n n :=
  fun i j => if i = j then d i else CRing.zero

def matMul {m k n : Nat} (A : Mat R m k) (B : Mat R k n) : Mat R m n :=
  fun i j => finSum (fun t : Fin k => CRing.mul (A i t) (B t j))

def matMap {S : Type} [CRing S] (φ : RingHom R S) {m n : Nat} (A : Mat R m n) : Mat S m n :=
  fun i j => φ.toFun (A i j)

theorem matMul_assoc {m k l n : Nat} (A : Mat R m k) (B : Mat R k l) (C : Mat R l n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  have h1 : finSum (fun t : Fin l => CRing.mul (finSum (fun s : Fin k => CRing.mul (A i s) (B s t))) (C t j)) =
            finSum (fun t : Fin l => finSum (fun s : Fin k => CRing.mul (CRing.mul (A i s) (B s t)) (C t j))) := by
    apply finSum_congr; intro t; exact finSum_mul_right _ _
  rw [h1, finSum_swap]
  apply finSum_congr; intro s
  rw [finSum_mul_left]
  apply finSum_congr; intro t
  exact CRing.mul_assoc _ _ _

theorem matMul_id_left {m n : Nat} (A : Mat R m n) : matMul (matId m) A = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSum_single i]
  · simp [CRing.one_mul]
  · intro t ht; simp [Ne.symm ht, CRing.zero_mul]

theorem matMul_id_right {m n : Nat} (A : Mat R m n) : matMul A (matId n) = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSum_single j]
  · simp [CRing.mul_one]
  · intro t ht; simp [ht, CRing.mul_zero]

theorem matTrans_mul {m k n : Nat} (A : Mat R m k) (B : Mat R k n) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j
  simp only [matTrans, matMul]
  apply finSum_congr; intro t; exact CRing.mul_comm _ _

theorem matMul_add_left {m k n : Nat} (A : Mat R m k) (B C : Mat R k n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matAdd, ← finSum_add]
  apply finSum_congr; intro t; exact CRing.left_distrib _ _ _

theorem matMul_add_right {m k n : Nat} (A B : Mat R m k) (C : Mat R k n) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matAdd, ← finSum_add]
  apply finSum_congr; intro t; exact CRing.right_distrib _ _ _

theorem matMul_sub_left {m k n : Nat} (A : Mat R m k) (B C : Mat R k n) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matSub, ← finSum_sub]
  apply finSum_congr; intro t; exact CRing.mul_sub _ _ _

theorem matMul_sub_right {m k n : Nat} (A B : Mat R m k) (C : Mat R k n) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matSub, ← finSum_sub]
  apply finSum_congr; intro t; exact CRing.sub_mul _ _ _

theorem matDiag_mul {n m : Nat} (d : Fin n → R) (A : Mat R n m) :
    matMul (matDiag d) A = fun i j => CRing.mul (d i) (A i j) := by
  funext i j
  simp only [matMul, matDiag]
  rw [finSum_single i]
  · simp
  · intro t ht; simp [Ne.symm ht, CRing.zero_mul]

theorem matMul_diag {n m : Nat} (A : Mat R n m) (d : Fin m → R) :
    matMul A (matDiag d) = fun i j => CRing.mul (A i j) (d j) := by
  funext i j
  simp only [matMul, matDiag]
  rw [finSum_single j]
  · simp
  · intro t ht; simp [ht, CRing.mul_zero]

/-- Block matrix `[[A, B], [C, D]]` of size `(p + q) × (r + s)`. -/
def blockMat {p q r s : Nat} (A : Mat R p r) (B : Mat R p s)
    (C : Mat R q r) (D : Mat R q s) : Mat R (p + q) (r + s) :=
  fun i j =>
    if hi : i.val < p then
      if hj : j.val < r then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else B ⟨i.val, hi⟩ ⟨j.val - r, by omega⟩
    else
      if hj : j.val < r then C ⟨i.val - p, by omega⟩ ⟨j.val, hj⟩
      else D ⟨i.val - p, by omega⟩ ⟨j.val - r, by omega⟩

theorem blockMat_mul {p q r s u v : Nat}
    (A1 : Mat R p r) (B1 : Mat R p s) (C1 : Mat R q r) (D1 : Mat R q s)
    (A2 : Mat R r u) (B2 : Mat R r v) (C2 : Mat R s u) (D2 : Mat R s v) :
    matMul (blockMat A1 B1 C1 D1) (blockMat A2 B2 C2 D2) =
    blockMat
      (matAdd (matMul A1 A2) (matMul B1 C2))
      (matAdd (matMul A1 B2) (matMul B1 D2))
      (matAdd (matMul C1 A2) (matMul D1 C2))
      (matAdd (matMul C1 B2) (matMul D1 D2)) := by
  funext i j
  simp only [matMul, blockMat, matAdd]
  rw [finSum_append]
  by_cases hi : i.val < p <;> by_cases hj : j.val < u <;> simp only [hi, hj, ↓reduceDIte]
  · congr 1
    · apply finSum_congr; intro t; simp only [t.isLt, ↓reduceDIte]
    · apply finSum_congr; intro t
      have hge : ¬ (r + t.val < r) := by omega
      simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]
  · congr 1
    · apply finSum_congr; intro t; simp only [t.isLt, ↓reduceDIte]
    · apply finSum_congr; intro t
      have hge : ¬ (r + t.val < r) := by omega
      simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]
  · congr 1
    · apply finSum_congr; intro t; simp only [t.isLt, ↓reduceDIte]
    · apply finSum_congr; intro t
      have hge : ¬ (r + t.val < r) := by omega
      simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]
  · congr 1
    · apply finSum_congr; intro t; simp only [t.isLt, ↓reduceDIte]
    · apply finSum_congr; intro t
      have hge : ¬ (r + t.val < r) := by omega
      simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]

/-! ### Determinant by Laplace Expansion Along the Last Row -/

/-- `(-1)^k` in a commutative ring `R`. -/
def signPow (k : Nat) : R :=
  if k % 2 = 0 then CRing.one else CRing.neg CRing.one

theorem signPow_zero : signPow (R := R) 0 = CRing.one := rfl

theorem signPow_succ (k : Nat) : signPow (R := R) (k + 1) = CRing.neg (signPow k) := by
  unfold signPow
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1, CRing.neg_neg]

theorem signPow_add (a b : Nat) :
    signPow (R := R) (a + b) = CRing.mul (signPow a) (signPow b) := by
  induction b with
  | zero => simp [signPow_zero, CRing.mul_one]
  | succ k ih => rw [Nat.add_succ, signPow_succ, signPow_succ, ih, CRing.mul_neg]

theorem signPow_even {k : Nat} (h : k % 2 = 0) : signPow (R := R) k = CRing.one := by
  unfold signPow; simp [h]

theorem signPow_odd {k : Nat} (h : k % 2 ≠ 0) : signPow (R := R) k = CRing.neg CRing.one := by
  unfold signPow; simp [h]

theorem signPow_mul_self (k : Nat) :
    CRing.mul (signPow (R := R) k) (signPow k) = CRing.one := by
  rw [← signPow_add]
  unfold signPow
  have : (k + k) % 2 = 0 := by omega
  simp [this]

/-- Delete the last row and column `j` of an `(n+1)×(n+1)` matrix. -/
def minorLast {n : Nat} (A : Mat R (n + 1) (n + 1)) (j : Fin (n + 1)) : Mat R n n :=
  fun i k => A i.castSucc (finSuccAbove j k)

/-- Determinant defined recursively by Laplace expansion along the last row. -/
def det : {n : Nat} → Mat R n n → R
  | 0, _ => CRing.one
  | n + 1, A =>
    finSum (fun j : Fin (n + 1) =>
      CRing.mul (signPow (n + j.val))
        (CRing.mul (A (Fin.last n) j) (det (minorLast A j))))

theorem det_zero (A : Mat R 0 0) : det A = CRing.one := rfl

theorem det_one (A : Mat R 1 1) : det A = A ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  unfold det
  change CRing.add CRing.zero (CRing.mul (signPow 0) (CRing.mul (A ⟨0, by omega⟩ ⟨0, by omega⟩) CRing.one)) = _
  rw [CRing.zero_add, signPow_zero, CRing.one_mul, CRing.mul_one]

theorem det_congr {n : Nat} {A B : Mat R n n} (h : ∀ i j, A i j = B i j) : det A = det B := by
  have heq : A = B := by funext i j; exact h i j
  rw [heq]

theorem det_map {S : Type} [CRing S] (φ : RingHom R S) {n : Nat} (A : Mat R n n) :
    φ.toFun (det A) = det (matMap φ A) := by
  induction n with
  | zero => exact φ.map_one
  | succ k ih =>
    simp only [det, finSum_hom]
    apply finSum_congr; intro j
    rw [φ.map_mul, φ.map_mul, ih (minorLast A j)]
    have hsign : φ.toFun (signPow (R := R) (k + j.val)) = signPow (R := S) (k + j.val) := by
      unfold signPow; split
      · exact φ.map_one
      · rw [φ.map_neg, φ.map_one]
    rw [hsign]
    rfl

/-! ### Row replacement, Multilinearity, and Alternating Property -/

/-- Replace row `r` of `A` with `v`. -/
def updateRow {m n : Nat} (A : Mat R m n) (r : Fin m) (v : Fin n → R) : Mat R m n :=
  fun i j => if i = r then v j else A i j

omit [CRing R] in
theorem updateRow_self {m n : Nat} (A : Mat R m n) (r : Fin m) :
    updateRow A r (A r) = A := by
  funext i j; unfold updateRow; split <;> simp_all

omit [CRing R] in
theorem minorLast_updateRow_cast {n : Nat} (A : Mat R (n + 1) (n + 1)) (r : Fin n)
    (v : Fin (n + 1) → R) (j : Fin (n + 1)) :
    minorLast (updateRow A r.castSucc v) j =
    updateRow (minorLast A j) r (fun k => v (finSuccAbove j k)) := by
  funext i k
  simp only [minorLast, updateRow]
  have hiff : (i.castSucc = r.castSucc) ↔ (i = r) :=
    ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => by rw [h]⟩
  by_cases h : i = r
  · simp [h]
  · have h' : i.castSucc ≠ r.castSucc := fun heq => h (hiff.mp heq)
    simp [h, h']

omit [CRing R] in
theorem minorLast_updateRow_last {n : Nat} (A : Mat R (n + 1) (n + 1))
    (v : Fin (n + 1) → R) (j : Fin (n + 1)) :
    minorLast (updateRow A (Fin.last n) v) j = minorLast A j := by
  funext i k
  simp only [minorLast, updateRow]
  have hne : i.castSucc ≠ Fin.last n := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simp [hne]

theorem det_updateRow_add {n : Nat} (A : Mat R n n) (r : Fin n) (v w : Fin n → R) :
    det (updateRow A r (fun j => CRing.add (v j) (w j))) =
    CRing.add (det (updateRow A r v)) (det (updateRow A r w)) := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ k ih =>
    by_cases hr : r = Fin.last k
    · subst hr
      simp only [det, minorLast_updateRow_last, ← finSum_add]
      apply finSum_congr; intro j
      simp only [updateRow, ↓reduceIte]
      rw [CRing.right_distrib, CRing.left_distrib]
    · have hlt : r.val < k := by
        have := r.isLt; have hne : r.val ≠ k := fun hv => hr (Fin.ext hv); omega
      let r' : Fin k := ⟨r.val, hlt⟩
      have hr' : r'.castSucc = r := Fin.ext rfl
      rw [← hr']
      simp only [det, minorLast_updateRow_cast, ← finSum_add]
      apply finSum_congr; intro j
      have hne : Fin.last k ≠ r'.castSucc := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp only [updateRow, hne, ↓reduceIte]
      rw [ih (minorLast A j) r' (fun t => v (finSuccAbove j t)) (fun t => w (finSuccAbove j t)),
          CRing.left_distrib, CRing.left_distrib]

theorem det_updateRow_smul {n : Nat} (A : Mat R n n) (r : Fin n) (c : R) (v : Fin n → R) :
    det (updateRow A r (fun j => CRing.mul c (v j))) =
    CRing.mul c (det (updateRow A r v)) := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ k ih =>
    by_cases hr : r = Fin.last k
    · subst hr
      simp only [det, minorLast_updateRow_last, finSum_mul_left]
      apply finSum_congr; intro j
      simp only [updateRow, ↓reduceIte]
      rw [← CRing.mul_assoc c, CRing.mul_comm c (signPow _), CRing.mul_assoc (signPow _),
          CRing.mul_assoc c]
    · have hlt : r.val < k := by
        have := r.isLt; have hne : r.val ≠ k := fun hv => hr (Fin.ext hv); omega
      let r' : Fin k := ⟨r.val, hlt⟩
      have hr' : r'.castSucc = r := Fin.ext rfl
      rw [← hr']
      simp only [det, minorLast_updateRow_cast, finSum_mul_left]
      apply finSum_congr; intro j
      have hne : Fin.last k ≠ r'.castSucc := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp only [updateRow, hne, ↓reduceIte]
      rw [ih (minorLast A j) r' (fun t => v (finSuccAbove j t))]
      rw [← CRing.mul_assoc c, CRing.mul_comm c (signPow _), CRing.mul_assoc (signPow _),
          ← CRing.mul_assoc c, CRing.mul_comm c (A (Fin.last k) j), CRing.mul_assoc]

theorem det_updateRow_zero {n : Nat} (A : Mat R n n) (r : Fin n) :
    det (updateRow A r (fun _ => CRing.zero)) = CRing.zero := by
  have h := det_updateRow_smul A r CRing.zero (fun _ => CRing.zero)
  have h0 : (fun _ : Fin n => CRing.mul (CRing.zero : R) CRing.zero) = fun _ => CRing.zero := by
    funext _; exact CRing.zero_mul _
  rw [h0, CRing.zero_mul] at h
  exact h

theorem det_updateRow_finSum {n m : Nat} (A : Mat R n n) (r : Fin n) (v : Fin m → Fin n → R) :
    det (updateRow A r (fun j => finSum (fun t => v t j))) =
    finSum (fun t => det (updateRow A r (v t))) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact det_updateRow_zero A r
  | succ k ih =>
    simp only [finSum]
    rw [det_updateRow_add, ih]

omit [CRing R] in
/-- Double column deletion symmetry: removing `j` then `k` equals removing the mapped pair
    in the opposite order, with opposite sign parity! -/
theorem minorLast_minorLast_symm {n : Nat} (A : Mat R (n + 2) (n + 2))
    (j : Fin (n + 2)) (k : Fin (n + 1)) :
    let j' : Fin (n + 2) := finSuccAbove j k
    let k' : Fin (n + 1) := if h : k.val < j.val then ⟨j.val - 1, by omega⟩ else ⟨j.val, by have := k.isLt; omega⟩
    minorLast (minorLast A j) k = minorLast (minorLast A j') k' := by
  intro j' k'
  funext r c
  simp only [minorLast]
  congr 1
  apply Fin.ext
  have hj' : j'.val = if k.val < j.val then k.val else k.val + 1 := by
    dsimp only [j', finSuccAbove]; split <;> rfl
  have hk' : k'.val = if k.val < j.val then j.val - 1 else j.val := by
    dsimp only [k']; split <;> rfl
  have hval : ∀ {m : Nat} (a : Fin (m + 1)) (b : Fin m),
      (finSuccAbove a b).val = if b.val < a.val then b.val else b.val + 1 := by
    intro m a b; unfold finSuccAbove; split <;> rfl
  rw [hval, hval, hval, hval, hj', hk']
  repeat (first | split | omega)

/-- Core alternating lemma: if two ADJACENT rows `k` and `k+1` are equal, `det A = 0`. -/
theorem det_eq_zero_of_eq_adj {n : Nat} (A : Mat R n n) (k : Nat) (hk : k + 1 < n)
    (heq : A ⟨k, by omega⟩ = A ⟨k + 1, hk⟩) : det A = CRing.zero := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    by_cases hlast : k + 1 < m
    · -- Both equal rows lie inside `minorLast A j`
      simp only [det]
      rw [← finSum_zero (m + 1)]
      apply finSum_congr; intro j
      have hminor : det (minorLast A j) = CRing.zero := by
        apply ih (minorLast A j) k hlast
        funext c
        exact congrFun heq (finSuccAbove j c)
      rw [hminor, CRing.mul_zero, CRing.mul_zero]
    · -- `k + 1 = m`: the last two rows are equal!
      have hkm : m = k + 1 := by omega
      subst hkm
      let pairs := prodList (finList (k + 2)) (finList (k + 1))
      let term : Fin (k + 2) × Fin (k + 1) → R := fun ⟨j, c⟩ =>
        CRing.mul (signPow ((k + 1) + j.val + k + c.val))
          (CRing.mul (CRing.mul (A (Fin.last (k + 1)) j) (A (Fin.last k).castSucc (finSuccAbove j c)))
            (det (minorLast (minorLast A j) c)))
      have hdet_eq : det A = listSum (pairs.map term) := by
        change finSum (fun j : Fin (k + 2) =>
          CRing.mul (signPow ((k + 1) + j.val))
            (CRing.mul (A (Fin.last (k + 1)) j) (det (minorLast A j)))) = _
        rw [← listSum_finList]
        simp only [pairs, prodList, listSum_flatMap, List.map_map]
        apply listSum_map_congr; intro j _
        change CRing.mul (signPow ((k + 1) + j.val))
          (CRing.mul (A (Fin.last (k + 1)) j)
            (finSum (fun c : Fin (k + 1) =>
              CRing.mul (signPow (k + c.val))
                (CRing.mul (minorLast A j (Fin.last k) c) (det (minorLast (minorLast A j) c)))))) = _
        rw [← listSum_finList, listSum_map_mul_left, listSum_map_mul_left]
        apply listSum_map_congr; intro c _
        dsimp only [term, minorLast, Function.comp_apply]
        have hadd : (k + 1) + j.val + k + c.val = ((k + 1) + j.val) + (k + c.val) := by omega
        rw [hadd, signPow_add ((k + 1) + j.val) (k + c.val)]
        have hreassoc : ∀ (s1 a s2 b d : R),
            CRing.mul s1 (CRing.mul a (CRing.mul s2 (CRing.mul b d))) =
            CRing.mul (CRing.mul s1 s2) (CRing.mul (CRing.mul a b) d) := by
          intro s1 a s2 b d
          rw [← CRing.mul_assoc a s2 (CRing.mul b d), CRing.mul_comm a s2,
              CRing.mul_assoc s2 a (CRing.mul b d), ← CRing.mul_assoc s1 s2,
              ← CRing.mul_assoc a b d]
        exact hreassoc _ _ _ _ _
      rw [hdet_eq]
      let ι : Fin (k + 2) × Fin (k + 1) → Fin (k + 2) × Fin (k + 1) := fun ⟨j, c⟩ =>
        (finSuccAbove j c,
         if h : c.val < j.val then ⟨j.val - 1, by omega⟩ else ⟨j.val, by have := c.isLt; omega⟩)
      have hι1_val : ∀ j : Fin (k + 2), ∀ c : Fin (k + 1),
          (ι (j, c)).1.val = if c.val < j.val then c.val else c.val + 1 := by
        intro j c; dsimp only [ι, finSuccAbove]; split <;> rfl
      have hι2_val : ∀ j : Fin (k + 2), ∀ c : Fin (k + 1),
          (ι (j, c)).2.val = if c.val < j.val then j.val - 1 else j.val := by
        intro j c; dsimp only [ι]; split <;> rfl
      have hι_mem : ∀ p ∈ pairs, ι p ∈ pairs := fun p _ =>
        mem_prodList.mpr ⟨mem_finList _, mem_finList _⟩
      have hι_ne : ∀ p : Fin (k + 2) × Fin (k + 1), ι p ≠ p := by
        intro ⟨j, c⟩ h
        have h1 : finSuccAbove j c = j := congrArg Prod.fst h
        exact finSuccAbove_ne j c h1
      have hι_inv : ∀ p ∈ pairs, ι (ι p) = p := by
        intro ⟨j, c⟩ _
        apply Prod.ext
        · apply Fin.ext
          change (ι (ι (j, c))).1.val = j.val
          rw [hι1_val, hι1_val, hι2_val]
          repeat (first | split | omega)
        · apply Fin.ext
          change (ι (ι (j, c))).2.val = c.val
          rw [hι2_val, hι1_val, hι2_val]
          repeat (first | split | omega)
      have hι_neg : ∀ p ∈ pairs, ι p ≠ p → term (ι p) = CRing.neg (term p) := by
        intro ⟨j, c⟩ _ _
        dsimp only [term]
        have hmin : minorLast (minorLast A (ι (j, c)).1) (ι (j, c)).2 =
                    minorLast (minorLast A j) c := (minorLast_minorLast_symm A j c).symm
        have hback : finSuccAbove (ι (j, c)).1 (ι (j, c)).2 = j := by
          have := congrArg Prod.fst (hι_inv (j, c) (mem_prodList.mpr ⟨mem_finList _, mem_finList _⟩))
          exact this
        rw [hmin, hback]
        have hrow : A (Fin.last (k + 1)) = A (Fin.last k).castSucc := heq.symm
        have hval_mul :
            CRing.mul (A (Fin.last (k + 1)) (finSuccAbove j c)) (A (Fin.last k).castSucc j) =
            CRing.mul (A (Fin.last (k + 1)) j) (A (Fin.last k).castSucc (finSuccAbove j c)) := by
          rw [hrow, CRing.mul_comm]
        change CRing.mul (signPow ((k + 1) + (ι (j, c)).1.val + k + (ι (j, c)).2.val))
          (CRing.mul (CRing.mul (A (Fin.last (k + 1)) (finSuccAbove j c)) (A (Fin.last k).castSucc j))
            (det (minorLast (minorLast A j) c))) = _
        rw [hval_mul]
        have hpar : (ι (j, c)).1.val + (ι (j, c)).2.val =
                    if c.val < j.val then j.val + c.val - 1 else j.val + c.val + 1 := by
          rw [hι1_val, hι2_val]; split <;> omega
        have hsign : signPow (R := R) ((k + 1) + (ι (j, c)).1.val + k + (ι (j, c)).2.val) =
                     CRing.neg (signPow ((k + 1) + j.val + k + c.val)) := by
          have hsum_par : ((k + 1) + (ι (j, c)).1.val + k + (ι (j, c)).2.val) % 2 ≠
                          ((k + 1) + j.val + k + c.val) % 2 := by
            by_cases h : c.val < j.val
            · simp only [h, ↓reduceIte] at hpar; omega
            · simp only [h, ↓reduceIte] at hpar; omega
          unfold signPow
          by_cases h0 : ((k + 1) + j.val + k + c.val) % 2 = 0
          · have h1 : ((k + 1) + (ι (j, c)).1.val + k + (ι (j, c)).2.val) % 2 ≠ 0 := by omega
            simp [h0, h1]
          · have h1 : ((k + 1) + (ι (j, c)).1.val + k + (ι (j, c)).2.val) % 2 = 0 := by omega
            simp [h0, h1, CRing.neg_neg]
        rw [hsign, CRing.neg_mul]
      rw [listSum_involution (nodup_prodList (nodup_finList _) (nodup_finList _)) ι hι_mem hι_inv term hι_neg]
      have hfilt : pairs.filter (fun p => decide (ι p = p)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p _
        simp [hι_ne p]
      rw [hfilt]; rfl

/-- Swap rows `r1` and `r2` of a matrix. -/
def swapRows {m n : Nat} (A : Mat R m n) (r1 r2 : Fin m) : Mat R m n :=
  fun i => if i = r1 then A r2 else if i = r2 then A r1 else A i

theorem det_swap_adj {n : Nat} (A : Mat R n n) (k : Nat) (hk : k + 1 < n) :
    det (swapRows A ⟨k, by omega⟩ ⟨k + 1, hk⟩) = CRing.neg (det A) := by
  let r1 : Fin n := ⟨k, by omega⟩
  let r2 : Fin n := ⟨k + 1, hk⟩
  have hne : r1 ≠ r2 := by intro h; have := congrArg Fin.val h; dsimp [r1, r2] at this; omega
  let sumRow : Fin n → R := fun j => CRing.add (A r1 j) (A r2 j)
  let B := updateRow (updateRow A r1 sumRow) r2 sumRow
  have hB0 : det B = CRing.zero := by
    apply det_eq_zero_of_eq_adj B k hk
    funext j
    simp only [B, updateRow, r1, r2, hne, ↓reduceIte]
  -- Expand `B` bilinearly on rows `r1` and `r2`!
  have hB_exp : det B =
      CRing.add
        (CRing.add (det (updateRow (updateRow A r1 (A r1)) r2 (A r1)))
                   (det (updateRow (updateRow A r1 (A r1)) r2 (A r2))))
        (CRing.add (det (updateRow (updateRow A r1 (A r2)) r2 (A r1)))
                   (det (updateRow (updateRow A r1 (A r2)) r2 (A r2)))) := by
    have hcomm : ∀ v w, updateRow (updateRow A r1 v) r2 w = updateRow (updateRow A r2 w) r1 v := by
      intro v w; funext i j; simp only [updateRow]
      by_cases h1 : i = r1
      · subst h1; simp [hne]
      · simp [h1]
    dsimp only [B, sumRow]
    rw [hcomm, det_updateRow_add, ← hcomm, ← hcomm, det_updateRow_add, det_updateRow_add]
  have h11 : det (updateRow (updateRow A r1 (A r1)) r2 (A r1)) = CRing.zero := by
    apply det_eq_zero_of_eq_adj _ k hk
    funext j; simp only [updateRow, r1, r2, hne, ↓reduceIte]
  have h22 : det (updateRow (updateRow A r1 (A r2)) r2 (A r2)) = CRing.zero := by
    apply det_eq_zero_of_eq_adj _ k hk
    funext j; simp only [updateRow, r1, r2, hne, ↓reduceIte]
  have h12 : updateRow (updateRow A r1 (A r1)) r2 (A r2) = A := by
    rw [updateRow_self, updateRow_self]
  have h21 : updateRow (updateRow A r1 (A r2)) r2 (A r1) = swapRows A r1 r2 := by
    funext i j; simp only [updateRow, swapRows]
    by_cases h2 : i = r2
    · subst h2; simp [Ne.symm hne]
    · by_cases h1 : i = r1
      · subst h1; simp [hne]
      · simp [h1, h2]
  rw [hB0, h11, h22, h12, h21, CRing.zero_add, CRing.add_zero] at hB_exp
  symm
  exact CRing.neg_eq_of_add_eq_zero hB_exp.symm

/-- Reindexing rows of a matrix by a function `f : Fin n → Fin n`. -/
def rowSelect {n : Nat} (f : Fin n → Fin n) (A : Mat R n n) : Mat R n n :=
  fun i j => A (f i) j

omit [CRing R] in
theorem swapRows_eq_rowSelect {n : Nat} (A : Mat R n n) (r1 r2 : Fin n) :
    swapRows A r1 r2 = rowSelect (fun i => if i = r1 then r2 else if i = r2 then r1 else i) A := by
  funext i j; simp only [swapRows, rowSelect]
  by_cases h1 : i = r1
  · simp [h1]
  · by_cases h2 : i = r2
    · subst h2; simp [h1]
    · simp only [h1, h2, ↓reduceIte]

/-- General row swap: swapping any two distinct rows negates `det`. -/
theorem det_swapRows {n : Nat} (A : Mat R n n) (r1 r2 : Fin n) (hne : r1 ≠ r2) :
    det (swapRows A r1 r2) = CRing.neg (det A) := by
  -- WLOG `r1.val < r2.val`
  suffices hlt : ∀ (d : Nat) (A : Mat R n n) (a b : Fin n), b.val = a.val + d + 1 →
      det (swapRows A a b) = CRing.neg (det A) by
    have hval_ne : r1.val ≠ r2.val := fun hv => hne (Fin.ext hv)
    by_cases h : r1.val < r2.val
    · exact hlt (r2.val - r1.val - 1) A r1 r2 (by omega)
    · have hswap_symm : swapRows A r1 r2 = swapRows A r2 r1 := by
        funext i j; simp only [swapRows]
        by_cases h1 : i = r1
        · subst h1; simp [hne]
        · by_cases h2 : i = r2
          · subst h2; simp [Ne.symm hne]
          · simp [h1, h2]
      rw [hswap_symm]
      exact hlt (r1.val - r2.val - 1) A r2 r1 (by omega)
  intro d
  induction d with
  | zero =>
    intro A a b hab
    have ha : a = ⟨a.val, a.isLt⟩ := rfl
    have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext hab
    rw [ha, hb]
    exact det_swap_adj A a.val (by omega)
  | succ d' ih =>
    intro A a b hab
    -- `swap(a, b) = swap(a, b-1) ∘ swap(b-1, b) ∘ swap(a, b-1)`!
    let c : Fin n := ⟨b.val - 1, by omega⟩
    have hcval : c.val = b.val - 1 := rfl
    have hblt : b.val < n := b.isLt
    have hcb : b = ⟨c.val + 1, by omega⟩ := Fin.ext (by show b.val = c.val + 1; omega)
    have hca : c.val = a.val + d' + 1 := by omega
    have hdecomp : swapRows A a b =
        swapRows (swapRows (swapRows A a c) c b) a c := by
      funext i j
      have hac : a ≠ c := by intro h; have := congrArg Fin.val h; omega
      have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; omega
      have hab_ne : a ≠ b := by intro h; have := congrArg Fin.val h; omega
      simp only [swapRows]
      by_cases hia : i = a
      · subst hia
        simp only [↓reduceIte, Ne.symm hab_ne, hbc]
      · by_cases hib : i = b
        · subst hib
          simp only [Ne.symm hab_ne, ↓reduceIte, hbc, Ne.symm hac]
        · by_cases hic : i = c
          · subst hic
            simp only [Ne.symm hac, ↓reduceIte, Ne.symm hbc, hac, hab_ne]
          · simp only [hia, hib, hic, ↓reduceIte]
    rw [hdecomp, ih _ a c hca]
    have hstep : det (swapRows (swapRows A a c) c b) = CRing.neg (det (swapRows A a c)) := by
      rw [hcb]
      exact det_swap_adj (swapRows A a c) c.val (by omega)
    rw [hstep, ih A a c hca, CRing.neg_neg]

/-- If ANY two distinct rows of `A` are equal, `det A = 0` (works in ALL characteristics!). -/
theorem det_eq_zero_of_eq_rows {n : Nat} (A : Mat R n n) (r1 r2 : Fin n)
    (hne : r1 ≠ r2) (heq : A r1 = A r2) : det A = CRing.zero := by
  have hval_ne : r1.val ≠ r2.val := fun hv => hne (Fin.ext hv)
  -- Move the smaller row next to the larger row using one swap!
  suffices hlt : ∀ (a b : Fin n), a.val < b.val → A a = A b → det A = CRing.zero by
    by_cases h : r1.val < r2.val
    · exact hlt r1 r2 h heq
    · exact hlt r2 r1 (by omega) heq.symm
  intro a b hab heq'
  by_cases hadj : b.val = a.val + 1
  · have ha : a = ⟨a.val, a.isLt⟩ := rfl
    have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext hadj
    rw [ha, hb] at heq'
    exact det_eq_zero_of_eq_adj A a.val (by omega) heq'
  · let c : Fin n := ⟨a.val + 1, by omega⟩
    have hcb : c ≠ b := by intro h; have := congrArg Fin.val h; dsimp [c] at this; omega
    have hzero : det (swapRows A c b) = CRing.zero := by
      apply det_eq_zero_of_eq_adj (swapRows A c b) a.val (by omega)
      funext j
      have hac : a ≠ c := by intro h; have := congrArg Fin.val h; dsimp [c] at this; omega
      have hab' : a ≠ b := by intro h; have := congrArg Fin.val h; omega
      simp only [swapRows, hac, hab', ↓reduceIte]
      have h1 : (⟨a.val + 1, by omega⟩ : Fin n) = c := rfl
      rw [h1]; simp only [↓reduceIte]
      exact congrFun heq' j
    rw [det_swapRows A c b hcb] at hzero
    have := congrArg CRing.neg hzero
    rw [CRing.neg_neg, CRing.neg_zero] at this
    exact this

/-! ### Permutations, Inversion Parity, Leibniz Formula, and `det (A * B) = det A * det B` -/

/-- Inversion count of a function `f : Fin n → Fin n`:
    number of pairs `(i, j)` with `i < j` and `f i > f j`. -/
def invCountFn {n : Nat} (f : Fin n → Fin n) : Nat :=
  ((prodList (finList n) (finList n)).filter
    (fun p => decide (p.1.val < p.2.val ∧ (f p.2).val < (f p.1).val))).length

def funSign {n : Nat} (f : Fin n → Fin n) : R :=
  signPow (invCountFn f)

/-- A function `f : Fin n → Fin n` is injective (equivalently a permutation of `Fin n`). -/
def isBij {n : Nat} (f : Fin n → Fin n) : Bool :=
  (finList n).all (fun i => (finList n).all (fun j => decide (f i = f j → i = j)))

theorem isBij_iff {n : Nat} (f : Fin n → Fin n) :
    isBij f = true ↔ ∀ i j : Fin n, f i = f j → i = j := by
  simp only [isBij, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h i j hf; exact h i (mem_finList i) j (mem_finList j) hf
  · intro h i _ j _ hf; exact h i j hf

/-- Adjacent transposition on `Fin n`. -/
def adjSwap {n : Nat} (k : Nat) (hk : k + 1 < n) (i : Fin n) : Fin n :=
  if i.val = k then ⟨k + 1, hk⟩
  else if i.val = k + 1 then ⟨k, by omega⟩
  else i

theorem invCountFn_adjSwap_dec {n : Nat} (f : Fin n → Fin n)
    (k : Nat) (hk : k + 1 < n) (hinv_k : (f ⟨k + 1, hk⟩).val < (f ⟨k, by omega⟩).val) :
    invCountFn (fun i => f (adjSwap k hk i)) + 1 = invCountFn f := by
  let g := fun i : Fin n => f (adjSwap k hk i)
  let s := adjSwap k hk
  have hs_val : ∀ i : Fin n,
      (s i).val = if i.val = k then k + 1 else if i.val = k + 1 then k else i.val := by
    intro i; dsimp only [s, adjSwap]
    by_cases h1 : i.val = k
    · simp [h1]
    · by_cases h2 : i.val = k + 1
      · simp [h2]
      · simp [h1, h2]
  have hs_inv : ∀ i, s (s i) = i := by
    intro i; apply Fin.ext; rw [hs_val, hs_val]
    repeat (first | split | omega)
  have hs_ord : ∀ i j : Fin n, i.val < j.val → ¬ (i.val = k ∧ j.val = k + 1) →
      (s i).val < (s j).val := by
    intro i j hij hnot
    rw [hs_val i, hs_val j]
    repeat (first | split | omega)
  let P := prodList (finList n) (finList n)
  let p0 : Fin n × Fin n := (⟨k, by omega⟩, ⟨k + 1, hk⟩)
  let invF : Fin n × Fin n → Bool := fun p => decide (p.1.val < p.2.val ∧ (f p.2).val < (f p.1).val)
  let invG : Fin n × Fin n → Bool := fun p => decide (p.1.val < p.2.val ∧ (g p.2).val < (g p.1).val)
  have hndP : P.Nodup := nodup_prodList (nodup_finList n) (nodup_finList n)
  have hsp0_1 : (s p0.1).val = k + 1 := by rw [hs_val]; dsimp only [p0]; simp
  have hsp0_2 : (s p0.2).val = k := by
    rw [hs_val]; dsimp only [p0]; split
    · omega
    · simp
  have hlen_eq : ((P.erase p0).filter invG).length = ((P.erase p0).filter invF).length := by
    apply length_eq_of_bij (nodup_filter (hndP.erase p0) invG) (nodup_filter (hndP.erase p0) invF)
      (fun p => (s p.1, s p.2)) (fun p => (s p.1, s p.2))
    · intro ⟨i, j⟩ hm1
      have hm' := List.mem_filter.mp hm1
      have hne0 : (i, j) ≠ p0 := fun heq => not_mem_erase_of_nodup hndP p0 (heq ▸ hm'.1)
      have hcond := of_decide_eq_true hm'.2
      have hnot0 : ¬ (i.val = k ∧ j.val = k + 1) := fun ⟨h1, h2⟩ => hne0 (Prod.ext (Fin.ext h1) (Fin.ext h2))
      have hlt' : (s i).val < (s j).val := hs_ord i j hcond.1 hnot0
      have hnot0' : (s i, s j) ≠ p0 := by
        intro heq
        have h1' : i = s p0.1 := by rw [← congrArg Prod.fst heq, hs_inv]
        have h2' : j = s p0.2 := by rw [← congrArg Prod.snd heq, hs_inv]
        have hi : i.val = k + 1 := by rw [h1']; exact hsp0_1
        have hj : j.val = k := by rw [h2']; exact hsp0_2
        have hlt_ij : i.val < j.val := hcond.1; omega
      exact List.mem_filter.mpr ⟨(List.mem_erase_of_ne hnot0').mpr (mem_prodList.mpr ⟨mem_finList _, mem_finList _⟩),
        decide_eq_true ⟨hlt', hcond.2⟩⟩
    · intro ⟨i, j⟩ hm1
      have hm' := List.mem_filter.mp hm1
      have hne0 : (i, j) ≠ p0 := fun heq => not_mem_erase_of_nodup hndP p0 (heq ▸ hm'.1)
      have hcond := of_decide_eq_true hm'.2
      have hnot0 : ¬ (i.val = k ∧ j.val = k + 1) := fun ⟨h1, h2⟩ => hne0 (Prod.ext (Fin.ext h1) (Fin.ext h2))
      have hlt' : (s i).val < (s j).val := hs_ord i j hcond.1 hnot0
      have hnot0' : (s i, s j) ≠ p0 := by
        intro heq
        have h1' : i = s p0.1 := by rw [← congrArg Prod.fst heq, hs_inv]
        have h2' : j = s p0.2 := by rw [← congrArg Prod.snd heq, hs_inv]
        have hi : i.val = k + 1 := by rw [h1']; exact hsp0_1
        have hj : j.val = k := by rw [h2']; exact hsp0_2
        have hlt_ij : i.val < j.val := hcond.1; omega
      refine List.mem_filter.mpr ⟨(List.mem_erase_of_ne hnot0').mpr (mem_prodList.mpr ⟨mem_finList _, mem_finList _⟩), ?_⟩
      apply decide_eq_true; refine ⟨hlt', ?_⟩
      have hgs1 : g (s i) = f i := by change f (s (s i)) = f i; rw [hs_inv]
      have hgs2 : g (s j) = f j := by change f (s (s j)) = f j; rw [hs_inv]
      change (g (s j)).val < (g (s i)).val
      rw [hgs1, hgs2]; exact hcond.2
    · intro ⟨i, j⟩ _; exact Prod.ext (hs_inv i) (hs_inv j)
    · intro ⟨i, j⟩ _; exact Prod.ext (hs_inv i) (hs_inv j)
  have hlen_filter_erase : ∀ (l : List (Fin n × Fin n)) (pred : Fin n × Fin n → Bool),
      p0 ∈ l → (l.filter pred).length = (if pred p0 then 1 else 0) + ((l.erase p0).filter pred).length := by
    intro l pred hmem
    induction l with
    | nil => cases hmem
    | cons x xs ihx =>
      by_cases hx : x = p0
      · subst hx; simp [List.erase_cons_head, List.filter_cons]; split <;> simp [Nat.add_comm]
      · have hbeq : (x == p0) = false := beq_false_of_ne hx
        have hm' : p0 ∈ xs := by
          rcases List.mem_cons.mp hmem with rfl | hm'
          · exact False.elim (hx rfl)
          · exact hm'
        simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
        split <;> simp [ihx hm'] <;> omega
  have hp0 : p0 ∈ P := mem_prodList.mpr ⟨mem_finList _, mem_finList _⟩
  have hcf := hlen_filter_erase P invF hp0
  have hcg := hlen_filter_erase P invG hp0
  have hfp0 : invF p0 = true := decide_eq_true ⟨by show k < k + 1; omega, hinv_k⟩
  have hg1 : g ⟨k, by omega⟩ = f ⟨k + 1, hk⟩ := by dsimp only [g, adjSwap]; simp
  have hg2 : g ⟨k + 1, hk⟩ = f ⟨k, by omega⟩ := by
    dsimp only [g, adjSwap]
    have hne : ¬ (k + 1 = k) := by omega
    simp only [hne, ↓reduceIte]
  have hgp0 : invG p0 = false := by
    have : invG p0 = decide (k < k + 1 ∧ (f ⟨k, by omega⟩).val < (f ⟨k + 1, hk⟩).val) := by
      dsimp only [invG, p0]; rw [hg1, hg2]
    rw [this]; exact decide_eq_false (by omega)
  change (P.filter invG).length + 1 = (P.filter invF).length
  rw [hcg, hcf, hfp0, hgp0, hlen_eq]
  simp [Nat.add_comm]

/-- Every injective `f : Fin n → Fin n` satisfies `det (rowSelect f B) = funSign f * det B`. -/
theorem det_rowSelect_bij {n : Nat} (f : Fin n → Fin n) (hinj : ∀ i j, f i = f j → i = j)
    (B : Mat R n n) : det (rowSelect f B) = CRing.mul (funSign f) (det B) := by
  -- Strong induction on `invCountFn f`!
  suffices ∀ m (f : Fin n → Fin n), invCountFn f = m → (∀ i j, f i = f j → i = j) →
      det (rowSelect f B) = CRing.mul (funSign f) (det B) by
    exact this (invCountFn f) f rfl hinj
  intro m
  induction m with
  | zero =>
    intro f h0 hinj'
    -- `invCountFn f = 0` + injective implies `f = id`!
    have hmono : ∀ i j : Fin n, i.val < j.val → (f i).val < (f j).val := by
      intro i j hij
      have hnot_gt : ¬ ((f j).val < (f i).val) := by
        intro hgt
        have hmem : (i, j) ∈ (prodList (finList n) (finList n)).filter
            (fun p => decide (p.1.val < p.2.val ∧ (f p.2).val < (f p.1).val)) :=
          List.mem_filter.mpr ⟨mem_prodList.mpr ⟨mem_finList _, mem_finList _⟩,
                               decide_eq_true ⟨hij, hgt⟩⟩
        have hpos := List.length_pos_of_mem hmem
        unfold invCountFn at h0
        omega
      have hne : (f i).val ≠ (f j).val := by
        intro hv; have := hinj' i j (Fin.ext hv); omega
      omega
    have hid : ∀ i : Fin n, f i = i := by
      have hge : ∀ (v : Nat) (hv : v < n), v ≤ (f ⟨v, hv⟩).val := by
        intro v
        induction v with
        | zero => intro _; omega
        | succ u ihu =>
          intro hv
          have h1 := ihu (by omega)
          have h2 := hmono ⟨u, by omega⟩ ⟨u + 1, hv⟩ (by dsimp; omega)
          omega
      have hle : ∀ d (i : Fin n), n - 1 - i.val = d → (f i).val ≤ i.val := by
        intro d
        induction d with
        | zero => intro i hi; have := (f i).isLt; omega
        | succ d' ihd =>
          intro i hi
          have hlt : i.val + 1 < n := by omega
          have h1 := ihd ⟨i.val + 1, hlt⟩ (by show n - 1 - (i.val + 1) = d'; omega)
          have h2 := hmono i ⟨i.val + 1, hlt⟩ (by show i.val < i.val + 1; omega)
          have h1' : (f ⟨i.val + 1, hlt⟩).val ≤ i.val + 1 := h1
          omega
      intro i
      apply Fin.ext
      have h1 := hge i.val i.isLt
      have h2 := hle (n - 1 - i.val) i rfl
      have h3 : (f ⟨i.val, i.isLt⟩).val = (f i).val := rfl
      omega
    have hsel : rowSelect f B = B := by funext i j; simp [rowSelect, hid i]
    rw [hsel]
    simp only [funSign, h0, signPow_zero, CRing.one_mul]
  | succ m' ih =>
    intro f hm hinj'
    have hex_adj : ∃ k : Nat, ∃ hk : k + 1 < n, (f ⟨k + 1, hk⟩).val < (f ⟨k, by omega⟩).val := by
      apply Classical.byContradiction
      intro hno
      have hall : ∀ k (hk : k + 1 < n), (f ⟨k, by omega⟩).val < (f ⟨k + 1, hk⟩).val := by
        intro k hk
        have hle : ¬ ((f ⟨k + 1, hk⟩).val < (f ⟨k, by omega⟩).val) := fun h => hno ⟨k, hk, h⟩
        have hne : (f ⟨k, by omega⟩).val ≠ (f ⟨k + 1, hk⟩).val := by
          intro hv; have := hinj' ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Fin.ext hv)
          have := congrArg Fin.val this; dsimp at this; omega
        omega
      have hmono : ∀ d (i : Fin n) (h : i.val + d < n),
          d > 0 → (f i).val < (f ⟨i.val + d, h⟩).val := by
        intro d
        induction d with
        | zero => intro _ _ hd; omega
        | succ d' ihd =>
          intro i h _
          cases d' with
          | zero => exact hall i.val h
          | succ d'' =>
            have h1 := ihd i (by omega) (by omega)
            have h2 := hall (i.val + d'' + 1) (by omega)
            have hidx : (⟨i.val + (d'' + 1), by omega⟩ : Fin n) = ⟨i.val + d'' + 1, by omega⟩ :=
              Fin.ext (by show i.val + (d'' + 1) = i.val + d'' + 1; omega)
            have hidx2 : (⟨i.val + (d'' + 1 + 1), h⟩ : Fin n) = ⟨i.val + d'' + 1 + 1, by omega⟩ :=
              Fin.ext (by show i.val + (d'' + 1 + 1) = i.val + d'' + 1 + 1; omega)
            rw [hidx] at h1; rw [hidx2]; omega
      have hnil : ((prodList (finList n) (finList n)).filter
          (fun p => decide (p.1.val < p.2.val ∧ (f p.2).val < (f p.1).val))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro ⟨i, j⟩ _
        simp only [decide_eq_true_eq, not_and]
        intro hij
        have hjlt : j.val < n := j.isLt
        have hlt := hmono (j.val - i.val) i (by omega) (by omega)
        have hj : (⟨i.val + (j.val - i.val), by omega⟩ : Fin n) = j := Fin.ext (by show i.val + (j.val - i.val) = j.val; omega)
        rw [hj] at hlt
        omega
      unfold invCountFn at hm
      rw [hnil] at hm
      simp at hm
    rcases hex_adj with ⟨k, hk, hinv_k⟩
    let g := fun i : Fin n => f (adjSwap k hk i)
    have hs_inv : ∀ x : Fin n, adjSwap k hk (adjSwap k hk x) = x := by
      intro x; apply Fin.ext; unfold adjSwap
      by_cases h1 : x.val = k
      · simp [h1]
      · by_cases h2 : x.val = k + 1
        · simp [h2]
        · simp [h1, h2]
    have hginj : ∀ i j, g i = g j → i = j := by
      intro i j hg
      have hs := hinj' _ _ hg
      calc i = adjSwap k hk (adjSwap k hk i) := (hs_inv i).symm
        _ = adjSwap k hk (adjSwap k hk j) := congrArg (adjSwap k hk) hs
        _ = j := hs_inv j
    have hgm : invCountFn g = m' := by
      have hdec := invCountFn_adjSwap_dec f k hk hinv_k
      change invCountFn g + 1 = invCountFn f at hdec
      omega
    have hsw : rowSelect g B = swapRows (rowSelect f B) ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
      funext i j
      simp only [rowSelect, swapRows, g, adjSwap]
      by_cases h1 : i = ⟨k, by omega⟩
      · subst h1; simp only [↓reduceIte]; rfl
      · have h1v : i.val ≠ k := fun hv => h1 (Fin.ext hv)
        by_cases h2 : i = ⟨k + 1, hk⟩
        · subst h2; simp only [h1, h1v, ↓reduceIte]; rfl
        · have h2v : i.val ≠ k + 1 := fun hv => h2 (Fin.ext hv)
          simp only [h1, h1v, h2, h2v, ↓reduceIte]; rfl
    have hdet_g := ih g hgm hginj
    rw [hsw, det_swap_adj] at hdet_g
    have hdet_f : det (rowSelect f B) = CRing.neg (CRing.mul (funSign g) (det B)) := by
      have := congrArg CRing.neg hdet_g
      rw [CRing.neg_neg] at this
      exact this
    rw [hdet_f, ← CRing.neg_mul]
    congr 1
    simp only [funSign, hm, hgm, signPow_succ]

/-- Multilinear expansion of `det (A * B)` over all functions `f : Fin n → Fin n`. -/
theorem det_mul_expand {n : Nat} (A B : Mat R n n) :
    det (matMul A B) =
    listSum ((allFuns n n).map (fun f =>
      CRing.mul (finProd (fun i : Fin n => A i (f i))) (det (rowSelect f B)))) := by
  -- Expand rows `0, 1, ..., r-1` sequentially by induction on `r ≤ n`!
  suffices ∀ (r : Nat) (hr : r ≤ n) (C : Mat R n n),
      det (fun i j => if i.val < r then matMul A B i j else C i j) =
      listSum ((allFuns r n).map (fun f =>
        CRing.mul (finProd (fun i : Fin r => A ⟨i.val, by omega⟩ (f i)))
          (det (fun i j => if h : i.val < r then B (f ⟨i.val, h⟩) j else C i j)))) by
    have h := this n (Nat.le_refl n) (matZero n n)
    have hlhs : (fun i j : Fin n => if i.val < n then matMul A B i j else matZero n n i j) = matMul A B := by
      funext i j; simp [i.isLt]
    rw [hlhs] at h
    rw [h]
    apply listSum_map_congr; intro f _
    congr 1
    apply det_congr; intro i j; simp [i.isLt, rowSelect]
  intro r
  induction r with
  | zero =>
    intro _ C
    simp [allFuns, finProd, CRing.one_mul, CRing.add_zero]
  | succ k ih =>
    intro hk C
    let rk : Fin n := ⟨k, by omega⟩
    let M : Mat R n n := fun i j => if i.val < k then matMul A B i j else C i j
    have hupd : (fun i j => if i.val < k + 1 then matMul A B i j else C i j) =
                updateRow M rk (fun j => finSum (fun t : Fin n => CRing.mul (A rk t) (B t j))) := by
      funext i j
      simp only [updateRow, M, rk, matMul]
      by_cases hi : i = ⟨k, by omega⟩
      · subst hi; simp
      · have hiv : i.val ≠ k := fun hv => hi (Fin.ext hv)
        by_cases hlt : i.val < k
        · have hlt' : i.val < k + 1 := by omega
          simp [hi, hlt, hlt']
        · have hge' : ¬ (i.val < k + 1) := by omega
          simp [hi, hlt, hge']
    rw [hupd, det_updateRow_finSum]
    -- Expand each term using `det_updateRow_smul` and `ih`!
    have hstep : ∀ t : Fin n,
        det (updateRow M rk (fun j => CRing.mul (A rk t) (B t j))) =
        CRing.mul (A rk t)
          (listSum ((allFuns k n).map (fun f =>
            CRing.mul (finProd (fun i : Fin k => A ⟨i.val, by omega⟩ (f i)))
              (det (fun i j =>
                if h : i.val < k then B (f ⟨i.val, h⟩) j
                else if i = rk then B t j else C i j))))) := by
      intro t
      rw [det_updateRow_smul]
      congr 1
      have hupd2 : updateRow M rk (B t) =
          fun i j => if i.val < k then matMul A B i j else (if i = rk then B t j else C i j) := by
        funext i j; simp only [updateRow, M, rk]
        by_cases hi : i = ⟨k, by omega⟩
        · subst hi; simp
        · simp [hi]
      rw [hupd2]
      exact ih (by omega) (fun i j => if i = rk then B t j else C i j)
    rw [finSum_congr hstep, ← listSum_finList]
    -- Now match with `allFuns (k + 1) n = (prodList (allFuns k n) (finList n)).map ...`!
    simp only [allFuns, List.map_map, prodList, listSum_flatMap]
    -- Swap sum over `t ∈ finList n` and `f ∈ allFuns k n`!
    have hswap_list : ∀ {α β : Type} (la : List α) (lb : List β) (F : α → β → R),
        listSum (la.map (fun a => listSum (lb.map (fun b => F a b)))) =
        listSum (lb.map (fun b => listSum (la.map (fun a => F a b)))) := by
      intro α β la lb F
      induction la with
      | nil => simp [listSum_map_zero]
      | cons x xs ihx =>
        simp only [List.map_cons, listSum_cons, ihx, ← listSum_map_add]
    have h1 : listSum ((finList n).map (fun t =>
                CRing.mul (A rk t)
                  (listSum ((allFuns k n).map (fun f =>
                    CRing.mul (finProd (fun i : Fin k => A ⟨i.val, by omega⟩ (f i)))
                      (det (fun i j =>
                        if h : i.val < k then B (f ⟨i.val, h⟩) j
                        else if i = rk then B t j else C i j))))))) =
              listSum ((finList n).map (fun t =>
                listSum ((allFuns k n).map (fun f =>
                  CRing.mul (A rk t)
                    (CRing.mul (finProd (fun i : Fin k => A ⟨i.val, by omega⟩ (f i)))
                      (det (fun i j =>
                        if h : i.val < k then B (f ⟨i.val, h⟩) j
                        else if i = rk then B t j else C i j))))))) := by
      apply listSum_map_congr; intro t _; exact listSum_map_mul_left _ _ _
    rw [h1, hswap_list]
    apply listSum_map_congr; intro f _
    apply listSum_map_congr; intro t _
    dsimp only [Function.comp_apply]
    -- Match `finProd` and the matrix inside `det`!
    have hprod : CRing.mul (A rk t) (finProd (fun i : Fin k => A ⟨i.val, by omega⟩ (f i))) =
                 finProd (fun i : Fin (k + 1) =>
                   A ⟨i.val, by omega⟩ (if h : i.val < k then f ⟨i.val, h⟩ else t)) := by
      simp only [finProd]
      rw [CRing.mul_comm]
      congr 1
      · apply finProd_congr; intro i; simp [i.isLt]
      · have hnot : ¬ ((Fin.last k).val < k) := by simp
        simp only [hnot, ↓reduceDIte]; rfl
    rw [← CRing.mul_assoc, hprod]
    congr 1
    apply det_congr; intro i j
    by_cases hlt : i.val < k
    · have hlt' : i.val < k + 1 := by omega
      simp [hlt, hlt']
    · by_cases hi : i = rk
      · subst hi
        have hlt' : rk.val < k + 1 := by dsimp [rk]; omega
        simp [hlt, hlt', rk]
      · have hge' : ¬ (i.val < k + 1) := by
          have hiv : i.val ≠ k := fun hv => hi (Fin.ext hv); omega
        simp [hlt, hi, hge']

theorem det_id (n : Nat) : det (matId (R := R) n) = CRing.one := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [det, matId]
    rw [finSum_single (Fin.last k)]
    · simp only [↓reduceIte, Fin.val_last]
      have hsp : signPow (R := R) (k + k) = CRing.one := signPow_even (by omega)
      rw [hsp, CRing.one_mul, CRing.one_mul]
      have hmin : minorLast (matId (R := R) (k + 1)) (Fin.last k) = matId k := by
        funext i j
        simp only [minorLast, matId, finSuccAbove, Fin.val_last, j.isLt, ↓reduceIte]
        by_cases h : i = j
        · subst h
          have heq : (i.castSucc : Fin (k + 1)) = ⟨i.val, by omega⟩ := Fin.ext rfl
          simp [heq]
        · have hne : (i.castSucc : Fin (k + 1)) ≠ ⟨j.val, by omega⟩ := by
            intro heq; apply h; exact Fin.ext (by simpa using congrArg Fin.val heq)
          simp [h, hne]
      rw [hmin, ih]
    · intro j hj
      simp only [Ne.symm hj, ↓reduceIte, CRing.zero_mul, CRing.mul_zero]

/-- Leibniz formula for the determinant over all bijections `f ∈ (allFuns n n).filter isBij`. -/
theorem det_eq_leibniz {n : Nat} (A : Mat R n n) :
    det A = listSum (((allFuns n n).filter isBij).map (fun f =>
      CRing.mul (funSign f) (finProd (fun i : Fin n => A i (f i))))) := by
  have h1 := det_mul_expand A (matId n)
  rw [matMul_id_right] at h1
  rw [h1]
  have hdet_id : det (matId (R := R) n) = CRing.one := det_id n
  -- Drop non-injective functions from `allFuns n n`
  have hdrop : ∀ (l : List (Fin n → Fin n)),
      listSum (l.map (fun f => CRing.mul (finProd (fun i => A i (f i))) (det (rowSelect f (matId n))))) =
      listSum ((l.filter isBij).map (fun f => CRing.mul (funSign f) (finProd (fun i => A i (f i))))) := by
    intro l
    induction l with
    | nil => rfl
    | cons f fs ihf =>
      simp only [List.map_cons, listSum_cons, List.filter_cons]
      by_cases hb : isBij f = true
      · simp only [hb, ↓reduceIte, List.map_cons, listSum_cons, ihf]
        congr 1
        rw [det_rowSelect_bij f ((isBij_iff f).mp hb) (matId n), hdet_id, CRing.mul_one, CRing.mul_comm]
      · have hbf : isBij f = false := by cases h : isBij f <;> simp_all
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, ihf]
        have hnot_inj : ¬ (∀ i j : Fin n, f i = f j → i = j) := fun h => hb ((isBij_iff f).mpr h)
        have hex : ∃ i j : Fin n, i ≠ j ∧ f i = f j := by
          apply Classical.byContradiction
          intro hno
          apply hnot_inj
          intro i j hij
          apply Classical.byContradiction
          intro hne
          exact hno ⟨i, j, hne, hij⟩
        rcases hex with ⟨i, j, hne, hij⟩
        have hz : det (rowSelect f (matId (R := R) n)) = CRing.zero :=
          det_eq_zero_of_eq_rows _ i j hne (by funext c; simp [rowSelect, hij])
        rw [hz, CRing.mul_zero, CRing.zero_add]
  exact hdrop (allFuns n n)

/-- Multiplicativity of determinant over any commutative ring `R`: `det (A * B) = det A * det B`. -/
theorem det_mul {n : Nat} (A B : Mat R n n) :
    det (matMul A B) = CRing.mul (det A) (det B) := by
  rw [det_mul_expand A B, det_eq_leibniz A, listSum_map_mul_right]
  have hdrop : ∀ (l : List (Fin n → Fin n)),
      listSum (l.map (fun f => CRing.mul (finProd (fun i => A i (f i))) (det (rowSelect f B)))) =
      listSum ((l.filter isBij).map (fun f =>
        CRing.mul (CRing.mul (funSign f) (finProd (fun i => A i (f i)))) (det B))) := by
    intro l
    induction l with
    | nil => rfl
    | cons f fs ihf =>
      simp only [List.map_cons, listSum_cons, List.filter_cons]
      by_cases hb : isBij f = true
      · simp only [hb, ↓reduceIte, List.map_cons, listSum_cons, ihf]
        congr 1
        rw [det_rowSelect_bij f ((isBij_iff f).mp hb) B,
            ← CRing.mul_assoc, CRing.mul_comm (finProd _) (funSign f)]
      · have hbf : isBij f = false := by cases h : isBij f <;> simp_all
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, ihf]
        have hnot_inj : ¬ (∀ i j : Fin n, f i = f j → i = j) := fun h => hb ((isBij_iff f).mpr h)
        have hex : ∃ i j : Fin n, i ≠ j ∧ f i = f j := by
          apply Classical.byContradiction
          intro hno
          apply hnot_inj; intro i j hij
          apply Classical.byContradiction; intro hne
          exact hno ⟨i, j, hne, hij⟩
        rcases hex with ⟨i, j, hne, hij⟩
        have hz : det (rowSelect f B) = CRing.zero :=
          det_eq_zero_of_eq_rows _ i j hne (by funext c; simp [rowSelect, hij])
        rw [hz, CRing.mul_zero, CRing.zero_add]
  exact hdrop (allFuns n n)

/-- Every injective `f : Fin n → Fin n` is surjective (pigeonhole) and has a two-sided inverse. -/
theorem bij_exists_inv {n : Nat} (f : Fin n → Fin n) (hinj : ∀ i j, f i = f j → i = j) :
    ∃ g : Fin n → Fin n, (∀ i, g (f i) = i) ∧ (∀ j, f (g j) = j) := by
  have hsurj : ∀ y : Fin n, ∃ x : Fin n, f x = y := by
    intro y
    apply Classical.byContradiction
    intro hno
    -- `(finList n).map f` is a `Nodup` list of length `n` whose elements all lie in `(finList n).erase y` (length `n - 1`)!
    let img := (finList n).map f
    have hnd_img : img.Nodup := nodup_map_inj (nodup_finList n) hinj
    have hsub : ∀ z ∈ img, z ∈ (finList n).erase y := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
      have hne : f x ≠ y := fun heq => hno ⟨x, heq⟩
      exact (List.mem_erase_of_ne hne).mpr (mem_finList _)
    -- Standard pigeonhole: `l1.Nodup → (∀ z ∈ l1, z ∈ l2) → l1.length ≤ l2.length`
    have hpigeon : ∀ {α : Type} [DecidableEq α] (l1 l2 : List α),
        l1.Nodup → (∀ z ∈ l1, z ∈ l2) → l1.length ≤ l2.length := by
      intro α _ l1
      induction l1 with
      | nil => intro _ _ _; simp
      | cons a as iha =>
        intro l2 hnd1 hsub1
        have hc := List.nodup_cons.mp hnd1
        have ha : a ∈ l2 := hsub1 a (by simp)
        have hsub' : ∀ z ∈ as, z ∈ l2.erase a := by
          intro z hz
          have hne : z ≠ a := fun heq => hc.1 (heq ▸ hz)
          exact (List.mem_erase_of_ne hne).mpr (hsub1 z (by simp [hz]))
        have hle := iha (l2.erase a) hc.2 hsub'
        have hlen := List.length_erase_of_mem ha
        have hpos := List.length_pos_of_mem ha
        simp only [List.length_cons]; omega
    have hle := hpigeon img ((finList n).erase y) hnd_img hsub
    have h1 : img.length = n := by simp [img, length_finList]
    have h2 : ((finList n).erase y).length = n - 1 := by
      rw [List.length_erase_of_mem (mem_finList y), length_finList]
    have hpos : 0 < n := by have := y.isLt; omega
    omega
  -- Construct `g` deterministically using `List.find?` on `finList n`!
  let g : Fin n → Fin n := fun y =>
    match (finList n).find? (fun x => decide (f x = y)) with
    | some x => x
    | none => y
  have hfg : ∀ y, f (g y) = y := by
    intro y
    dsimp only [g]
    cases hfind : (finList n).find? (fun x => decide (f x = y)) with
    | some x =>
      have hs := List.find?_some hfind
      exact of_decide_eq_true hs
    | none =>
      rcases hsurj y with ⟨x, hx⟩
      have hfalse := List.find?_eq_none.mp hfind x (mem_finList x)
      exact False.elim (hfalse (decide_eq_true hx))
  refine ⟨g, fun i => hinj (g (f i)) i (hfg (f i)), hfg⟩

/-- Canonical inverse of a bijection `f : Fin n → Fin n`. -/
def invFun {n : Nat} (f : Fin n → Fin n) : Fin n → Fin n :=
  fun y =>
    match (finList n).find? (fun x => decide (f x = y)) with
    | some x => x
    | none => y

theorem invFun_spec {n : Nat} (f : Fin n → Fin n) (hinj : ∀ i j, f i = f j → i = j) :
    (∀ i, invFun f (f i) = i) ∧ (∀ j, f (invFun f j) = j) := by
  rcases bij_exists_inv f hinj with ⟨g, _, hfg⟩
  have hright : ∀ j, f (invFun f j) = j := by
    intro j
    unfold invFun
    cases hfind : (finList n).find? (fun x => decide (f x = j)) with
    | some x =>
      have hs := List.find?_some hfind
      exact of_decide_eq_true hs
    | none =>
      have hfalse := List.find?_eq_none.mp hfind (g j) (mem_finList (g j))
      exact False.elim (hfalse (decide_eq_true (hfg j)))
  exact ⟨fun i => hinj _ _ (hright (f i)), hright⟩

theorem invCountFn_invFun {n : Nat} (f : Fin n → Fin n) (hinj : ∀ i j, f i = f j → i = j) :
    invCountFn (invFun f) = invCountFn f := by
  rcases invFun_spec f hinj with ⟨hl, hr⟩
  let P := prodList (finList n) (finList n)
  let hndP := nodup_prodList (nodup_finList n) (nodup_finList n)
  apply length_eq_of_bij
    (nodup_filter hndP (fun p => decide (p.1.val < p.2.val ∧ (invFun f p.2).val < (invFun f p.1).val)))
    (nodup_filter hndP (fun p => decide (p.1.val < p.2.val ∧ (f p.2).val < (f p.1).val)))
    (fun p => (invFun f p.2, invFun f p.1))
    (fun q => (f q.2, f q.1))
  · intro ⟨i, j⟩ hm
    have hcond := of_decide_eq_true (List.mem_filter.mp hm).2
    refine List.mem_filter.mpr ⟨mem_prodList.mpr ⟨mem_finList _, mem_finList _⟩, ?_⟩
    apply decide_eq_true
    rw [hr j, hr i]
    exact ⟨hcond.2, hcond.1⟩
  · intro ⟨a, b⟩ hm
    have hcond := of_decide_eq_true (List.mem_filter.mp hm).2
    refine List.mem_filter.mpr ⟨mem_prodList.mpr ⟨mem_finList _, mem_finList _⟩, ?_⟩
    apply decide_eq_true
    rw [hl b, hl a]
    exact ⟨hcond.2, hcond.1⟩
  · intro ⟨i, j⟩ _; exact Prod.ext (hr i) (hr j)
  · intro ⟨a, b⟩ _; exact Prod.ext (hl a) (hl b)

/-- Determinant of transpose equals determinant: `det Aᵀ = det A`. -/
theorem det_transpose {n : Nat} (A : Mat R n n) : det (matTrans A) = det A := by
  rw [det_eq_leibniz (matTrans A), det_eq_leibniz A]
  let L := (allFuns n n).filter isBij
  have hndL : L.Nodup := nodup_filter (nodup_allFuns n n) isBij
  apply listSum_eq_of_bij hndL hndL invFun invFun
  · intro f hf
    have hinj := (isBij_iff f).mp (List.mem_filter.mp hf).2
    rcases invFun_spec f hinj with ⟨hl, hr⟩
    refine List.mem_filter.mpr ⟨mem_allFuns _, (isBij_iff _).mpr ?_⟩
    intro a b hab
    calc a = f (invFun f a) := (hr a).symm
      _ = f (invFun f b) := congrArg f hab
      _ = b := hr b
  · intro f hf
    have hinj := (isBij_iff f).mp (List.mem_filter.mp hf).2
    rcases invFun_spec f hinj with ⟨hl, hr⟩
    refine List.mem_filter.mpr ⟨mem_allFuns _, (isBij_iff _).mpr ?_⟩
    intro a b hab
    calc a = f (invFun f a) := (hr a).symm
      _ = f (invFun f b) := congrArg f hab
      _ = b := hr b
  · intro f hf
    have hinj := (isBij_iff f).mp (List.mem_filter.mp hf).2
    rcases invFun_spec f hinj with ⟨hl, hr⟩
    have hginj : ∀ a b, invFun f a = invFun f b → a = b := fun a b h => by
      calc a = f (invFun f a) := (hr a).symm
        _ = f (invFun f b) := congrArg f h
        _ = b := hr b
    rcases invFun_spec (invFun f) hginj with ⟨_, hr2⟩
    funext x
    exact hginj _ _ ((hr2 x).trans (hl x).symm)
  · intro f hf
    have hinj := (isBij_iff f).mp (List.mem_filter.mp hf).2
    rcases invFun_spec f hinj with ⟨hl, hr⟩
    have hginj : ∀ a b, invFun f a = invFun f b → a = b := fun a b h => by
      calc a = f (invFun f a) := (hr a).symm
        _ = f (invFun f b) := congrArg f h
        _ = b := hr b
    rcases invFun_spec (invFun f) hginj with ⟨_, hr2⟩
    funext x
    exact hginj _ _ ((hr2 x).trans (hl x).symm)
  · intro f hf
    have hinj := (isBij_iff f).mp (List.mem_filter.mp hf).2
    rcases invFun_spec f hinj with ⟨hl, hr⟩
    congr 1
    · simp only [funSign, invCountFn_invFun f hinj]
    · simp only [matTrans]
      rw [← finProd_bij f (invFun f) hl hr (fun j => A j (invFun f j))]
      apply finProd_congr; intro i; rw [hl i]

/-! ### Block Triangular, Diagonal, Direct Sum, and Scaled Sylvester Identities -/

/-- Determinant of a block upper-triangular matrix `[[A, B], [0, D]]`. -/
theorem det_blockUpper {p q : Nat} (A : Mat R p p) (B : Mat R p q) (D : Mat R q q) :
    det (blockMat A B (matZero q p) D) = CRing.mul (det A) (det D) := by
  induction q with
  | zero =>
    have hD : det D = CRing.one := rfl
    rw [hD, CRing.mul_one]
    apply det_congr; intro i j
    have hi : i.val < p := i.isLt
    have hj : j.val < p := j.isLt
    simp only [blockMat, hi, hj, ↓reduceDIte]
    rfl
  | succ k ih =>
    let M : Mat R (p + (k + 1)) (p + (k + 1)) := blockMat A B (matZero (k + 1) p) D
    have hpk : p.add k = p + k := rfl
    change finSum (fun j : Fin ((p + k) + 1) =>
      CRing.mul (signPow ((p + k) + j.val))
        (CRing.mul (M (Fin.last (p + k)) j) (det (minorLast M j)))) = _
    have hsplit : finSum (fun j : Fin ((p + k) + 1) =>
        CRing.mul (signPow ((p + k) + j.val))
          (CRing.mul (M (Fin.last (p + k)) j) (det (minorLast M j)))) =
        CRing.add
          (finSum (fun j : Fin p =>
            CRing.mul (signPow ((p + k) + j.val))
              (CRing.mul (M (Fin.last (p + k)) ⟨j.val, by have := j.isLt; omega⟩)
                (det (minorLast M ⟨j.val, by have := j.isLt; rw [hpk]; omega⟩)))))
          (finSum (fun j : Fin (k + 1) =>
            CRing.mul (signPow ((p + k) + (p + j.val)))
              (CRing.mul (M (Fin.last (p + k)) ⟨p + j.val, by have := j.isLt; omega⟩)
                (det (minorLast M ⟨p + j.val, by have := j.isLt; rw [hpk]; omega⟩))))) :=
      finSum_append (m := p) (n := k + 1) (fun j : Fin (p + (k + 1)) =>
        CRing.mul (signPow ((p + k) + j.val))
          (CRing.mul (M (Fin.last (p + k)) j) (det (minorLast M j))))
    rw [hsplit]
    have hleft : finSum (fun j : Fin p =>
        CRing.mul (signPow ((p + k) + j.val))
          (CRing.mul (M (Fin.last (p + k)) ⟨j.val, by have := j.isLt; omega⟩)
            (det (minorLast M ⟨j.val, by have := j.isLt; rw [hpk]; omega⟩)))) = CRing.zero := by
      rw [← finSum_zero p]
      apply finSum_congr; intro j
      have hge : ¬ ((Fin.last (p + k)).val < p) := by simp only [Fin.val_last]; omega
      simp only [M, blockMat, hge, j.isLt, ↓reduceDIte, matZero, CRing.zero_mul, CRing.mul_zero]
    rw [hleft, CRing.zero_add]
    change _ = CRing.mul (det A) (finSum (fun j : Fin (k + 1) =>
      CRing.mul (signPow (k + j.val))
        (CRing.mul (D (Fin.last k) j) (det (minorLast D j)))))
    rw [finSum_mul_left]
    apply finSum_congr; intro j
    have hge : ¬ ((Fin.last (p + k)).val < p) := by simp only [Fin.val_last]; omega
    have hgej : ¬ (p + j.val < p) := by omega
    have hsign : signPow (R := R) ((p + k) + (p + j.val)) = signPow (k + j.val) := by
      unfold signPow
      have hmod : ((p + k) + (p + j.val)) % 2 = (k + j.val) % 2 := by omega
      rw [hmod]
    have hval : M (Fin.last (p + k)) ⟨p + j.val, by have := j.isLt; omega⟩ = D (Fin.last k) j := by
      simp only [M, blockMat, hge, hgej, ↓reduceDIte]
      congr 1 <;> exact Fin.ext (by simp)
    have hmin : minorLast M ⟨p + j.val, by have := j.isLt; rw [hpk]; omega⟩ =
                blockMat A (fun r c => B r (finSuccAbove j c)) (matZero k p) (minorLast D j) := by
      funext r c
      simp only [M, minorLast, blockMat, finSuccAbove]
      by_cases hr : r.val < p <;> by_cases hc : c.val < p
      · have hlt : c.val < p + j.val := by omega
        simp only [hr, hc, hlt, ↓reduceDIte, ↓reduceIte, Fin.val_castSucc]
      · simp only [hr, hc, ↓reduceDIte, Fin.val_castSucc]
        by_cases hcj : c.val < p + j.val
        · have hcj' : c.val - p < j.val := by omega
          simp only [hcj, hcj', ↓reduceIte, hc, ↓reduceDIte]
        · have hcj' : ¬ (c.val - p < j.val) := by omega
          have hge' : ¬ (c.val + 1 < p) := by omega
          simp only [hcj, hcj', ↓reduceIte, hge', ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
      · have hlt : c.val < p + j.val := by omega
        simp only [hr, hc, hlt, ↓reduceDIte, ↓reduceIte, Fin.val_castSucc, matZero]
      · simp only [hr, hc, ↓reduceDIte, Fin.val_castSucc]
        by_cases hcj : c.val < p + j.val
        · have hcj' : c.val - p < j.val := by omega
          simp only [hcj, hcj', ↓reduceIte, hc, ↓reduceDIte]
          congr 1
        · have hcj' : ¬ (c.val - p < j.val) := by omega
          have hge' : ¬ (c.val + 1 < p) := by omega
          simp only [hcj, hcj', ↓reduceIte, hge', ↓reduceDIte]
          congr 1
          apply Fin.ext; dsimp; omega
    rw [hsign, hval, hmin, ih (fun r c => B r (finSuccAbove j c)) (minorLast D j)]
    rw [← CRing.mul_assoc (det A), CRing.mul_comm (det A) (signPow _),
        CRing.mul_assoc (signPow _), ← CRing.mul_assoc (det A),
        CRing.mul_comm (det A) (D (Fin.last k) j), CRing.mul_assoc]

/-- Determinant of a block lower-triangular matrix `[[A, 0], [C, D]]`. -/
theorem det_blockLower {p q : Nat} (A : Mat R p p) (C : Mat R q p) (D : Mat R q q) :
    det (blockMat A (matZero p q) C D) = CRing.mul (det A) (det D) := by
  rw [← det_transpose]
  have ht : matTrans (blockMat A (matZero p q) C D) =
            blockMat (matTrans A) (matTrans C) (matZero q p) (matTrans D) := by
    funext i j; simp only [matTrans, blockMat, matZero]
    by_cases hi : i.val < p <;> by_cases hj : j.val < p <;> simp [hi, hj]
  rw [ht, det_blockUpper, det_transpose, det_transpose]

/-- Determinant of a direct sum `blockMat A 0 0 D`. -/
theorem det_directSum {p q : Nat} (A : Mat R p p) (D : Mat R q q) :
    det (blockMat A (matZero p q) (matZero q p) D) = CRing.mul (det A) (det D) :=
  det_blockUpper A (matZero p q) D

/-- Determinant of a diagonal matrix equals the product of its diagonal entries. -/
theorem det_diag {n : Nat} (d : Fin n → R) : det (matDiag d) = finProd d := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [det, matDiag, finProd]
    rw [finSum_single (Fin.last k)]
    · simp only [↓reduceIte, Fin.val_last]
      have heven : (k + k) % 2 = 0 := by omega
      have hsp : signPow (R := R) (k + k) = CRing.one := by unfold signPow; simp [heven]
      rw [hsp, CRing.one_mul, CRing.mul_comm]
      congr 1
      have hmin : minorLast (matDiag d) (Fin.last k) = matDiag (fun i : Fin k => d i.castSucc) := by
        funext i j
        simp only [minorLast, matDiag, finSuccAbove, Fin.val_last, j.isLt, ↓reduceIte]
        by_cases h : i = j
        · subst h
          have heq : (i.castSucc : Fin (k + 1)) = ⟨i.val, by omega⟩ := Fin.ext rfl
          simp [heq]
        · have hne : (i.castSucc : Fin (k + 1)) ≠ ⟨j.val, by omega⟩ := by
            intro heq; apply h; exact Fin.ext (by simpa using congrArg Fin.val heq)
          simp [h, hne]
      rw [hmin, ih]
    · intro j hj
      simp only [Ne.symm hj, ↓reduceIte, CRing.zero_mul, CRing.mul_zero]

theorem det_smul_id (n : Nat) (c : R) :
    det (matSmul c (matId (R := R) n)) = CRing.pow c n := by
  have heq : matSmul c (matId (R := R) n) = matDiag (fun _ : Fin n => c) := by
    funext i j; simp only [matSmul, matId, matDiag]
    by_cases h : i = j
    · simp [h, CRing.mul_one]
    · simp [h, CRing.mul_zero]
  rw [heq, det_diag, finProd_const]

/-- Determinant of a lower-triangular matrix (`A i j = 0` for `i < j`) is the product of its diagonal. -/
theorem det_lowerTriangular {n : Nat} (A : Mat R n n)
    (hlt : ∀ i j : Fin n, i.val < j.val → A i j = CRing.zero) :
    det A = finProd (fun i => A i i) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    -- Expand `Aᵀ` (which is upper triangular? Wait: last row of lower triangular is NOT zero!
    -- Instead, `det A = det Aᵀ`, and the LAST ROW of `Aᵀ` IS zero except at `Fin.last k`!)
    rw [← det_transpose]
    simp only [det, matTrans, finProd]
    rw [finSum_single (Fin.last k)]
    · simp only [Fin.val_last]
      have heven : (k + k) % 2 = 0 := by omega
      have hsp : signPow (R := R) (k + k) = CRing.one := by unfold signPow; simp [heven]
      rw [hsp, CRing.one_mul, CRing.mul_comm]
      congr 1
      have hmin : minorLast (matTrans A) (Fin.last k) =
                  matTrans (fun i j : Fin k => A i.castSucc j.castSucc) := by
        funext i j
        simp only [minorLast, matTrans, finSuccAbove, Fin.val_last, j.isLt, ↓reduceIte]
        rfl
      rw [hmin, det_transpose]
      exact ih (fun i j => A i.castSucc j.castSucc) (fun i j hij => hlt i.castSucc j.castSucc hij)
    · intro j hj
      have hjlt : j.val < k := by
        have := j.isLt; have hne : j.val ≠ k := fun hv => hj (Fin.ext hv); omega
      rw [hlt j (Fin.last k) (by simpa using hjlt), CRing.zero_mul, CRing.mul_zero]

/-- Determinant of an upper-triangular matrix (`A i j = 0` for `j < i`) is the product of its diagonal. -/
theorem det_upperTriangular {n : Nat} (A : Mat R n n)
    (hgt : ∀ i j : Fin n, j.val < i.val → A i j = CRing.zero) :
    det A = finProd (fun i => A i i) := by
  rw [← det_transpose]
  exact det_lowerTriangular (matTrans A) (fun i j hij => hgt j i hij)

/-- Conjugation by a permutation preserves determinant:
    if `e : Fin n → Fin n` is a bijection with inverse `eInv`,
    then `det (fun i j => A (e i) (e j)) = det A`. -/
theorem det_perm_conj {n : Nat} (A : Mat R n n) (e eInv : Fin n → Fin n)
    (hl : ∀ i, eInv (e i) = i) (hr : ∀ j, e (eInv j) = j) :
    det (fun i j => A (e i) (e j)) = det A := by
  let P : Mat R n n := fun i j => if e i = j then CRing.one else CRing.zero
  let PInv : Mat R n n := fun i j => if eInv i = j then CRing.one else CRing.zero
  have hPP : matMul P PInv = matId n := by
    funext i j; simp only [matMul, P, PInv, matId]
    rw [finSum_single (e i)]
    · simp only [↓reduceIte, CRing.one_mul, hl i]
    · intro t ht; simp [Ne.symm ht, CRing.zero_mul]
  have hconj : (fun i j => A (e i) (e j)) = matMul (matMul P A) PInv := by
    funext i j
    simp only [matMul, P, PInv]
    rw [finSum_single (e j)]
    · simp only [hl j, ↓reduceIte, CRing.mul_one]
      rw [finSum_single (e i)]
      · simp [CRing.one_mul]
      · intro t ht; simp [Ne.symm ht, CRing.zero_mul]
    · intro t ht
      have hne : eInv t ≠ j := fun heq => ht (by rw [← heq, hr t])
      simp [hne, CRing.mul_zero]
  rw [hconj, det_mul, det_mul, CRing.mul_assoc, CRing.mul_comm (det A) (det PInv),
      ← CRing.mul_assoc, ← det_mul, hPP, det_id, CRing.one_mul]

/-- Determinant equality between two matrices indexed by `Fin m` and `Fin n` (with `m = n`)
    related by a bijection `e : Fin m → Fin n`. -/
theorem det_eq_of_bij {m n : Nat} (hmn : m = n) (A : Mat R m m) (B : Mat R n n)
    (e : Fin m → Fin n) (eInv : Fin n → Fin m)
    (hl : ∀ i, eInv (e i) = i) (hr : ∀ j, e (eInv j) = j)
    (hAB : ∀ i j, A i j = B (e i) (e j)) : det A = det B := by
  subst hmn
  have hA : A = fun i j => B (e i) (e j) := by funext i j; exact hAB i j
  rw [hA]
  exact det_perm_conj B e eInv hl hr

/-- **Scaled Sylvester Determinant Identity** over ANY commutative ring `R` (ZERO division!):
    `c^p * det (c I_q - Y X) = c^q * det (c I_p - X Y)`. -/
theorem det_scaled_sylvester {p q : Nat} (c : R) (X : Mat R p q) (Y : Mat R q p) :
    CRing.mul (CRing.pow c p) (det (matSub (matSmul c (matId q)) (matMul Y X))) =
    CRing.mul (CRing.pow c q) (det (matSub (matSmul c (matId p)) (matMul X Y))) := by
  let M : Mat R (p + q) (p + q) := blockMat (matId p) X Y (matSmul c (matId q))
  let L : Mat R (p + q) (p + q) := blockMat (matSmul c (matId p)) (matZero p q) (matNeg Y) (matId q)
  have hLM : matMul L M =
      blockMat (matSmul c (matId p)) (matSmul c X) (matZero q p)
               (matSub (matSmul c (matId q)) (matMul Y X)) := by
    rw [blockMat_mul]
    funext i j; simp only [blockMat, matAdd, matSub, matNeg, matSmul, matZero, matId, matMul]
    by_cases hi : i.val < p <;> by_cases hj : j.val < p <;> simp only [hi, hj, ↓reduceDIte]
    · have h0 : finSum (fun t : Fin q => CRing.mul (CRing.zero : R) (Y t ⟨j.val, hj⟩)) = CRing.zero := by
        have hz : ∀ t : Fin q, CRing.mul (CRing.zero : R) (Y t ⟨j.val, hj⟩) = CRing.zero :=
          fun _ => CRing.zero_mul _
        rw [finSum_congr hz, finSum_zero]
      rw [h0, CRing.add_zero, finSum_single ⟨i.val, hi⟩]
      · simp [CRing.mul_one]
      · intro t ht; simp [Ne.symm ht, CRing.mul_zero, CRing.zero_mul]
    · have h0 : finSum (fun t : Fin q => CRing.mul (CRing.zero : R)
          (CRing.mul c (if t = ⟨j.val - p, by omega⟩ then CRing.one else CRing.zero))) = CRing.zero := by
        have hz : ∀ t : Fin q, CRing.mul (CRing.zero : R)
          (CRing.mul c (if t = ⟨j.val - p, by omega⟩ then CRing.one else CRing.zero)) = CRing.zero :=
          fun _ => CRing.zero_mul _
        rw [finSum_congr hz, finSum_zero]
      rw [h0, CRing.add_zero, finSum_single ⟨i.val, hi⟩]
      · simp [CRing.mul_one]
      · intro t ht; simp [Ne.symm ht, CRing.mul_zero, CRing.zero_mul]
    · rw [finSum_single ⟨j.val, hj⟩, finSum_single ⟨i.val - p, by omega⟩]
      · simp [CRing.mul_one, CRing.one_mul, CRing.neg_add_cancel]
      · intro t ht; simp [Ne.symm ht, CRing.zero_mul]
      · intro t ht; simp [ht, CRing.mul_zero]
    · rw [CRing.add_comm]
      unfold CRing.sub
      congr 1
      · rw [finSum_single ⟨i.val - p, by omega⟩]
        · simp [CRing.one_mul]
        · intro t ht; simp [Ne.symm ht, CRing.zero_mul]
      · rw [← finSum_neg]
        apply finSum_congr; intro t; exact CRing.neg_mul _ _
  have hML : matMul M L =
      blockMat (matSub (matSmul c (matId p)) (matMul X Y)) X (matZero q p) (matSmul c (matId q)) := by
    rw [blockMat_mul]
    funext i j; simp only [blockMat, matAdd, matSub, matNeg, matSmul, matZero, matId, matMul]
    by_cases hi : i.val < p <;> by_cases hj : j.val < p <;> simp only [hi, hj, ↓reduceDIte]
    · unfold CRing.sub
      congr 1
      · rw [finSum_single ⟨i.val, hi⟩]
        · simp [CRing.one_mul]
        · intro t ht; simp [Ne.symm ht, CRing.zero_mul]
      · rw [← finSum_neg]
        apply finSum_congr; intro t; exact CRing.mul_neg _ _
    · have h0 : finSum (fun t : Fin p => CRing.mul (if (⟨i.val, hi⟩ : Fin p) = t then (CRing.one : R) else CRing.zero) CRing.zero) = CRing.zero := by
        have hz : ∀ t : Fin p, CRing.mul (if (⟨i.val, hi⟩ : Fin p) = t then (CRing.one : R) else CRing.zero) (CRing.zero : R) = CRing.zero :=
          fun _ => CRing.mul_zero _
        rw [finSum_congr hz, finSum_zero]
      rw [h0, CRing.zero_add, finSum_single ⟨j.val - p, by omega⟩]
      · simp [CRing.mul_one]
      · intro t ht; simp [ht, CRing.mul_zero]
    · rw [finSum_single ⟨j.val, hj⟩, finSum_single ⟨i.val - p, by omega⟩]
      · simp only [↓reduceIte, CRing.mul_one, CRing.mul_neg]
        rw [CRing.mul_comm (Y ⟨i.val - p, by omega⟩ ⟨j.val, hj⟩) c, CRing.add_neg_cancel]
      · intro t ht; simp [Ne.symm ht, CRing.zero_mul, CRing.mul_zero]
      · intro t ht; simp [ht, CRing.mul_zero]
    · have h0 : finSum (fun t : Fin p => CRing.mul (Y ⟨i.val - p, by omega⟩ t) (CRing.zero : R)) = CRing.zero := by
        have hz : ∀ t : Fin p, CRing.mul (Y ⟨i.val - p, by omega⟩ t) (CRing.zero : R) = CRing.zero :=
          fun _ => CRing.mul_zero _
        rw [finSum_congr hz, finSum_zero]
      rw [h0, CRing.zero_add, finSum_single ⟨j.val - p, by omega⟩]
      · simp [CRing.mul_one]
      · intro t ht; simp [ht, CRing.mul_zero]
  have hdet_eq : det (matMul L M) = det (matMul M L) := by
    rw [det_mul, det_mul, CRing.mul_comm]
  rw [hLM, hML, det_blockUpper, det_blockUpper, det_smul_id, det_smul_id,
      CRing.mul_comm _ (CRing.pow c q)] at hdet_eq
  exact hdet_eq

/-- Every lower-triangular matrix over `R` whose diagonal entries satisfy `A i i * A i i = 1`
    (i.e. `±1`) has a right inverse `AInv` over `R` (NO division needed!). -/
theorem exists_inv_lowerTriangular_unitDiag {n : Nat} (A : Mat R n n)
    (hlt : ∀ i j : Fin n, i.val < j.val → A i j = CRing.zero)
    (hdiag : ∀ i : Fin n, CRing.mul (A i i) (A i i) = CRing.one) :
    ∃ AInv : Mat R n n, matMul A AInv = matId n := by
  -- Solve `A * x = e_col` column-by-column by forward substitution (induction on `n`)!
  induction n with
  | zero =>
    refine ⟨matZero 0 0, ?_⟩
    funext i; exact Fin.elim0 i
  | succ k ih =>
    let A0 : Mat R k k := fun i j => A i.castSucc j.castSucc
    rcases ih A0 (fun i j hij => hlt i.castSucc j.castSucc hij) (fun i => hdiag i.castSucc) with ⟨A0Inv, hA0⟩
    let c : Mat R 1 k := fun _ j => A (Fin.last k) j.castSucc
    let d : R := A (Fin.last k) (Fin.last k)
    have hd2 : CRing.mul d d = CRing.one := hdiag (Fin.last k)
    -- `A = [[A0, 0], [c, d]]`, inverse is `[[A0Inv, 0], [-d * c * A0Inv, d]]`!
    let AInv : Mat R (k + 1) (k + 1) :=
      blockMat A0Inv (matZero k 1) (matSmul (CRing.neg d) (matMul c A0Inv)) (fun _ _ => d)
    refine ⟨AInv, ?_⟩
    have hA_blk : A = blockMat A0 (matZero k 1) c (fun _ _ => d) := by
      funext i j; simp only [blockMat, A0, c, d, matZero]
      by_cases hi : i.val < k <;> by_cases hj : j.val < k <;> simp only [hi, hj, ↓reduceDIte]
      · rfl
      · exact hlt i j (by omega)
      · have hil : i = Fin.last k := Fin.ext (by have := i.isLt; simp; omega)
        rw [hil]; rfl
      · have hil : i = Fin.last k := Fin.ext (by have := i.isLt; simp; omega)
        have hjl : j = Fin.last k := Fin.ext (by have := j.isLt; simp; omega)
        rw [hil, hjl]
    rw [hA_blk]
    dsimp only [AInv]
    rw [blockMat_mul]
    funext i j
    simp only [blockMat, matAdd, matId]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k <;> simp only [hi, hj, ↓reduceDIte]
    · have h0 : matMul (matZero (R := R) k 1) (matSmul (CRing.neg d) (matMul c A0Inv)) ⟨i.val, hi⟩ ⟨j.val, hj⟩ = CRing.zero := by
        simp [matMul, matZero, CRing.zero_mul, finSum, CRing.zero_add]
      rw [h0, CRing.add_zero, hA0]
      simp only [matId]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val, hi⟩ : Fin k) ≠ ⟨j.val, hj⟩ := fun h => by
          apply hij; exact Fin.ext (Fin.mk.inj h)
        simp [hij, hne]
    · have hjlt : j.val < k + 1 := j.isLt
      have h1 : matMul A0 (matZero (R := R) k 1) ⟨i.val, hi⟩ ⟨j.val - k, by omega⟩ = CRing.zero := by
        simp [matMul, matZero, CRing.mul_zero, finSum_zero]
      have h2 : matMul (matZero (R := R) k 1) (fun _ _ : Fin 1 => d) ⟨i.val, hi⟩ ⟨j.val - k, by omega⟩ = CRing.zero := by
        simp [matMul, matZero, CRing.zero_mul, finSum, CRing.zero_add]
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      rw [h1, h2, CRing.add_zero]; simp [hne]
    · have hilt : i.val < k + 1 := i.isLt
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      simp only [hne, ↓reduceIte]
      have h2 : matMul (fun _ _ : Fin 1 => d) (matSmul (CRing.neg d) (matMul c A0Inv))
                  ⟨i.val - k, by omega⟩ ⟨j.val, hj⟩ =
                CRing.neg (matMul c A0Inv ⟨i.val - k, by omega⟩ ⟨j.val, hj⟩) := by
        change CRing.add CRing.zero (CRing.mul d (CRing.mul (CRing.neg d) (matMul c A0Inv (Fin.last 0) ⟨j.val, hj⟩))) = _
        rw [CRing.zero_add, ← CRing.mul_assoc, CRing.mul_neg, hd2, CRing.neg_one_mul]
        have h0 : (⟨i.val - k, by omega⟩ : Fin 1) = Fin.last 0 :=
          Fin.ext (by simp only [Fin.val_last]; omega)
        rw [h0]
      rw [h2, CRing.add_neg_cancel]
    · have hil : i = Fin.last k := Fin.ext (by have := i.isLt; simp; omega)
      have hjl : j = Fin.last k := Fin.ext (by have := j.isLt; simp; omega)
      subst hil; subst hjl
      simp only [↓reduceIte]
      have h1 : matMul c (matZero (R := R) k 1) ⟨(Fin.last k).val - k, by omega⟩ ⟨(Fin.last k).val - k, by omega⟩ = CRing.zero := by
        simp [matMul, matZero, CRing.mul_zero, finSum_zero]
      have h2 : matMul (fun _ _ : Fin 1 => d) (fun _ _ : Fin 1 => d)
                  ⟨(Fin.last k).val - k, by omega⟩ ⟨(Fin.last k).val - k, by omega⟩ = CRing.one := by
        simp only [matMul, finSum, CRing.zero_add, hd2]
      rw [h1, h2, CRing.zero_add]

/-! ### Alternating Tridiagonal Matrix Determinant Recurrence -/

/-- The `m × m` tridiagonal matrix with `4` on the diagonal and alternating off-diagonals
    `(-a, -b)` (i.e. `M_{i, i+1} = -a, M_{i+1, i} = -b` when `i` is even,
    and `M_{i, i+1} = -b, M_{i+1, i} = -a` when `i` is odd — in fact ANY off-diagonals
    whose product `M_{i, i+1} * M_{i+1, i} = p` give the EXACT SAME determinant `g_{m+1}(p)`!). -/
def tridiagMat (m : Nat) (diagVal : R) (upper lower : Nat → R) : Mat R m m :=
  fun i j =>
    if i.val = j.val then diagVal
    else if i.val + 1 = j.val then upper i.val
    else if j.val + 1 = i.val then lower j.val
    else CRing.zero

/-- Linear recurrence `g_0 = 0, g_1 = 1, g_{k+2} = d * g_{k+1} - p * g_k`. -/
def tridiagSeq (d p : R) : Nat → R
  | 0 => CRing.zero
  | 1 => CRing.one
  | k + 2 => CRing.sub (CRing.mul d (tridiagSeq d p (k + 1))) (CRing.mul p (tridiagSeq d p k))

/-- Universal tridiagonal determinant theorem:
    if `upper i * lower i = p` for all `i`, then
    `det (tridiagMat m d upper lower) = tridiagSeq d p (m + 1)`. -/
theorem det_tridiag (d p : R) (upper lower : Nat → R)
    (hprod : ∀ i, CRing.mul (upper i) (lower i) = p) :
    ∀ m : Nat, det (tridiagMat m d upper lower) = tridiagSeq d p (m + 1) := by
  intro m
  -- Strong induction on `m`
  suffices ∀ n k, k ≤ n → det (tridiagMat k d upper lower) = tridiagSeq d p (k + 1) from
    this m m (Nat.le_refl m)
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ N ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ k' =>
      cases k' with
      | zero =>
        rw [det_one]
        change (if (0 : Nat) = 0 then d else _) = CRing.sub (CRing.mul d CRing.one) (CRing.mul p CRing.zero)
        simp [CRing.mul_one, CRing.mul_zero, CRing.sub_zero]
      | succ m0 =>
        -- `k = m0 + 2`: expand last row `m0 + 1` (only columns `m0` and `m0 + 1` are nonzero!)
        let M := tridiagMat (m0 + 2) d upper lower
        have hM_last : ∀ j : Fin (m0 + 2),
            j ≠ Fin.last (m0 + 1) → j ≠ (Fin.last m0).castSucc → M (Fin.last (m0 + 1)) j = CRing.zero := by
          intro j h1 h2
          have hv1 : j.val ≠ m0 + 1 := fun hv => h1 (Fin.ext (by simpa using hv))
          have hv2 : j.val ≠ m0 := fun hv => h2 (Fin.ext (by simpa using hv))
          simp only [M, tridiagMat, Fin.val_last]
          have ha : ¬ (m0 + 1 = j.val) := by omega
          have hb : ¬ (m0 + 1 + 1 = j.val) := by omega
          have hc : ¬ (j.val + 1 = m0 + 1) := by omega
          simp only [ha, hb, hc, ↓reduceIte]
        change finSum (fun j : Fin (m0 + 2) =>
          CRing.mul (signPow ((m0 + 1) + j.val)) (CRing.mul (M (Fin.last (m0 + 1)) j) (det (minorLast M j)))) = _
        change CRing.add
          (CRing.add
            (finSum (fun j : Fin m0 =>
              CRing.mul (signPow ((m0 + 1) + j.val))
                (CRing.mul (M (Fin.last (m0 + 1)) j.castSucc.castSucc) (det (minorLast M j.castSucc.castSucc)))))
            (CRing.mul (signPow ((m0 + 1) + m0))
              (CRing.mul (M (Fin.last (m0 + 1)) (Fin.last m0).castSucc) (det (minorLast M (Fin.last m0).castSucc)))))
          (CRing.mul (signPow ((m0 + 1) + (m0 + 1)))
            (CRing.mul (M (Fin.last (m0 + 1)) (Fin.last (m0 + 1))) (det (minorLast M (Fin.last (m0 + 1)))))) = _
        have hrest0 : finSum (fun j : Fin m0 =>
            CRing.mul (signPow (R := R) ((m0 + 1) + j.val))
              (CRing.mul (M (Fin.last (m0 + 1)) j.castSucc.castSucc)
                (det (minorLast M j.castSucc.castSucc)))) = CRing.zero := by
          rw [← finSum_zero m0]
          apply finSum_congr; intro j
          have hz := hM_last j.castSucc.castSucc
            (by intro h; have := congrArg Fin.val h; simp at this; omega)
            (by intro h; have := congrArg Fin.val h; simp at this; omega)
          rw [hz, CRing.zero_mul, CRing.mul_zero]
        rw [hrest0, CRing.zero_add]
        have hsp_even : signPow (R := R) ((m0 + 1) + (m0 + 1)) = CRing.one :=
          signPow_even (by omega)
        have hM_diag : M (Fin.last (m0 + 1)) (Fin.last (m0 + 1)) = d := by
          simp [M, tridiagMat]
        have hmin_last : minorLast M (Fin.last (m0 + 1)) = tridiagMat (m0 + 1) d upper lower := by
          funext i j
          simp only [minorLast, M, tridiagMat, finSuccAbove, Fin.val_last, j.isLt, ↓reduceIte, Fin.val_castSucc]
        have hsp_odd : signPow (R := R) ((m0 + 1) + m0) = CRing.neg CRing.one :=
          signPow_odd (by omega)
        have hM_sub : M (Fin.last (m0 + 1)) (Fin.last m0).castSucc = lower m0 := by
          simp only [M, tridiagMat, Fin.val_last, Fin.val_castSucc]
          have ha : ¬ (m0 + 1 = m0) := by omega
          have hb : ¬ (m0 + 1 + 1 = m0) := by omega
          simp only [ha, hb, ↓reduceIte]
        have hdet_sub : det (minorLast M (Fin.last m0).castSucc) =
                        CRing.mul (upper m0) (det (tridiagMat m0 d upper lower)) := by
          rw [← det_transpose]
          change finSum (fun c : Fin (m0 + 1) =>
            CRing.mul (signPow (m0 + c.val))
              (CRing.mul (matTrans (minorLast M (Fin.last m0).castSucc) (Fin.last m0) c)
                (det (minorLast (matTrans (minorLast M (Fin.last m0).castSucc)) c)))) = _
          rw [finSum_single (Fin.last m0)]
          · simp only [Fin.val_last]
            have hsp0 : signPow (R := R) (m0 + m0) = CRing.one := signPow_even (by omega)
            rw [hsp0, CRing.one_mul]
            have hentry : matTrans (minorLast M (Fin.last m0).castSucc) (Fin.last m0) (Fin.last m0) = upper m0 := by
              simp only [matTrans, minorLast, M, tridiagMat, finSuccAbove, Fin.val_last, Fin.val_castSucc]
              have hnot : ¬ (m0 < m0) := by omega
              have hne : ¬ (m0 = m0 + 1) := by omega
              simp only [hnot, hne, ↓reduceIte]
            have hmin2 : minorLast (matTrans (minorLast M (Fin.last m0).castSucc)) (Fin.last m0) =
                         matTrans (tridiagMat m0 d upper lower) := by
              funext i j
              simp only [minorLast, matTrans, M, tridiagMat, finSuccAbove, Fin.val_last, Fin.val_castSucc,
                         i.isLt, j.isLt, ↓reduceIte]
            rw [hentry, hmin2, det_transpose]
          · intro c hc
            have hclt : c.val < m0 := by
              have := c.isLt; have hne : c.val ≠ m0 := fun hv => hc (Fin.ext (by simpa using hv)); omega
            have hz : matTrans (minorLast M (Fin.last m0).castSucc) (Fin.last m0) c = CRing.zero := by
              simp only [matTrans, minorLast, M, tridiagMat, finSuccAbove, Fin.val_last, Fin.val_castSucc]
              have hnot : ¬ (m0 < m0) := by omega
              simp only [hnot, ↓reduceIte]
              have h1 : ¬ (c.val = m0 + 1) := by omega
              have h2 : ¬ (c.val + 1 = m0 + 1) := by omega
              have h3 : ¬ (m0 + 1 + 1 = c.val) := by omega
              simp only [h1, h2, h3, ↓reduceIte]
            rw [hz, CRing.zero_mul, CRing.mul_zero]
        rw [hsp_even, hM_diag, hmin_last, CRing.one_mul,
            hsp_odd, hM_sub, hdet_sub, CRing.neg_one_mul,
            ← CRing.mul_assoc (lower m0), CRing.mul_comm (lower m0) (upper m0), hprod m0,
            ih (m0 + 1) (by omega), ih m0 (by omega), CRing.add_comm]
        rfl

end MatrixOps

end A400778
