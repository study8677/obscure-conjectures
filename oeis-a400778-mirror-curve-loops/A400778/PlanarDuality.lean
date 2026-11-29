import A400778.KnuthSchur

namespace A400778

/-!
# Link 4: Algebraic Planar Duality over `ℤ` (Zero Division, Zero Topology)

We prove that for all `m, n ≥ 1`:
  `det (evenFullLaplacian m n) = det (oddIntLaplacian m n)`
where `oddIntLaplacian m n` is the `⌊(m-1)(n-1)/2⌋ × ⌊(m-1)(n-1)/2⌋` matrix
with `4` on the diagonal and `-1` for diagonal neighbors `(±1, ±1)` inside
`O_int(m, n) = {(R, C) : 1 ≤ R < m, 1 ≤ C < n, (R + C) % 2 = 1}`.

Combining Links 1–4 yields the **Master Theorem**:
  `(T m n : Int) = (4 : Int) ^ evenIntCount m n * det (oddIntLaplacian m n)`
and immediately the symmetry theorem:
  `T m n = T n m`.
-/

/-! ### Left inverse of lower-triangular `±1`-diagonal matrices over any `CRing` -/

/-- Reversal permutation on `Fin n`: `i ↦ n - 1 - i`. -/
def finRev {n : Nat} (i : Fin n) : Fin n :=
  ⟨n - 1 - i.val, by have := i.isLt; omega⟩

theorem finRev_invol {n : Nat} (i : Fin n) : finRev (finRev i) = i := by
  apply Fin.ext; dsimp only [finRev]; have := i.isLt; omega

/-- Every lower-triangular matrix over `R` whose diagonal entries satisfy `A i i * A i i = 1`
    has a LEFT inverse `AInv` over `R` (`matMul AInv A = matId n`). -/
theorem exists_left_inv_lowerTriangular_unitDiag {R : Type} [CRing R] {n : Nat} (A : Mat R n n)
    (hlt : ∀ i j : Fin n, i.val < j.val → A i j = CRing.zero)
    (hdiag : ∀ i : Fin n, CRing.mul (A i i) (A i i) = CRing.one) :
    ∃ AInv : Mat R n n, matMul AInv A = matId n := by
  -- `A_rev i j = A (finRev j) (finRev i)` is also lower-triangular with `±1` diagonal!
  let Arev : Mat R n n := fun i j => A (finRev j) (finRev i)
  have hlt_rev : ∀ i j : Fin n, i.val < j.val → Arev i j = CRing.zero := by
    intro i j hij
    apply hlt
    dsimp only [finRev]; have := i.isLt; have := j.isLt; omega
  have hdiag_rev : ∀ i : Fin n, CRing.mul (Arev i i) (Arev i i) = CRing.one :=
    fun i => hdiag (finRev i)
  rcases exists_inv_lowerTriangular_unitDiag Arev hlt_rev hdiag_rev with ⟨B, hAB⟩
  let AInv : Mat R n n := fun i j => B (finRev j) (finRev i)
  refine ⟨AInv, ?_⟩
  funext i j
  have hEntry := congrFun (congrFun hAB (finRev j)) (finRev i)
  -- `(AInv * A) i j = ∑_t B (finRev t) (finRev i) * A t j`
  -- Reindex `t ↦ finRev t` and use commutativity of `R`: equals `(Arev * B) (finRev j) (finRev i)`!
  have hsum : matMul AInv A i j = matMul Arev B (finRev j) (finRev i) := by
    unfold matMul
    rw [← finSum_bij finRev finRev finRev_invol finRev_invol (fun s => CRing.mul (Arev (finRev j) s) (B s (finRev i)))]
    apply finSum_congr; intro t
    dsimp only [AInv, Arev]
    rw [finRev_invol t, finRev_invol j, CRing.mul_comm]
  rw [hsum, hEntry]
  unfold matId
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
  · have hne : finRev j ≠ finRev i := fun h => by
      have := congrArg finRev h; rw [finRev_invol, finRev_invol] at this; exact hij this.symm
    rw [ite_eq_right hne, ite_eq_right hij]

/-! ### Generic insertion sort by a total transitive comparator -/

def insSorted {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insSorted le x ys

def insSortBy {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insSorted le x (insSortBy le xs)

theorem mem_insSorted {α : Type} (le : α → α → Bool) (x z : α) (l : List α) :
    z ∈ insSorted le x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insSorted]
  | cons y ys ih =>
    unfold insSorted
    cases le x y
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      constructor
      · intro h; rcases h with rfl | rfl | hmem
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)
      · intro h; rcases h with rfl | rfl | hmem
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)
    · simp only [↓reduceIte, List.mem_cons]

theorem mem_insSortBy {α : Type} (le : α → α → Bool) (z : α) (l : List α) :
    z ∈ insSortBy le l ↔ z ∈ l := by
  induction l with
  | nil => simp [insSortBy]
  | cons x xs ih =>
    unfold insSortBy; rw [mem_insSorted, ih]; simp

theorem length_insSorted {α : Type} (le : α → α → Bool) (x : α) (l : List α) :
    (insSorted le x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    unfold insSorted; cases le x y <;> simp [ih]

theorem length_insSortBy {α : Type} (le : α → α → Bool) (l : List α) :
    (insSortBy le l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold insSortBy; rw [length_insSorted, ih]; rfl

theorem nodup_insSorted {α : Type} (le : α → α → Bool) {x : α} {l : List α}
    (hx : x ∉ l) (hl : l.Nodup) : (insSorted le x l).Nodup := by
  induction l with
  | nil => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | cons y ys ih =>
    have ⟨hy, hys⟩ := List.nodup_cons.mp hl
    have hxy : x ≠ y := fun h => hx (by simp [h])
    have hxys : x ∉ ys := fun h => hx (by simp [h])
    unfold insSorted
    cases le x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply List.nodup_cons.mpr
      refine ⟨fun hmem => ?_, ih hxys hys⟩
      rcases (mem_insSorted le x y ys).mp hmem with h1 | h2
      · exact hxy h1.symm
      · exact hy h2
    · simp only [↓reduceIte]
      exact List.nodup_cons.mpr ⟨hx, hl⟩

theorem nodup_insSortBy {α : Type} (le : α → α → Bool) {l : List α} (hl : l.Nodup) :
    (insSortBy le l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hl
    unfold insSortBy
    apply nodup_insSorted le _ (ih hxs)
    intro hmem; exact hx ((mem_insSortBy le x xs).mp hmem)

/-- Pairwise sortedness predicate on a list. -/
def isSorted {α : Type} (le : α → α → Bool) : List α → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, le x y = true) ∧ isSorted le xs

theorem isSorted_insSorted {α : Type} (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (x : α) {l : List α} (hl : isSorted le l) : isSorted le (insSorted le x l) := by
  induction l with
  | nil => exact ⟨fun _ h => (by cases h), trivial⟩
  | cons y ys ih =>
    rcases hl with ⟨hy_all, hys⟩
    unfold insSorted
    cases hxy : le x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hyx : le y x = true := by
        rcases htotal x y with h1 | h2
        · rw [hxy] at h1; cases h1
        · exact h2
      refine ⟨fun z hz => ?_, ih hys⟩
      rcases (mem_insSorted le x z ys).mp hz with rfl | hmem
      · exact hyx
      · exact hy_all z hmem
    · simp only [↓reduceIte]
      refine ⟨fun z hz => ?_, ⟨hy_all, hys⟩⟩
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hxy
      · exact htrans x y z hxy (hy_all z hmem)

theorem isSorted_insSortBy {α : Type} (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (l : List α) : isSorted le (insSortBy le l) := by
  induction l with
  | nil => trivial
  | cons x xs ih => exact isSorted_insSorted le htrans htotal x ih

theorem isSorted_getElem_lt {α : Type} {le : α → α → Bool} {l : List α}
    (hs : isSorted le l) {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    le l[i] l[j] = true := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    rcases hs with ⟨hx_all, hxs⟩
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hj' : j' < xs.length := by simp at hj; omega
        exact hx_all (xs[j']'hj') (List.getElem_mem hj')
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih hxs (by simp at hi; omega) (by simp at hj; omega) (by omega)

/-! ### Internal Odd Vertices `O_int(m, n)` and `oddIntLaplacian m n` -/

/-- Predicate for internal odd-parity grid corners `O_int(m, n)`. -/
def isOddInt (m n : Nat) (v : Fin (gridN m n)) : Bool :=
  let R := gridR m n v.castSucc
  let C := gridC m n v.castSucc
  decide (0 < R ∧ R < m ∧ 0 < C ∧ C < n ∧ (R + C) % 2 = 1)

/-- Canonical list of internal odd-parity corners `O_int(m, n)`. -/
def oddIntList (m n : Nat) : List (Fin (gridN m n)) :=
  (finList (gridN m n)).filter (isOddInt m n)

theorem nodup_oddIntList (m n : Nat) : (oddIntList m n).Nodup :=
  nodup_filter (nodup_finList _) _

theorem mem_oddIntList (m n : Nat) (v : Fin (gridN m n)) :
    v ∈ oddIntList m n ↔
    0 < gridR m n v.castSucc ∧ gridR m n v.castSucc < m ∧
    0 < gridC m n v.castSucc ∧ gridC m n v.castSucc < n ∧
    (gridR m n v.castSucc + gridC m n v.castSucc) % 2 = 1 := by
  unfold oddIntList isOddInt
  rw [List.mem_filter]
  exact ⟨fun h => of_decide_eq_true h.2, fun h => ⟨mem_finList v, decide_eq_true h⟩⟩

/-- Odd-interior grounded Laplacian `L_O(m, n)`:
    `4` on the diagonal, `-1` between diagonal neighbors `(±1, ±1)` inside `O_int(m, n)`. -/
def oddIntLaplacian (m n : Nat) : Mat Int (oddIntList m n).length (oddIntList m n).length :=
  fun i j =>
    let vi := (oddIntList m n)[i]
    let vj := (oddIntList m n)[j]
    let Ri := gridR m n vi.castSucc; let Ci := gridC m n vi.castSucc
    let Rj := gridR m n vj.castSucc; let Cj := gridC m n vj.castSucc
    if i = j then 4
    else if (Ri + 1 = Rj ∨ Rj + 1 = Ri) ∧ (Ci + 1 = Cj ∨ Cj + 1 = Ci) then -1
    else 0

/-! ### 1D Separation-of-Variables Sum Lemmas -/

def indAdj (X x : Nat) : Int :=
  if x = X ∨ x + 1 = X then 1 else 0

def sgnAdj (X x : Nat) : Int :=
  if x = X then -1 else if x + 1 = X then 1 else 0

theorem sum_indAdj_indAdj (M X Y : Nat) (hM : 1 ≤ M) (hX : X ≤ M) (hY : Y ≤ M) :
    finSum (R := Int) (fun x : Fin M => indAdj X x.val * indAdj Y x.val) =
    if X = Y then (if 0 < X ∧ X < M then 2 else 1)
    else if X + 1 = Y ∨ Y + 1 = X then 1
    else 0 := by
  by_cases hXY : X = Y
  · subst hXY
    rw [ite_eq_left rfl]
    by_cases hInt : 0 < X ∧ X < M
    · rw [ite_eq_left hInt]
      have hterm : ∀ x : Fin M, indAdj X x.val * indAdj X x.val =
          CRing.add (if x = ⟨X - 1, by omega⟩ then (1 : Int) else 0)
                    (if x = ⟨X, hInt.2⟩ then (1 : Int) else 0) := by
        intro x; unfold indAdj
        by_cases h1 : x.val = X - 1
        · have heq : x = ⟨X - 1, by omega⟩ := Fin.ext h1
          have hne : x ≠ ⟨X, hInt.2⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          rw [ite_eq_left (Or.inr (by omega)), ite_eq_left heq, ite_eq_right hne]; rfl
        · by_cases h2 : x.val = X
          · have heq : x = ⟨X, hInt.2⟩ := Fin.ext h2
            have hne : x ≠ ⟨X - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            rw [ite_eq_left (Or.inl h2), ite_eq_right hne, ite_eq_left heq]; rfl
          · have hne1 : x ≠ ⟨X - 1, by omega⟩ := fun h => h1 (congrArg Fin.val h)
            have hne2 : x ≠ ⟨X, hInt.2⟩ := fun h => h2 (congrArg Fin.val h)
            rw [ite_eq_right (by omega), ite_eq_right hne1, ite_eq_right hne2]; rfl
      rw [finSum_congr hterm, finSum_add, finSum_single ⟨X - 1, by omega⟩, finSum_single ⟨X, hInt.2⟩]
      · simp only [↓reduceIte]; rfl
      · intro t ht; rw [ite_eq_right ht]; rfl
      · intro t ht; rw [ite_eq_right ht]; rfl
    · rw [ite_eq_right hInt]
      by_cases hX0 : X = 0
      · subst hX0
        rw [finSum_single (⟨0, by omega⟩ : Fin M)]
        · unfold indAdj; simp
        · intro t ht; unfold indAdj
          have hne : t.val ≠ 0 := fun h => ht (Fin.ext h)
          rw [ite_eq_right (by omega)]; rfl
      · have hXM : X = M := by omega
        rw [hXM]
        rw [finSum_single (⟨M - 1, by omega⟩ : Fin M)]
        · unfold indAdj; rw [ite_eq_left (Or.inr (show M - 1 + 1 = M by omega))]; rfl
        · intro t ht; unfold indAdj
          have hne : t.val ≠ M - 1 := fun h => ht (Fin.ext h)
          have := t.isLt
          rw [ite_eq_right (by omega)]; rfl
  · rw [ite_eq_right hXY]
    by_cases hadj : X + 1 = Y ∨ Y + 1 = X
    · rw [ite_eq_left hadj]
      let x0 : Nat := if X + 1 = Y then X else Y
      have hx0_lt : x0 < M := by dsimp only [x0]; rcases hadj with h1 | h2 <;> split <;> omega
      rw [finSum_single (⟨x0, hx0_lt⟩ : Fin M)]
      · unfold indAdj
        have h1 : x0 = X ∨ x0 + 1 = X := by dsimp only [x0]; rcases hadj with h | h <;> split <;> omega
        have h2 : x0 = Y ∨ x0 + 1 = Y := by dsimp only [x0]; rcases hadj with h | h <;> split <;> omega
        rw [ite_eq_left h1, ite_eq_left h2]; rfl
      · intro t ht
        have hne : t.val ≠ x0 := fun h => ht (Fin.ext h)
        unfold indAdj
        by_cases h1 : t.val = X ∨ t.val + 1 = X
        · have h2 : ¬(t.val = Y ∨ t.val + 1 = Y) := by
            dsimp only [x0] at hne; rcases hadj with h | h <;> split at hne <;> omega
          rw [ite_eq_left h1, ite_eq_right h2]; rfl
        · rw [ite_eq_right h1]; exact Int.zero_mul _
    · rw [ite_eq_right hadj]
      change finSum (R := Int) _ = (CRing.zero : Int)
      rw [← finSum_zero M]
      apply finSum_congr; intro x; unfold indAdj
      by_cases h1 : x.val = X ∨ x.val + 1 = X
      · have h2 : ¬(x.val = Y ∨ x.val + 1 = Y) := by omega
        rw [ite_eq_left h1, ite_eq_right h2]; rfl
      · rw [ite_eq_right h1]; exact Int.zero_mul _

theorem sum_sgnAdj_sgnAdj (M X Y : Nat) (hM : 1 ≤ M) (hX : X ≤ M) (hY : Y ≤ M) :
    finSum (R := Int) (fun x : Fin M => sgnAdj X x.val * sgnAdj Y x.val) =
    if X = Y then (if 0 < X ∧ X < M then 2 else 1)
    else if X + 1 = Y ∨ Y + 1 = X then -1
    else 0 := by
  by_cases hXY : X = Y
  · subst hXY
    rw [ite_eq_left rfl]
    by_cases hInt : 0 < X ∧ X < M
    · rw [ite_eq_left hInt]
      have hterm : ∀ x : Fin M, sgnAdj X x.val * sgnAdj X x.val =
          CRing.add (if x = ⟨X - 1, by omega⟩ then (1 : Int) else 0)
                    (if x = ⟨X, hInt.2⟩ then (1 : Int) else 0) := by
        intro x; unfold sgnAdj
        by_cases h1 : x.val = X - 1
        · have heq : x = ⟨X - 1, by omega⟩ := Fin.ext h1
          have hne : x ≠ ⟨X, hInt.2⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left heq, ite_eq_right hne]; rfl
        · by_cases h2 : x.val = X
          · have heq : x = ⟨X, hInt.2⟩ := Fin.ext h2
            have hne : x ≠ ⟨X - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            rw [ite_eq_left h2, ite_eq_right hne, ite_eq_left heq]; rfl
          · have hne1 : x ≠ ⟨X - 1, by omega⟩ := fun h => h1 (congrArg Fin.val h)
            have hne2 : x ≠ ⟨X, hInt.2⟩ := fun h => h2 (congrArg Fin.val h)
            rw [ite_eq_right h2, ite_eq_right (by omega), ite_eq_right hne1, ite_eq_right hne2]; rfl
      rw [finSum_congr hterm, finSum_add, finSum_single ⟨X - 1, by omega⟩, finSum_single ⟨X, hInt.2⟩]
      · simp only [↓reduceIte]; rfl
      · intro t ht; rw [ite_eq_right ht]; rfl
      · intro t ht; rw [ite_eq_right ht]; rfl
    · rw [ite_eq_right hInt]
      by_cases hX0 : X = 0
      · subst hX0
        rw [finSum_single (⟨0, by omega⟩ : Fin M)]
        · unfold sgnAdj; simp
        · intro t ht; unfold sgnAdj
          have hne : t.val ≠ 0 := fun h => ht (Fin.ext h)
          rw [ite_eq_right hne, ite_eq_right (by omega)]; rfl
      · have hXM : X = M := by omega
        rw [hXM]
        rw [finSum_single (⟨M - 1, by omega⟩ : Fin M)]
        · unfold sgnAdj; rw [ite_eq_right (show M - 1 ≠ M by omega), ite_eq_left (show M - 1 + 1 = M by omega)]; rfl
        · intro t ht; unfold sgnAdj
          have hne : t.val ≠ M - 1 := fun h => ht (Fin.ext h)
          have := t.isLt
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  · rw [ite_eq_right hXY]
    by_cases hadj : X + 1 = Y ∨ Y + 1 = X
    · rw [ite_eq_left hadj]
      let x0 : Nat := if X + 1 = Y then X else Y
      have hx0_lt : x0 < M := by dsimp only [x0]; rcases hadj with h1 | h2 <;> split <;> omega
      rw [finSum_single (⟨x0, hx0_lt⟩ : Fin M)]
      · unfold sgnAdj
        rcases hadj with h | h
        · have hx0 : x0 = X := ite_eq_left h
          change (if x0 = X then (-1 : Int) else if x0 + 1 = X then 1 else 0) *
                 (if x0 = Y then (-1 : Int) else if x0 + 1 = Y then 1 else 0) = -1
          rw [hx0, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left h]; rfl
        · have hx0 : x0 = Y := ite_eq_right (by omega)
          change (if x0 = X then (-1 : Int) else if x0 + 1 = X then 1 else 0) *
                 (if x0 = Y then (-1 : Int) else if x0 + 1 = Y then 1 else 0) = -1
          rw [hx0, ite_eq_right (by omega), ite_eq_left h, ite_eq_left rfl]; rfl
      · intro t ht
        have hne : t.val ≠ x0 := fun h => ht (Fin.ext h)
        unfold sgnAdj
        by_cases h1 : t.val = X ∨ t.val + 1 = X
        · have h2a : t.val ≠ Y := by dsimp only [x0] at hne; rcases hadj with h | h <;> split at hne <;> omega
          have h2b : t.val + 1 ≠ Y := by dsimp only [x0] at hne; rcases hadj with h | h <;> split at hne <;> omega
          rw [ite_eq_right h2a, ite_eq_right h2b]; exact Int.mul_zero _
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact Int.zero_mul _
    · rw [ite_eq_right hadj]
      change finSum (R := Int) _ = (CRing.zero : Int)
      rw [← finSum_zero M]
      apply finSum_congr; intro x; unfold sgnAdj
      by_cases h1 : x.val = X ∨ x.val + 1 = X
      · rw [ite_eq_right (by omega : x.val ≠ Y), ite_eq_right (by omega : x.val + 1 ≠ Y)]; exact Int.mul_zero _
      · rw [ite_eq_right (by omega : x.val ≠ X), ite_eq_right (by omega : x.val + 1 ≠ X)]; exact Int.zero_mul _

/-- When `0 < Y < M` and `|X - Y| ≠ 1`, `∑_{x=0}^{M-1} indAdj X x * sgnAdj Y x = 0`! -/
theorem sum_indAdj_sgnAdj_eq_zero (M X Y : Nat) (hY0 : 0 < Y) (hYM : Y < M)
    (hnotAdj : ¬(X + 1 = Y ∨ Y + 1 = X)) :
    finSum (R := Int) (fun x : Fin M => indAdj X x.val * sgnAdj Y x.val) = 0 := by
  by_cases hXY : X = Y
  · subst hXY
    have hterm : ∀ x : Fin M, indAdj X x.val * sgnAdj X x.val =
        CRing.add (if x = ⟨X - 1, by omega⟩ then (1 : Int) else 0)
                  (if x = ⟨X, hYM⟩ then (-1 : Int) else 0) := by
      intro x; unfold indAdj sgnAdj
      by_cases h1 : x.val = X - 1
      · have heq : x = ⟨X - 1, by omega⟩ := Fin.ext h1
        have hne : x ≠ ⟨X, hYM⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        rw [ite_eq_left (Or.inr (by omega)), ite_eq_right (by omega), ite_eq_left (by omega),
            ite_eq_left heq, ite_eq_right hne]; rfl
      · by_cases h2 : x.val = X
        · have heq : x = ⟨X, hYM⟩ := Fin.ext h2
          have hne : x ≠ ⟨X - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          rw [ite_eq_left (Or.inl h2), ite_eq_left h2, ite_eq_right hne, ite_eq_left heq]; rfl
        · have hne1 : x ≠ ⟨X - 1, by omega⟩ := fun h => h1 (congrArg Fin.val h)
          have hne2 : x ≠ ⟨X, hYM⟩ := fun h => h2 (congrArg Fin.val h)
          rw [ite_eq_right (by omega), ite_eq_right hne1, ite_eq_right hne2]; exact Int.zero_mul _
    rw [finSum_congr hterm, finSum_add, finSum_single ⟨X - 1, by omega⟩, finSum_single ⟨X, hYM⟩]
    · simp only [↓reduceIte]; rfl
    · intro t ht; rw [ite_eq_right ht]; rfl
    · intro t ht; rw [ite_eq_right ht]; rfl
  · change finSum (R := Int) _ = (CRing.zero : Int)
    rw [← finSum_zero M]
    apply finSum_congr; intro x; unfold indAdj sgnAdj
    by_cases h1 : x.val = X ∨ x.val + 1 = X
    · rw [ite_eq_right (by omega : x.val ≠ Y), ite_eq_right (by omega : x.val + 1 ≠ Y)]; exact Int.mul_zero _
    · rw [ite_eq_right h1]; exact Int.zero_mul _

/-! ### Sorted Lists, Square Partition `(S, S̄)`, and Signed Incidence Matrices -/

/-- Priority function `ρ(R, C) = 2 * (R + C) + (if R = 0 ∨ C = 0 then 1 else 0)`. -/
def evenRho (R C : Nat) : Nat :=
  2 * (R + C) + if R = 0 ∨ C = 0 then 1 else 0

/-- Comparator sorting `evenList m n` in DECREASING order of `evenRho`. -/
def evenLe (m n : Nat) (u v : Fin (gridN m n)) : Bool :=
  decide (evenRho (gridR m n v.castSucc) (gridC m n v.castSucc) ≤
          evenRho (gridR m n u.castSucc) (gridC m n u.castSucc))

/-- Comparator sorting `oddIntList m n` in INCREASING order of `R + C`. -/
def oddLe (m n : Nat) (u v : Fin (gridN m n)) : Bool :=
  decide (gridR m n u.castSucc + gridC m n u.castSucc ≤
          gridR m n v.castSucc + gridC m n v.castSucc)

def evenSorted (m n : Nat) : List (Fin (gridN m n)) :=
  insSortBy (evenLe m n) (evenList m n)

def oddSorted (m n : Nat) : List (Fin (gridN m n)) :=
  insSortBy (oddLe m n) (oddIntList m n)

theorem nodup_evenSorted (m n : Nat) : (evenSorted m n).Nodup :=
  nodup_insSortBy _ (nodup_evenList m n)

theorem nodup_oddSorted (m n : Nat) : (oddSorted m n).Nodup :=
  nodup_insSortBy _ (nodup_oddIntList m n)

theorem length_evenSorted (m n : Nat) : (evenSorted m n).length = (evenList m n).length :=
  length_insSortBy _ _

theorem length_oddSorted (m n : Nat) : (oddSorted m n).length = (oddIntList m n).length :=
  length_insSortBy _ _

theorem evenSorted_getElem_even (m n : Nat) (i : Fin (evenSorted m n).length) :
    (gridR m n ((evenSorted m n)[i]).castSucc + gridC m n ((evenSorted m n)[i]).castSucc) % 2 = 0 := by
  have hmem : (evenSorted m n)[i] ∈ evenList m n :=
    (mem_insSortBy _ _ _).mp (List.getElem_mem i.isLt)
  exact of_decide_eq_true ((mem_evenList m n _).mp hmem)

theorem evenSorted_getElem_ne_zero (m n : Nat) (i : Fin (evenSorted m n).length) :
    ¬(gridR m n ((evenSorted m n)[i]).castSucc = 0 ∧ gridC m n ((evenSorted m n)[i]).castSucc = 0) := by
  intro ⟨hR, hC⟩
  let u := (evenSorted m n)[i]
  have h1 := gridV_reconstruct m n u.castSucc
  have h2 : gridV m n (gridR m n u.castSucc) (gridC m n u.castSucc)
      (gridRC_bounds m n u.castSucc).1 (gridRC_bounds m n u.castSucc).2 =
      gridV m n 0 0 (Nat.zero_le m) (Nat.zero_le n) := gridV_eq_of_eq m n hR hC
  rw [h2, gridV_zero] at h1
  have := congrArg Fin.val h1; simp at this; have := u.isLt; omega

theorem oddSorted_getElem_spec (m n : Nat) (i : Fin (oddSorted m n).length) :
    0 < gridR m n ((oddSorted m n)[i]).castSucc ∧
    gridR m n ((oddSorted m n)[i]).castSucc < m ∧
    0 < gridC m n ((oddSorted m n)[i]).castSucc ∧
    gridC m n ((oddSorted m n)[i]).castSucc < n ∧
    (gridR m n ((oddSorted m n)[i]).castSucc + gridC m n ((oddSorted m n)[i]).castSucc) % 2 = 1 := by
  have hmem : (oddSorted m n)[i] ∈ oddIntList m n :=
    (mem_insSortBy _ _ _).mp (List.getElem_mem i.isLt)
  exact (mem_oddIntList m n _).mp hmem

theorem evenSorted_rho_antitone (m n : Nat) {i j : Fin (evenSorted m n).length} (hij : i.val < j.val) :
    evenRho (gridR m n ((evenSorted m n)[j]).castSucc) (gridC m n ((evenSorted m n)[j]).castSucc) ≤
    evenRho (gridR m n ((evenSorted m n)[i]).castSucc) (gridC m n ((evenSorted m n)[i]).castSucc) := by
  have hs := isSorted_insSortBy (evenLe m n)
    (fun a b c hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
    (fun a b => by
      by_cases h : evenRho (gridR m n b.castSucc) (gridC m n b.castSucc) ≤
                   evenRho (gridR m n a.castSucc) (gridC m n a.castSucc)
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr (decide_eq_true (by omega)))
    (evenList m n)
  exact of_decide_eq_true (isSorted_getElem_lt hs i.isLt j.isLt hij)

theorem oddSorted_sum_monotone (m n : Nat) {i j : Fin (oddSorted m n).length} (hij : i.val < j.val) :
    gridR m n ((oddSorted m n)[i]).castSucc + gridC m n ((oddSorted m n)[i]).castSucc ≤
    gridR m n ((oddSorted m n)[j]).castSucc + gridC m n ((oddSorted m n)[j]).castSucc := by
  have hs := isSorted_insSortBy (oddLe m n)
    (fun a b c hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by
      by_cases h : gridR m n a.castSucc + gridC m n a.castSucc ≤
                   gridR m n b.castSucc + gridC m n b.castSucc
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr (decide_eq_true (by omega)))
    (oddIntList m n)
  exact of_decide_eq_true (isSorted_getElem_lt hs i.isLt j.isLt hij)

/-- Bijection `E' → S` mapping an even non-root corner `(R, C)` to its paired square `(r, c) ∈ S`. -/
def sqOfEvenR (R C : Nat) : Nat :=
  if 0 < R ∧ 0 < C then R - 1 else if R = 0 then 0 else R - 1

def sqOfEvenC (R C : Nat) : Nat :=
  if 0 < R ∧ 0 < C then C - 1 else if R = 0 then C - 1 else 0

/-- Signed incidence entry `bE(R, C, r, c) = indAdj R r * sgnAdj C c`. -/
def bE (R C r c : Nat) : Int :=
  indAdj R r * sgnAdj C c

/-- Signed incidence entry `bO(R, C, r, c) = sgnAdj R r * indAdj C c`. -/
def bO (R C r c : Nat) : Int :=
  sgnAdj R r * indAdj C c

/-- Partition sum over all `m * n` unit squares split into `S` (indexed by `evenSorted`) and
    `S̄` (indexed by `oddSorted`). -/
theorem sum_squares_partition (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (f : Nat → Nat → Int) :
    CRing.add
      (finSum (R := Int) (fun j : Fin (evenSorted m n).length =>
        let u := (evenSorted m n)[j]
        f (sqOfEvenR (gridR m n u.castSucc) (gridC m n u.castSucc))
          (sqOfEvenC (gridR m n u.castSucc) (gridC m n u.castSucc))))
      (finSum (R := Int) (fun j : Fin (oddSorted m n).length =>
        let v := (oddSorted m n)[j]
        f (gridR m n v.castSucc) (gridC m n v.castSucc))) =
    finSum (R := Int) (fun r : Fin m => finSum (R := Int) (fun c : Fin n => f r.val c.val)) := by
  let nE := (evenSorted m n).length
  let kO := (oddSorted m n).length
  let sqE : Fin nE → Fin m × Fin n := fun j =>
    let u := (evenSorted m n)[j]
    let R := gridR m n u.castSucc
    let C := gridC m n u.castSucc
    have hRb := (gridRC_bounds m n u.castSucc).1
    have hCb := (gridRC_bounds m n u.castSucc).2
    have hne0 := evenSorted_getElem_ne_zero m n j
    (⟨sqOfEvenR R C, by
        dsimp only [sqOfEvenR]
        by_cases h1 : 0 < R ∧ 0 < C
        · rw [ite_eq_left h1]; omega
        · rw [ite_eq_right h1]
          by_cases hR0 : R = 0
          · rw [ite_eq_left hR0]; omega
          · rw [ite_eq_right hR0]; omega⟩,
     ⟨sqOfEvenC R C, by
        dsimp only [sqOfEvenC]
        by_cases h1 : 0 < R ∧ 0 < C
        · rw [ite_eq_left h1]; omega
        · rw [ite_eq_right h1]
          by_cases hR0 : R = 0
          · rw [ite_eq_left hR0]; omega
          · rw [ite_eq_right hR0]; omega⟩)
  let sqO : Fin kO → Fin m × Fin n := fun j =>
    let v := (oddSorted m n)[j]
    have hs := oddSorted_getElem_spec m n j
    (⟨gridR m n v.castSucc, hs.2.1⟩, ⟨gridC m n v.castSucc, hs.2.2.2.1⟩)
  -- Helper: `sqE` is injective and NEVER hits `S̄ = {(r, c) : 0 < r ∧ 0 < c ∧ (r + c) % 2 = 1}`!
  have hsqE_not_Sbar : ∀ j : Fin nE,
      ¬(0 < (sqE j).1.val ∧ 0 < (sqE j).2.val ∧ ((sqE j).1.val + (sqE j).2.val) % 2 = 1) := by
    intro j
    dsimp only [sqE, sqOfEvenR, sqOfEvenC]
    have hev := evenSorted_getElem_even m n j
    have hne0 := evenSorted_getElem_ne_zero m n j
    by_cases h1 : 0 < gridR m n ((evenSorted m n)[j]).castSucc ∧ 0 < gridC m n ((evenSorted m n)[j]).castSucc
    · rw [ite_eq_left h1, ite_eq_left h1]; omega
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases hR0 : gridR m n ((evenSorted m n)[j]).castSucc = 0
      · rw [ite_eq_left hR0, ite_eq_left hR0]; omega
      · rw [ite_eq_right hR0, ite_eq_right hR0]; omega
  have hsqE_inj : ∀ j1 j2 : Fin nE, sqE j1 = sqE j2 → j1 = j2 := by
    intro j1 j2 heq
    have hR_eq : (sqE j1).1.val = (sqE j2).1.val := congrArg (fun p => p.1.val) heq
    have hC_eq : (sqE j1).2.val = (sqE j2).2.val := congrArg (fun p => p.2.val) heq
    dsimp only [sqE, sqOfEvenR, sqOfEvenC] at hR_eq hC_eq
    have hev1 := evenSorted_getElem_even m n j1
    have hev2 := evenSorted_getElem_even m n j2
    have hne1 := evenSorted_getElem_ne_zero m n j1
    have hne2 := evenSorted_getElem_ne_zero m n j2
    let R1 := gridR m n ((evenSorted m n)[j1]).castSucc
    let C1 := gridC m n ((evenSorted m n)[j1]).castSucc
    let R2 := gridR m n ((evenSorted m n)[j2]).castSucc
    let C2 := gridC m n ((evenSorted m n)[j2]).castSucc
    have hRC : R1 = R2 ∧ C1 = C2 := by
      by_cases ha : 0 < R1 ∧ 0 < C1 <;> by_cases hb : 0 < R2 ∧ 0 < C2
      · rw [ite_eq_left ha, ite_eq_left hb] at hR_eq hC_eq; omega
      · rw [ite_eq_left ha, ite_eq_right hb] at hR_eq hC_eq
        by_cases hR2 : R2 = 0
        · rw [ite_eq_left hR2] at hR_eq hC_eq; omega
        · rw [ite_eq_right hR2] at hR_eq hC_eq; omega
      · rw [ite_eq_right ha, ite_eq_left hb] at hR_eq hC_eq
        by_cases hR1 : R1 = 0
        · rw [ite_eq_left hR1] at hR_eq hC_eq; omega
        · rw [ite_eq_right hR1] at hR_eq hC_eq; omega
      · rw [ite_eq_right ha, ite_eq_right hb] at hR_eq hC_eq
        by_cases hR1 : R1 = 0 <;> by_cases hR2 : R2 = 0
        · rw [ite_eq_left hR1, ite_eq_left hR2] at hR_eq hC_eq; omega
        · rw [ite_eq_left hR1, ite_eq_right hR2] at hR_eq hC_eq; omega
        · rw [ite_eq_right hR1, ite_eq_left hR2] at hR_eq hC_eq; omega
        · rw [ite_eq_right hR1, ite_eq_right hR2] at hR_eq hC_eq; omega
    have hu_eq : (evenSorted m n)[j1] = (evenSorted m n)[j2] := by
      apply Fin.ext
      change ((evenSorted m n)[j1]).castSucc.val = ((evenSorted m n)[j2]).castSucc.val
      rw [← gridV_reconstruct m n ((evenSorted m n)[j1]).castSucc,
          ← gridV_reconstruct m n ((evenSorted m n)[j2]).castSucc]
      exact congrArg Fin.val (gridV_eq_of_eq m n hRC.1 hRC.2)
    exact Fin.ext (list_nodup_getElem_inj (nodup_evenSorted m n) j1.isLt j2.isLt hu_eq)
  have hsqO_inj : ∀ j1 j2 : Fin kO, sqO j1 = sqO j2 → j1 = j2 := by
    intro j1 j2 heq
    have hR_eq : gridR m n ((oddSorted m n)[j1]).castSucc = gridR m n ((oddSorted m n)[j2]).castSucc :=
      congrArg (fun p => p.1.val) heq
    have hC_eq : gridC m n ((oddSorted m n)[j1]).castSucc = gridC m n ((oddSorted m n)[j2]).castSucc :=
      congrArg (fun p => p.2.val) heq
    have hv_eq : (oddSorted m n)[j1] = (oddSorted m n)[j2] := by
      apply Fin.ext
      change ((oddSorted m n)[j1]).castSucc.val = ((oddSorted m n)[j2]).castSucc.val
      rw [← gridV_reconstruct m n ((oddSorted m n)[j1]).castSucc,
          ← gridV_reconstruct m n ((oddSorted m n)[j2]).castSucc]
      exact congrArg Fin.val (gridV_eq_of_eq m n hR_eq hC_eq)
    exact Fin.ext (list_nodup_getElem_inj (nodup_oddSorted m n) j1.isLt j2.isLt hv_eq)
  -- Express LHS as `listSum ((lS ++ lSbar).map (fun p => f p.1.val p.2.val))`!
  let lS := (finList nE).map sqE
  let lSbar := (finList kO).map sqO
  let lAll := prodList (finList m) (finList n)
  have hlhs : CRing.add
      (finSum (R := Int) (fun j : Fin nE => f (sqE j).1.val (sqE j).2.val))
      (finSum (R := Int) (fun j : Fin kO => f (sqO j).1.val (sqO j).2.val)) =
      listSum ((lS ++ lSbar).map (fun p => f p.1.val p.2.val)) := by
    rw [List.map_append, listSum_append, List.map_map, List.map_map, listSum_finList, listSum_finList]
    rfl
  have hrhs : finSum (R := Int) (fun r : Fin m => finSum (R := Int) (fun c : Fin n => f r.val c.val)) =
      listSum (lAll.map (fun p => f p.1.val p.2.val)) := by
    dsimp only [lAll, prodList]
    rw [listSum_flatMap]
    rw [← listSum_finList]
    congr 1; apply List.map_congr_left; intro r _
    rw [List.map_map, listSum_finList]; rfl
  change CRing.add
      (finSum (R := Int) (fun j : Fin nE => f (sqE j).1.val (sqE j).2.val))
      (finSum (R := Int) (fun j : Fin kO => f (sqO j).1.val (sqO j).2.val)) = _
  rw [hlhs, hrhs]
  -- Prove `lS ++ lSbar` is `Nodup` and has the EXACT same elements as `lAll`, then apply `listSum_eq_of_bij` with `id`!
  have hnd_union : (lS ++ lSbar).Nodup := by
    rw [List.nodup_append]
    refine ⟨nodup_map_inj (nodup_finList nE) hsqE_inj,
            nodup_map_inj (nodup_finList kO) hsqO_inj, ?_⟩
    intro p hpE q hpO hpq
    subst hpq
    rcases List.mem_map.mp hpE with ⟨jE, _, rfl⟩
    rcases List.mem_map.mp hpO with ⟨jO, _, hEq⟩
    have hs := oddSorted_getElem_spec m n jO
    apply hsqE_not_Sbar jE
    rw [← hEq]
    exact ⟨hs.1, hs.2.2.1, hs.2.2.2.2⟩
  have hmem_all : ∀ p : Fin m × Fin n, p ∈ lS ++ lSbar := by
    intro ⟨r, c⟩
    rw [List.mem_append]
    by_cases hSbar : 0 < r.val ∧ 0 < c.val ∧ (r.val + c.val) % 2 = 1
    · right
      have hne0 : ¬(r.val = 0 ∧ c.val = 0) := by omega
      have hlt : (gridV m n r.val c.val (by have := r.isLt; omega) (by have := c.isLt; omega)).val < gridN m n := by
        unfold gridV; rw [ite_eq_right hne0]; dsimp only
        have h1 : r.val * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) (by have := r.isLt; omega)
        have h2 : (m + 1) * (n + 1) = m * (n + 1) + (n + 1) := Nat.add_one_mul m (n + 1)
        have h3 := gridN_succ m n
        have h4 : 1 * (n + 1) ≤ r.val * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
        rw [Nat.one_mul] at h4; have := c.isLt; omega
      let v : Fin (gridN m n) := ⟨(gridV m n r.val c.val (by have := r.isLt; omega) (by have := c.isLt; omega)).val, hlt⟩
      have hv_cast : v.castSucc = gridV m n r.val c.val (by have := r.isLt; omega) (by have := c.isLt; omega) := Fin.ext rfl
      have hd := gridV_decode m n r.val c.val (by have := r.isLt; omega) (by have := c.isLt; omega)
      have hv_mem : v ∈ oddSorted m n := by
        rw [oddSorted, mem_insSortBy, mem_oddIntList, hv_cast, hd.1, hd.2]
        exact ⟨hSbar.1, r.isLt, hSbar.2.1, c.isLt, hSbar.2.2⟩
      rcases List.getElem_of_mem hv_mem with ⟨idx, hidx, heq⟩
      exact List.mem_map.mpr ⟨(⟨idx, hidx⟩ : Fin kO), mem_finList _, Prod.ext
        (Fin.ext (by change gridR m n ((oddSorted m n)[idx]'hidx).castSucc = r.val; rw [heq, hv_cast]; exact hd.1))
        (Fin.ext (by change gridC m n ((oddSorted m n)[idx]'hidx).castSucc = c.val; rw [heq, hv_cast]; exact hd.2))⟩
    · left
      let R := if (r.val + c.val) % 2 = 0 then r.val + 1 else if r.val = 0 then 0 else r.val + 1
      let C := if (r.val + c.val) % 2 = 0 then c.val + 1 else if r.val = 0 then c.val + 1 else 0
      have hRle : R ≤ m := by
        dsimp only [R]; have := r.isLt
        by_cases h0 : (r.val + c.val) % 2 = 0
        · rw [ite_eq_left h0]; omega
        · rw [ite_eq_right h0]; by_cases hr0 : r.val = 0 <;> simp [hr0] <;> omega
      have hCle : C ≤ n := by
        dsimp only [C]; have := c.isLt
        by_cases h0 : (r.val + c.val) % 2 = 0
        · rw [ite_eq_left h0]; omega
        · rw [ite_eq_right h0]; by_cases hr0 : r.val = 0 <;> simp [hr0] <;> omega
      have hRC_ev : (R + C) % 2 = 0 := by
        dsimp only [R, C]
        by_cases h0 : (r.val + c.val) % 2 = 0
        · rw [ite_eq_left h0, ite_eq_left h0]; omega
        · rw [ite_eq_right h0, ite_eq_right h0]
          by_cases hr0 : r.val = 0
          · rw [ite_eq_left hr0, ite_eq_left hr0]; omega
          · rw [ite_eq_right hr0, ite_eq_right hr0]; omega
      have hne0 : ¬(R = 0 ∧ C = 0) := by
        dsimp only [R, C]
        by_cases h0 : (r.val + c.val) % 2 = 0
        · rw [ite_eq_left h0, ite_eq_left h0]; omega
        · rw [ite_eq_right h0, ite_eq_right h0]
          by_cases hr0 : r.val = 0
          · rw [ite_eq_left hr0, ite_eq_left hr0]; omega
          · rw [ite_eq_right hr0, ite_eq_right hr0]; omega
      have hlt : (gridV m n R C hRle hCle).val < gridN m n := by
        unfold gridV; rw [ite_eq_right hne0]; dsimp only
        have h1 : R * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) hRle
        have h2 : (m + 1) * (n + 1) = m * (n + 1) + (n + 1) := Nat.add_one_mul m (n + 1)
        have h3 := gridN_succ m n
        have hpos : 1 ≤ R * (n + 1) + C := by
          by_cases hR0 : R = 0
          · have : C ≠ 0 := fun hc => hne0 ⟨hR0, hc⟩; omega
          · have hmul : 1 * (n + 1) ≤ R * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
            rw [Nat.one_mul] at hmul; omega
        omega
      let u : Fin (gridN m n) := ⟨(gridV m n R C hRle hCle).val, hlt⟩
      have hu_cast : u.castSucc = gridV m n R C hRle hCle := Fin.ext rfl
      have hd := gridV_decode m n R C hRle hCle
      have hu_mem : u ∈ evenSorted m n := by
        rw [evenSorted, mem_insSortBy, mem_evenList]; unfold isEvenGrid
        rw [hu_cast, hd.1, hd.2]; exact decide_eq_true hRC_ev
      rcases List.getElem_of_mem hu_mem with ⟨idx, hidx, heq⟩
      refine List.mem_map.mpr ⟨(⟨idx, hidx⟩ : Fin nE), mem_finList _, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · change sqOfEvenR (gridR m n ((evenSorted m n)[idx]'hidx).castSucc)
                         (gridC m n ((evenSorted m n)[idx]'hidx).castSucc) = r.val
        rw [heq, hu_cast, hd.1, hd.2]
        dsimp only [sqOfEvenR, R, C]
        by_cases h0 : (r.val + c.val) % 2 = 0
        · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left (by omega : 0 < r.val + 1 ∧ 0 < c.val + 1)]; omega
        · rw [ite_eq_right h0, ite_eq_right h0]
          by_cases hr0 : r.val = 0
          · rw [ite_eq_left hr0, ite_eq_left hr0, ite_eq_right (by omega), ite_eq_left rfl]; omega
          · rw [ite_eq_right hr0, ite_eq_right hr0, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      · change sqOfEvenC (gridR m n ((evenSorted m n)[idx]'hidx).castSucc)
                         (gridC m n ((evenSorted m n)[idx]'hidx).castSucc) = c.val
        rw [heq, hu_cast, hd.1, hd.2]
        dsimp only [sqOfEvenC, R, C]
        by_cases h0 : (r.val + c.val) % 2 = 0
        · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left (by omega : 0 < r.val + 1 ∧ 0 < c.val + 1)]; omega
        · rw [ite_eq_right h0, ite_eq_right h0]
          by_cases hr0 : r.val = 0
          · rw [ite_eq_left hr0, ite_eq_left hr0, ite_eq_right (by omega), ite_eq_left rfl]; omega
          · rw [ite_eq_right hr0, ite_eq_right hr0, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  exact listSum_eq_of_bij hnd_union (nodup_prodList (nodup_finList m) (nodup_finList n))
    id id (fun p _ => mem_prodList.mpr ⟨mem_finList _, mem_finList _⟩)
    (fun p _ => hmem_all p) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun p => f p.1.val p.2.val) (fun p => f p.1.val p.2.val) (fun _ _ => rfl)

/-! ### Link 4 Main Theorem: `det (evenFullLaplacian m n) = det (oddIntLaplacian m n)` -/

theorem det_evenFull_eq_det_oddInt (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    det (evenFullLaplacian m n) = det (oddIntLaplacian m n) := by
  let nE := (evenSorted m n).length
  let kO := (oddSorted m n).length
  -- Define sorted Laplacians `L_E_s` and `L_O_s`!
  let L_E_s : Mat Int nE nE := fun i j =>
    let ui := (evenSorted m n)[i]; let uj := (evenSorted m n)[j]
    let Ri := gridR m n ui.castSucc; let Ci := gridC m n ui.castSucc
    let Rj := gridR m n uj.castSucc; let Cj := gridC m n uj.castSucc
    if i = j then (evenFullDeg m n Ri Ci : Int)
    else if (Ri + 1 = Rj ∨ Rj + 1 = Ri) ∧ (Ci + 1 = Cj ∨ Cj + 1 = Ci) then -1
    else 0
  let L_O_s : Mat Int kO kO := fun i j =>
    let vi := (oddSorted m n)[i]; let vj := (oddSorted m n)[j]
    let Ri := gridR m n vi.castSucc; let Ci := gridC m n vi.castSucc
    let Rj := gridR m n vj.castSucc; let Cj := gridC m n vj.castSucc
    if i = j then 4
    else if (Ri + 1 = Rj ∨ Rj + 1 = Ri) ∧ (Ci + 1 = Cj ∨ Cj + 1 = Ci) then -1
    else 0
  -- Step 1: Reindex `evenFullLaplacian ↔ L_E_s` and `oddIntLaplacian ↔ L_O_s` via `det_eq_of_bij`!
  have hdet_E_reindex : det (evenFullLaplacian m n) = det L_E_s := by
    let findIdxE : Fin (gridN m n) → Fin nE := fun v =>
      match (finList nE).find? (fun k => decide ((evenSorted m n)[k] = v)) with
      | some k => k
      | none => ⟨0, by
          -- `evenSorted m n` is non-empty since `(1, 1)` is even and `1 ≤ m, 1 ≤ n`!
          have h11_ne0 : ¬(1 = 0 ∧ 1 = 0) := by omega
          have h11_lt : (gridV m n 1 1 hm hn).val < gridN m n := by
            unfold gridV; rw [ite_eq_right h11_ne0]; dsimp only
            have h1 : 1 * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) hm
            have h2 : (m + 1) * (n + 1) = m * (n + 1) + (n + 1) := Nat.add_one_mul m (n + 1)
            have h3 := gridN_succ m n; omega
          let u11 : Fin (gridN m n) := ⟨(gridV m n 1 1 hm hn).val, h11_lt⟩
          have hu11_mem : u11 ∈ evenSorted m n := by
            rw [evenSorted, mem_insSortBy, mem_evenList]; unfold isEvenGrid
            have hc : u11.castSucc = gridV m n 1 1 hm hn := Fin.ext rfl
            have hd := gridV_decode m n 1 1 hm hn
            rw [hc, hd.1, hd.2]; decide
          cases he : evenSorted m n with
          | nil => rw [he] at hu11_mem; cases hu11_mem
          | cons _ _ => simp [nE, he]⟩
    let fwd : Fin (evenList m n).length → Fin nE := fun i => findIdxE ((evenList m n)[i])
    have hfwd_spec : ∀ i : Fin (evenList m n).length, (evenSorted m n)[fwd i] = (evenList m n)[i] := by
      intro i
      have hmem : (evenList m n)[i] ∈ evenSorted m n :=
        (mem_insSortBy _ _ _).mpr (List.getElem_mem i.isLt)
      rcases List.getElem_of_mem hmem with ⟨k, hk, heq⟩
      have hfind_eq : ∃ j : Fin nE, (finList nE).find? (fun x => decide ((evenSorted m n)[x] = (evenList m n)[i])) = some j ∧
          (evenSorted m n)[j] = (evenList m n)[i] := by
        cases hfind : (finList nE).find? (fun x => decide ((evenSorted m n)[x] = (evenList m n)[i])) with
        | none =>
          have hnone := List.find?_eq_none.mp hfind ⟨k, hk⟩ (mem_finList _)
          exact False.elim (hnone (decide_eq_true heq))
        | some j =>
          have hsome : decide ((evenSorted m n)[j] = (evenList m n)[i]) = true :=
            List.find?_some (p := fun x => decide ((evenSorted m n)[x] = (evenList m n)[i])) hfind
          exact ⟨j, rfl, of_decide_eq_true hsome⟩
      rcases hfind_eq with ⟨j, hj_find, hj_eq⟩
      have hfwd_j : fwd i = j := by dsimp only [fwd, findIdxE]; rw [hj_find]
      exact (congrArg (fun x => (evenSorted m n)[x]) hfwd_j).trans hj_eq
    have hfwd_inj : ∀ i1 i2, fwd i1 = fwd i2 → i1 = i2 := by
      intro i1 i2 h
      have h1 := hfwd_spec i1; have h2 := hfwd_spec i2
      have h12 : (evenSorted m n)[fwd i1] = (evenSorted m n)[fwd i2] := congrArg (fun k => (evenSorted m n)[k]) h
      exact evenList_getElem_inj m n (h1.symm.trans (h12.trans h2))
    have hlen_E : (evenList m n).length = nE := (length_evenSorted m n).symm
    let f' : Fin nE → Fin nE := fun x => fwd (Fin.cast hlen_E.symm x)
    have hf'_inj : ∀ x y, f' x = f' y → x = y := fun x y h => by
      have hc : Fin.cast hlen_E.symm x = Fin.cast hlen_E.symm y := hfwd_inj _ _ h
      have hv : x.val = y.val := congrArg (Fin.val : Fin (evenList m n).length → Nat) hc
      exact Fin.ext hv
    let bwd : Fin nE → Fin (evenList m n).length := fun j => Fin.cast hlen_E.symm (invFun f' j)
    have hinv := invFun_spec f' hf'_inj
    apply det_eq_of_bij hlen_E (evenFullLaplacian m n) L_E_s fwd bwd
    · intro i; apply hfwd_inj; dsimp only [bwd]; change f' (invFun f' (fwd i)) = fwd i; exact hinv.2 (fwd i)
    · intro j; dsimp only [bwd]; change f' (invFun f' j) = j; exact hinv.2 j
    · intro i j
      dsimp only [evenFullLaplacian, L_E_s]
      rw [hfwd_spec i, hfwd_spec j]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
      · have hne : fwd i ≠ fwd j := fun h => hij (hfwd_inj i j h)
        rw [ite_eq_right hij, ite_eq_right hne]
  have hdet_O_reindex : det L_O_s = det (oddIntLaplacian m n) := by
    by_cases hk0 : kO = 0
    · have hlen_O : (oddIntList m n).length = 0 := by have := length_oddSorted m n; omega
      have hzero_det : ∀ {r : Nat} (A : Mat Int r r), r = 0 → det A = 1 := by
        intro r A hr; subst hr; rfl
      rw [hzero_det L_O_s hk0, hzero_det (oddIntLaplacian m n) hlen_O]
    · have hkpos : 0 < kO := by omega
      let findIdxO : Fin (gridN m n) → Fin kO := fun v =>
        match (finList kO).find? (fun k => decide ((oddSorted m n)[k] = v)) with
        | some k => k
        | none => ⟨0, hkpos⟩
      let fwd : Fin (oddIntList m n).length → Fin kO := fun i => findIdxO ((oddIntList m n)[i])
      have hfwd_spec : ∀ i : Fin (oddIntList m n).length, (oddSorted m n)[fwd i] = (oddIntList m n)[i] := by
        intro i
        have hmem : (oddIntList m n)[i] ∈ oddSorted m n :=
          (mem_insSortBy _ _ _).mpr (List.getElem_mem i.isLt)
        rcases List.getElem_of_mem hmem with ⟨k, hk, heq⟩
        have hfind_eq : ∃ j : Fin kO, (finList kO).find? (fun x => decide ((oddSorted m n)[x] = (oddIntList m n)[i])) = some j ∧
            (oddSorted m n)[j] = (oddIntList m n)[i] := by
          cases hfind : (finList kO).find? (fun x => decide ((oddSorted m n)[x] = (oddIntList m n)[i])) with
          | none =>
            have hnone := List.find?_eq_none.mp hfind ⟨k, hk⟩ (mem_finList _)
            exact False.elim (hnone (decide_eq_true heq))
          | some j =>
            have hsome : decide ((oddSorted m n)[j] = (oddIntList m n)[i]) = true :=
              List.find?_some (p := fun x => decide ((oddSorted m n)[x] = (oddIntList m n)[i])) hfind
            exact ⟨j, rfl, of_decide_eq_true hsome⟩
        rcases hfind_eq with ⟨j, hj_find, hj_eq⟩
        have hfwd_j : fwd i = j := by dsimp only [fwd, findIdxO]; rw [hj_find]
        exact (congrArg (fun x => (oddSorted m n)[x]) hfwd_j).trans hj_eq
      have hfwd_inj : ∀ i1 i2, fwd i1 = fwd i2 → i1 = i2 := by
        intro i1 i2 h
        have h1 := hfwd_spec i1; have h2 := hfwd_spec i2
        have h12 : (oddSorted m n)[fwd i1] = (oddSorted m n)[fwd i2] := congrArg (fun k => (oddSorted m n)[k]) h
        exact Fin.ext (list_nodup_getElem_inj (nodup_oddIntList m n) i1.isLt i2.isLt (h1.symm.trans (h12.trans h2)))
      have hlen_O : (oddIntList m n).length = kO := (length_oddSorted m n).symm
      let f' : Fin kO → Fin kO := fun x => fwd (Fin.cast hlen_O.symm x)
      have hf'_inj : ∀ x y, f' x = f' y → x = y := fun x y h => by
        have hc : Fin.cast hlen_O.symm x = Fin.cast hlen_O.symm y := hfwd_inj _ _ h
        have hv : x.val = y.val := congrArg (Fin.val : Fin (oddIntList m n).length → Nat) hc
        exact Fin.ext hv
      let bwd : Fin kO → Fin (oddIntList m n).length := fun j => Fin.cast hlen_O.symm (invFun f' j)
      have hinv := invFun_spec f' hf'_inj
      symm
      apply det_eq_of_bij hlen_O (oddIntLaplacian m n) L_O_s fwd bwd
      · intro i; apply hfwd_inj; dsimp only [bwd]; change f' (invFun f' (fwd i)) = fwd i; exact hinv.2 (fwd i)
      · intro j; dsimp only [bwd]; change f' (invFun f' j) = j; exact hinv.2 j
      · intro i j
        dsimp only [oddIntLaplacian, L_O_s]
        rw [hfwd_spec i, hfwd_spec j]
        by_cases hij : i = j
        · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
        · have hne : fwd i ≠ fwd j := fun h => hij (hfwd_inj i j h)
          rw [ite_eq_right hij, ite_eq_right hne]
  rw [hdet_E_reindex, ← hdet_O_reindex]
  -- Step 2: Define the four incidence matrix blocks `B_ES`, `B_ESbar`, `B_OS`, `B_OSbar`!
  let B_ES : Mat Int nE nE := fun i j =>
    let ui := (evenSorted m n)[i]; let uj := (evenSorted m n)[j]
    bE (gridR m n ui.castSucc) (gridC m n ui.castSucc)
       (sqOfEvenR (gridR m n uj.castSucc) (gridC m n uj.castSucc))
       (sqOfEvenC (gridR m n uj.castSucc) (gridC m n uj.castSucc))
  let B_ESbar : Mat Int nE kO := fun i j =>
    let ui := (evenSorted m n)[i]; let vj := (oddSorted m n)[j]
    bE (gridR m n ui.castSucc) (gridC m n ui.castSucc)
       (gridR m n vj.castSucc) (gridC m n vj.castSucc)
  let B_OS : Mat Int kO nE := fun i j =>
    let vi := (oddSorted m n)[i]; let uj := (evenSorted m n)[j]
    bO (gridR m n vi.castSucc) (gridC m n vi.castSucc)
       (sqOfEvenR (gridR m n uj.castSucc) (gridC m n uj.castSucc))
       (sqOfEvenC (gridR m n uj.castSucc) (gridC m n uj.castSucc))
  let B_OSbar : Mat Int kO kO := fun i j =>
    let vi := (oddSorted m n)[i]; let vj := (oddSorted m n)[j]
    bO (gridR m n vi.castSucc) (gridC m n vi.castSucc)
       (gridR m n vj.castSucc) (gridC m n vj.castSucc)
  -- Step 3: Prove the 3 Gram/orthogonality identities via `sum_squares_partition` + separation of variables!
  have hGramE : matAdd (matMul B_ES (matTrans B_ES)) (matMul B_ESbar (matTrans B_ESbar)) = L_E_s := by
    funext i i'
    let ui := (evenSorted m n)[i]; let ui' := (evenSorted m n)[i']
    let Ri := gridR m n ui.castSucc; let Ci := gridC m n ui.castSucc
    let Ri' := gridR m n ui'.castSucc; let Ci' := gridC m n ui'.castSucc
    have hpart := sum_squares_partition m n hm hn (fun r c => bE Ri Ci r c * bE Ri' Ci' r c)
    change CRing.add (finSum (R := Int) (fun j : Fin nE => CRing.mul (B_ES i j) (B_ES i' j)))
                     (finSum (R := Int) (fun j : Fin kO => CRing.mul (B_ESbar i j) (B_ESbar i' j))) = L_E_s i i'
    have hL : CRing.add (finSum (R := Int) (fun j : Fin nE => CRing.mul (B_ES i j) (B_ES i' j)))
                        (finSum (R := Int) (fun j : Fin kO => CRing.mul (B_ESbar i j) (B_ESbar i' j))) =
              finSum (R := Int) (fun r : Fin m => finSum (R := Int) (fun c : Fin n => bE Ri Ci r.val c.val * bE Ri' Ci' r.val c.val)) := hpart
    rw [hL]
    -- Factor the double sum: `∑_r ∑_c (indAdj Ri r * sgnAdj Ci c) * (indAdj Ri' r * sgnAdj Ci' c)`!
    have hfac : finSum (R := Int) (fun r : Fin m => finSum (R := Int) (fun c : Fin n => bE Ri Ci r.val c.val * bE Ri' Ci' r.val c.val)) =
                (finSum (R := Int) (fun r : Fin m => indAdj Ri r.val * indAdj Ri' r.val)) *
                (finSum (R := Int) (fun c : Fin n => sgnAdj Ci c.val * sgnAdj Ci' c.val)) := by
      have hinner : ∀ r : Fin m,
          finSum (R := Int) (fun c : Fin n => bE Ri Ci r.val c.val * bE Ri' Ci' r.val c.val) =
          CRing.mul (indAdj Ri r.val * indAdj Ri' r.val) (finSum (R := Int) (fun c : Fin n => sgnAdj Ci c.val * sgnAdj Ci' c.val)) := by
        intro r
        have hstep : ∀ c : Fin n, bE Ri Ci r.val c.val * bE Ri' Ci' r.val c.val =
            CRing.mul (indAdj Ri r.val * indAdj Ri' r.val) (sgnAdj Ci c.val * sgnAdj Ci' c.val) := by
          intro c; dsimp only [bE]
          change (indAdj Ri r.val * sgnAdj Ci c.val) * (indAdj Ri' r.val * sgnAdj Ci' c.val) =
                 (indAdj Ri r.val * indAdj Ri' r.val) * (sgnAdj Ci c.val * sgnAdj Ci' c.val)
          rw [Int.mul_assoc, ← Int.mul_assoc (sgnAdj Ci c.val), Int.mul_comm (sgnAdj Ci c.val) (indAdj Ri' r.val),
              Int.mul_assoc (indAdj Ri' r.val), ← Int.mul_assoc]
        rw [finSum_congr hstep, finSum_mul_left]
      rw [finSum_congr hinner, ← finSum_mul_right]; rfl
    rw [hfac, sum_indAdj_indAdj m Ri Ri' hm (gridRC_bounds m n ui.castSucc).1 (gridRC_bounds m n ui'.castSucc).1,
              sum_sgnAdj_sgnAdj n Ci Ci' hn (gridRC_bounds m n ui.castSucc).2 (gridRC_bounds m n ui'.castSucc).2]
    dsimp only [L_E_s, evenFullDeg]
    have hevi : (Ri + Ci) % 2 = 0 := evenSorted_getElem_even m n i
    have hevi' : (Ri' + Ci') % 2 = 0 := evenSorted_getElem_even m n i'
    by_cases hii' : i = i'
    · subst hii'
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
      by_cases hR : 0 < Ri ∧ Ri < m <;> by_cases hC : 0 < Ci ∧ Ci < n
      · rw [ite_eq_left hR, ite_eq_left hR, ite_eq_left hC, ite_eq_left hC]; rfl
      · rw [ite_eq_left hR, ite_eq_left hR, ite_eq_right hC, ite_eq_right hC]; rfl
      · rw [ite_eq_right hR, ite_eq_right hR, ite_eq_left hC, ite_eq_left hC]; rfl
      · rw [ite_eq_right hR, ite_eq_right hR, ite_eq_right hC, ite_eq_right hC]; rfl
    · rw [ite_eq_right hii']
      change (if Ri = Ri' then _ else _) * (if Ci = Ci' then _ else _) =
             if (Ri + 1 = Ri' ∨ Ri' + 1 = Ri) ∧ (Ci + 1 = Ci' ∨ Ci' + 1 = Ci) then -1 else 0
      have hne_rc : ¬(Ri = Ri' ∧ Ci = Ci') := by
        intro ⟨hR, hC⟩; apply hii'
        have hu : ui = ui' := by
          apply Fin.ext; change ui.castSucc.val = ui'.castSucc.val
          rw [← gridV_reconstruct m n ui.castSucc, ← gridV_reconstruct m n ui'.castSucc]
          exact congrArg Fin.val (gridV_eq_of_eq m n hR hC)
        exact Fin.ext (list_nodup_getElem_inj (nodup_evenSorted m n) i.isLt i'.isLt hu)
      by_cases hR : Ri = Ri'
      · have hC : Ci ≠ Ci' := fun hc => hne_rc ⟨hR, hc⟩
        have hCnotAdj : ¬(Ci + 1 = Ci' ∨ Ci' + 1 = Ci) := by omega
        rw [ite_eq_right hC, ite_eq_right hCnotAdj, Int.mul_zero, ite_eq_right (fun ⟨h1, _⟩ => by omega)]
      · rw [ite_eq_right hR]
        by_cases hC : Ci = Ci'
        · have hRnotAdj : ¬(Ri + 1 = Ri' ∨ Ri' + 1 = Ri) := by omega
          rw [ite_eq_right hRnotAdj, Int.zero_mul, ite_eq_right (fun ⟨_, h2⟩ => by omega)]
        · rw [ite_eq_right hC]
          by_cases hRadj : Ri + 1 = Ri' ∨ Ri' + 1 = Ri <;> by_cases hCadj : Ci + 1 = Ci' ∨ Ci' + 1 = Ci
          · rw [ite_eq_left hRadj, ite_eq_left hCadj, ite_eq_left ⟨hRadj, hCadj⟩]; rfl
          · rw [ite_eq_left hRadj, ite_eq_right hCadj, ite_eq_right (fun (h : _ ∧ _) => hCadj h.2)]; rfl
          · rw [ite_eq_right hRadj, ite_eq_left hCadj, ite_eq_right (fun (h : _ ∧ _) => hRadj h.1)]; rfl
          · rw [ite_eq_right hRadj, ite_eq_right hCadj, ite_eq_right (fun (h : _ ∧ _) => hRadj h.1)]; rfl
  have hGramO : matAdd (matMul B_OS (matTrans B_OS)) (matMul B_OSbar (matTrans B_OSbar)) = L_O_s := by
    funext i i'
    let vi := (oddSorted m n)[i]; let vi' := (oddSorted m n)[i']
    let Ri := gridR m n vi.castSucc; let Ci := gridC m n vi.castSucc
    let Ri' := gridR m n vi'.castSucc; let Ci' := gridC m n vi'.castSucc
    have hsi : 0 < Ri ∧ Ri < m ∧ 0 < Ci ∧ Ci < n ∧ (Ri + Ci) % 2 = 1 := oddSorted_getElem_spec m n i
    have hsi' : 0 < Ri' ∧ Ri' < m ∧ 0 < Ci' ∧ Ci' < n ∧ (Ri' + Ci') % 2 = 1 := oddSorted_getElem_spec m n i'
    have hpart := sum_squares_partition m n hm hn (fun r c => bO Ri Ci r c * bO Ri' Ci' r c)
    change CRing.add (finSum (R := Int) (fun j : Fin nE => CRing.mul (B_OS i j) (B_OS i' j)))
                     (finSum (R := Int) (fun j : Fin kO => CRing.mul (B_OSbar i j) (B_OSbar i' j))) = L_O_s i i'
    have hL : CRing.add (finSum (R := Int) (fun j : Fin nE => CRing.mul (B_OS i j) (B_OS i' j)))
                        (finSum (R := Int) (fun j : Fin kO => CRing.mul (B_OSbar i j) (B_OSbar i' j))) =
              finSum (R := Int) (fun r : Fin m => finSum (R := Int) (fun c : Fin n => bO Ri Ci r.val c.val * bO Ri' Ci' r.val c.val)) := hpart
    rw [hL]
    have hfac : finSum (R := Int) (fun r : Fin m => finSum (R := Int) (fun c : Fin n => bO Ri Ci r.val c.val * bO Ri' Ci' r.val c.val)) =
                (finSum (R := Int) (fun r : Fin m => sgnAdj Ri r.val * sgnAdj Ri' r.val)) *
                (finSum (R := Int) (fun c : Fin n => indAdj Ci c.val * indAdj Ci' c.val)) := by
      have hinner : ∀ r : Fin m,
          finSum (R := Int) (fun c : Fin n => bO Ri Ci r.val c.val * bO Ri' Ci' r.val c.val) =
          CRing.mul (sgnAdj Ri r.val * sgnAdj Ri' r.val) (finSum (R := Int) (fun c : Fin n => indAdj Ci c.val * indAdj Ci' c.val)) := by
        intro r
        have hstep : ∀ c : Fin n, bO Ri Ci r.val c.val * bO Ri' Ci' r.val c.val =
            CRing.mul (sgnAdj Ri r.val * sgnAdj Ri' r.val) (indAdj Ci c.val * indAdj Ci' c.val) := by
          intro c; dsimp only [bO]
          change (sgnAdj Ri r.val * indAdj Ci c.val) * (sgnAdj Ri' r.val * indAdj Ci' c.val) =
                 (sgnAdj Ri r.val * sgnAdj Ri' r.val) * (indAdj Ci c.val * indAdj Ci' c.val)
          rw [Int.mul_assoc, ← Int.mul_assoc (indAdj Ci c.val), Int.mul_comm (indAdj Ci c.val) (sgnAdj Ri' r.val),
              Int.mul_assoc (sgnAdj Ri' r.val), ← Int.mul_assoc]
        rw [finSum_congr hstep, finSum_mul_left]
      rw [finSum_congr hinner, ← finSum_mul_right]; rfl
    rw [hfac, sum_sgnAdj_sgnAdj m Ri Ri' hm (by omega) (by omega),
              sum_indAdj_indAdj n Ci Ci' hn (by omega) (by omega)]
    dsimp only [L_O_s]
    by_cases hii' : i = i'
    · subst hii'
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl,
          ite_eq_left ⟨hsi.1, hsi.2.1⟩, ite_eq_left ⟨hsi.2.2.1, hsi.2.2.2.1⟩]; rfl
    · rw [ite_eq_right hii']
      change (if Ri = Ri' then _ else _) * (if Ci = Ci' then _ else _) =
             if (Ri + 1 = Ri' ∨ Ri' + 1 = Ri) ∧ (Ci + 1 = Ci' ∨ Ci' + 1 = Ci) then -1 else 0
      have hne_rc : ¬(Ri = Ri' ∧ Ci = Ci') := by
        intro ⟨hR, hC⟩; apply hii'
        have hv : vi = vi' := by
          apply Fin.ext; change vi.castSucc.val = vi'.castSucc.val
          rw [← gridV_reconstruct m n vi.castSucc, ← gridV_reconstruct m n vi'.castSucc]
          exact congrArg Fin.val (gridV_eq_of_eq m n hR hC)
        exact Fin.ext (list_nodup_getElem_inj (nodup_oddSorted m n) i.isLt i'.isLt hv)
      by_cases hR : Ri = Ri'
      · have hC : Ci ≠ Ci' := fun hc => hne_rc ⟨hR, hc⟩
        have hCnotAdj : ¬(Ci + 1 = Ci' ∨ Ci' + 1 = Ci) := by omega
        rw [ite_eq_right hC, ite_eq_right hCnotAdj, Int.mul_zero, ite_eq_right (fun ⟨h1, _⟩ => by omega)]
      · rw [ite_eq_right hR]
        by_cases hC : Ci = Ci'
        · have hRnotAdj : ¬(Ri + 1 = Ri' ∨ Ri' + 1 = Ri) := by omega
          rw [ite_eq_right hRnotAdj, Int.zero_mul, ite_eq_right (fun ⟨_, h2⟩ => by omega)]
        · rw [ite_eq_right hC]
          by_cases hRadj : Ri + 1 = Ri' ∨ Ri' + 1 = Ri <;> by_cases hCadj : Ci + 1 = Ci' ∨ Ci' + 1 = Ci
          · rw [ite_eq_left hRadj, ite_eq_left hCadj, ite_eq_left ⟨hRadj, hCadj⟩]; rfl
          · rw [ite_eq_left hRadj, ite_eq_right hCadj, ite_eq_right (fun (h : _ ∧ _) => hCadj h.2)]; rfl
          · rw [ite_eq_right hRadj, ite_eq_left hCadj, ite_eq_right (fun (h : _ ∧ _) => hRadj h.1)]; rfl
          · rw [ite_eq_right hRadj, ite_eq_right hCadj, ite_eq_right (fun (h : _ ∧ _) => hRadj h.1)]; rfl
  have hOrth : matAdd (matMul B_ES (matTrans B_OS)) (matMul B_ESbar (matTrans B_OSbar)) = matZero nE kO := by
    funext i j
    let ui := (evenSorted m n)[i]; let vj := (oddSorted m n)[j]
    let Ri := gridR m n ui.castSucc; let Ci := gridC m n ui.castSucc
    let Rj := gridR m n vj.castSucc; let Cj := gridC m n vj.castSucc
    have hevi : (Ri + Ci) % 2 = 0 := evenSorted_getElem_even m n i
    have hsj : 0 < Rj ∧ Rj < m ∧ 0 < Cj ∧ Cj < n ∧ (Rj + Cj) % 2 = 1 := oddSorted_getElem_spec m n j
    have hpart := sum_squares_partition m n hm hn (fun r c => bE Ri Ci r c * bO Rj Cj r c)
    change CRing.add (finSum (R := Int) (fun t : Fin nE => CRing.mul (B_ES i t) (B_OS j t)))
                     (finSum (R := Int) (fun t : Fin kO => CRing.mul (B_ESbar i t) (B_OSbar j t))) = 0
    have hL : CRing.add (finSum (R := Int) (fun t : Fin nE => CRing.mul (B_ES i t) (B_OS j t)))
                        (finSum (R := Int) (fun t : Fin kO => CRing.mul (B_ESbar i t) (B_OSbar j t))) =
              finSum (R := Int) (fun r : Fin m => finSum (R := Int) (fun c : Fin n => bE Ri Ci r.val c.val * bO Rj Cj r.val c.val)) := hpart
    rw [hL]
    have hfac : finSum (R := Int) (fun r : Fin m => finSum (R := Int) (fun c : Fin n => bE Ri Ci r.val c.val * bO Rj Cj r.val c.val)) =
                (finSum (R := Int) (fun r : Fin m => indAdj Ri r.val * sgnAdj Rj r.val)) *
                (finSum (R := Int) (fun c : Fin n => sgnAdj Ci c.val * indAdj Cj c.val)) := by
      have hinner : ∀ r : Fin m,
          finSum (R := Int) (fun c : Fin n => bE Ri Ci r.val c.val * bO Rj Cj r.val c.val) =
          CRing.mul (indAdj Ri r.val * sgnAdj Rj r.val) (finSum (R := Int) (fun c : Fin n => sgnAdj Ci c.val * indAdj Cj c.val)) := by
        intro r
        have hstep : ∀ c : Fin n, bE Ri Ci r.val c.val * bO Rj Cj r.val c.val =
            CRing.mul (indAdj Ri r.val * sgnAdj Rj r.val) (sgnAdj Ci c.val * indAdj Cj c.val) := by
          intro c; dsimp only [bE, bO]
          change (indAdj Ri r.val * sgnAdj Ci c.val) * (sgnAdj Rj r.val * indAdj Cj c.val) =
                 (indAdj Ri r.val * sgnAdj Rj r.val) * (sgnAdj Ci c.val * indAdj Cj c.val)
          rw [Int.mul_assoc, ← Int.mul_assoc (sgnAdj Ci c.val), Int.mul_comm (sgnAdj Ci c.val) (sgnAdj Rj r.val),
              Int.mul_assoc (sgnAdj Rj r.val), ← Int.mul_assoc]
        rw [finSum_congr hstep, finSum_mul_left]
      rw [finSum_congr hinner, ← finSum_mul_right]; rfl
    rw [hfac]
    by_cases hRadj : Ri + 1 = Rj ∨ Rj + 1 = Ri
    · have hCnotAdj : ¬(Ci + 1 = Cj ∨ Cj + 1 = Ci) := by omega
      have hC0 : finSum (R := Int) (fun c : Fin n => sgnAdj Ci c.val * indAdj Cj c.val) = 0 := by
        by_cases hCeq : Ci = Cj
        · rw [hCeq]
          have hcomm : ∀ c : Fin n, sgnAdj Cj c.val * indAdj Cj c.val = indAdj Cj c.val * sgnAdj Cj c.val :=
            fun c => Int.mul_comm _ _
          rw [finSum_congr hcomm]
          exact sum_indAdj_sgnAdj_eq_zero n Cj Cj hsj.2.2.1 hsj.2.2.2.1 (by omega)
        · change finSum (R := Int) _ = (CRing.zero : Int)
          rw [← finSum_zero n]
          apply finSum_congr; intro c; unfold sgnAdj indAdj
          by_cases h1 : c.val = Cj ∨ c.val + 1 = Cj
          · rw [ite_eq_right (by omega : c.val ≠ Ci), ite_eq_right (by omega : c.val + 1 ≠ Ci)]; exact Int.zero_mul _
          · rw [ite_eq_right h1]; exact Int.mul_zero _
      rw [hC0, Int.mul_zero]
    · have hR0 : finSum (R := Int) (fun r : Fin m => indAdj Ri r.val * sgnAdj Rj r.val) = 0 :=
        sum_indAdj_sgnAdj_eq_zero m Ri Rj hsj.1 hsj.2.1 hRadj
      rw [hR0, Int.zero_mul]
  -- Step 4: Lower-triangularity and `±1` diagonals of `B_ES` and `B_OSbar`!
  have hBES_lt : ∀ i j : Fin nE, i.val < j.val → B_ES i j = CRing.zero := by
    intro i j hij
    let ui := (evenSorted m n)[i]; let uj := (evenSorted m n)[j]
    let Ri := gridR m n ui.castSucc; let Ci := gridC m n ui.castSucc
    let Rj := gridR m n uj.castSucc; let Cj := gridC m n uj.castSucc
    have hrho : evenRho Rj Cj ≤ evenRho Ri Ci := evenSorted_rho_antitone m n hij
    have hevi : (Ri + Ci) % 2 = 0 := evenSorted_getElem_even m n i
    have hevj : (Rj + Cj) % 2 = 0 := evenSorted_getElem_even m n j
    have hne0j : ¬(Rj = 0 ∧ Cj = 0) := evenSorted_getElem_ne_zero m n j
    have hne_ij : ¬(Ri = Rj ∧ Ci = Cj) := by
      intro ⟨hR, hC⟩
      have hu : ui = uj := by
        apply Fin.ext; change ui.castSucc.val = uj.castSucc.val
        rw [← gridV_reconstruct m n ui.castSucc, ← gridV_reconstruct m n uj.castSucc]
        exact congrArg Fin.val (gridV_eq_of_eq m n hR hC)
      have hidx := list_nodup_getElem_inj (nodup_evenSorted m n) i.isLt j.isLt hu
      omega
    dsimp only [B_ES, bE, indAdj, sgnAdj]
    let rj := sqOfEvenR Rj Cj
    let cj := sqOfEvenC Rj Cj
    have hnot_corner : ¬((rj = Ri ∨ rj + 1 = Ri) ∧ (cj = Ci ∨ cj + 1 = Ci)) := by
      intro ⟨hR, hC⟩
      unfold evenRho at hrho
      dsimp only [rj, cj, sqOfEvenR, sqOfEvenC] at hR hC
      by_cases h1 : 0 < Rj ∧ 0 < Cj
      · rw [ite_eq_left h1] at hR hC
        have hnot0j : ¬(Rj = 0 ∨ Cj = 0) := by omega
        rw [ite_eq_right hnot0j] at hrho
        by_cases h0i : Ri = 0 ∨ Ci = 0
        · rw [ite_eq_left h0i] at hrho; omega
        · rw [ite_eq_right h0i] at hrho; omega
      · rw [ite_eq_right h1] at hR hC
        by_cases hR0 : Rj = 0
        · rw [ite_eq_left hR0] at hR hC
          have h0j : Rj = 0 ∨ Cj = 0 := Or.inl hR0
          rw [ite_eq_left h0j] at hrho
          by_cases h0i : Ri = 0 ∨ Ci = 0
          · rw [ite_eq_left h0i] at hrho; omega
          · rw [ite_eq_right h0i] at hrho; omega
        · rw [ite_eq_right hR0] at hR hC
          have hC0 : Cj = 0 := by omega
          have h0j : Rj = 0 ∨ Cj = 0 := Or.inr hC0
          rw [ite_eq_left h0j] at hrho
          by_cases h0i : Ri = 0 ∨ Ci = 0
          · rw [ite_eq_left h0i] at hrho; omega
          · rw [ite_eq_right h0i] at hrho; omega
    by_cases hR : rj = Ri ∨ rj + 1 = Ri
    · have hC1 : cj ≠ Ci := fun hc => hnot_corner ⟨hR, Or.inl hc⟩
      have hC2 : cj + 1 ≠ Ci := fun hc => hnot_corner ⟨hR, Or.inr hc⟩
      rw [ite_eq_right hC1, ite_eq_right hC2]; exact Int.mul_zero _
    · rw [ite_eq_right hR]; exact Int.zero_mul _
  have hBES_diag : ∀ i : Fin nE, CRing.mul (B_ES i i) (B_ES i i) = CRing.one := by
    intro i
    let ui := (evenSorted m n)[i]
    let Ri := gridR m n ui.castSucc; let Ci := gridC m n ui.castSucc
    have hne0 : ¬(Ri = 0 ∧ Ci = 0) := evenSorted_getElem_ne_zero m n i
    dsimp only [B_ES, bE, indAdj, sgnAdj, sqOfEvenR, sqOfEvenC]
    change (if (if 0 < Ri ∧ 0 < Ci then Ri - 1 else if Ri = 0 then 0 else Ri - 1) = Ri ∨
               (if 0 < Ri ∧ 0 < Ci then Ri - 1 else if Ri = 0 then 0 else Ri - 1) + 1 = Ri then (1 : Int) else 0) *
           (if (if 0 < Ri ∧ 0 < Ci then Ci - 1 else if Ri = 0 then Ci - 1 else 0) = Ci then (-1 : Int)
            else if (if 0 < Ri ∧ 0 < Ci then Ci - 1 else if Ri = 0 then Ci - 1 else 0) + 1 = Ci then 1 else 0) * _ = 1
    by_cases h1 : 0 < Ri ∧ 0 < Ci
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (Or.inr (by omega)),
          ite_eq_right (by omega : Ci - 1 ≠ Ci), ite_eq_left (by omega : Ci - 1 + 1 = Ci)]; rfl
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases hR0 : Ri = 0
      · rw [ite_eq_left hR0, ite_eq_left hR0, ite_eq_left (Or.inl hR0.symm),
            ite_eq_right (by omega : Ci - 1 ≠ Ci), ite_eq_left (by omega : Ci - 1 + 1 = Ci)]; rfl
      · rw [ite_eq_right hR0, ite_eq_right hR0, ite_eq_left (Or.inr (by omega)),
            ite_eq_left (by omega : 0 = Ci)]; rfl
  have hBOSbar_lt : ∀ i j : Fin kO, i.val < j.val → B_OSbar i j = CRing.zero := by
    intro i j hij
    let vi := (oddSorted m n)[i]; let vj := (oddSorted m n)[j]
    let Ri := gridR m n vi.castSucc; let Ci := gridC m n vi.castSucc
    let Rj := gridR m n vj.castSucc; let Cj := gridC m n vj.castSucc
    have hsum : Ri + Ci ≤ Rj + Cj := oddSorted_sum_monotone m n hij
    have hsi : 0 < Ri ∧ Ri < m ∧ 0 < Ci ∧ Ci < n ∧ (Ri + Ci) % 2 = 1 := oddSorted_getElem_spec m n i
    have hsj : 0 < Rj ∧ Rj < m ∧ 0 < Cj ∧ Cj < n ∧ (Rj + Cj) % 2 = 1 := oddSorted_getElem_spec m n j
    have hne_ij : ¬(Ri = Rj ∧ Ci = Cj) := by
      intro ⟨hR, hC⟩
      have hv : vi = vj := by
        apply Fin.ext; change vi.castSucc.val = vj.castSucc.val
        rw [← gridV_reconstruct m n vi.castSucc, ← gridV_reconstruct m n vj.castSucc]
        exact congrArg Fin.val (gridV_eq_of_eq m n hR hC)
      have hidx := list_nodup_getElem_inj (nodup_oddSorted m n) i.isLt j.isLt hv
      omega
    dsimp only [B_OSbar, bO, sgnAdj, indAdj]
    have hnot : ¬((Rj = Ri ∨ Rj + 1 = Ri) ∧ (Cj = Ci ∨ Cj + 1 = Ci)) := by omega
    by_cases hC : Cj = Ci ∨ Cj + 1 = Ci
    · rw [ite_eq_right (by omega : Rj ≠ Ri), ite_eq_right (by omega : Rj + 1 ≠ Ri)]; exact Int.zero_mul _
    · rw [ite_eq_right hC]; exact Int.mul_zero _
  have hBOSbar_diag : ∀ i : Fin kO, B_OSbar i i = -1 := by
    intro i
    dsimp only [B_OSbar, bO, sgnAdj, indAdj]
    rw [ite_eq_left rfl, ite_eq_left (Or.inl rfl)]; rfl
  -- Step 5: Algebraic Planar Duality via left inverse `AInv` of `B_ES` and `det_scaled_sylvester`!
  rcases exists_left_inv_lowerTriangular_unitDiag B_ES hBES_lt hBES_diag with ⟨AInv, hAInv⟩
  let U : Mat Int nE kO := matMul AInv B_ESbar
  -- (a) `AInv * L_E_s * AInv^T = I + U * U^T`!
  have hLE_U : matMul (matMul AInv L_E_s) (matTrans AInv) =
               matAdd (matId nE) (matMul U (matTrans U)) := by
    rw [← hGramE, matMul_add_left, matMul_add_right]
    have h1 : matMul (matMul AInv (matMul B_ES (matTrans B_ES))) (matTrans AInv) = matId nE := by
      calc matMul (matMul AInv (matMul B_ES (matTrans B_ES))) (matTrans AInv)
          = matMul (matMul (matMul AInv B_ES) (matTrans B_ES)) (matTrans AInv) := by rw [← matMul_assoc AInv B_ES]
        _ = matMul (matTrans B_ES) (matTrans AInv) := by rw [hAInv, matMul_id_left]
        _ = matTrans (matMul AInv B_ES) := (matTrans_mul AInv B_ES).symm
        _ = matTrans (matId nE) := by rw [hAInv]
        _ = matId nE := by
            funext i j; simp only [matTrans, matId]
            by_cases h : i = j
            · subst h; rfl
            · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    have h2 : matMul (matMul AInv (matMul B_ESbar (matTrans B_ESbar))) (matTrans AInv) =
              matMul U (matTrans U) := by
      dsimp only [U]
      rw [matTrans_mul, matMul_assoc, matMul_assoc, matMul_assoc]
    rw [h1, h2]
  -- (b) `B_OS = -B_OSbar * U^T` from `B_ES * B_OS^T + B_ESbar * B_OSbar^T = 0`!
  have hBOS_eq : B_OS = matNeg (matMul B_OSbar (matTrans U)) := by
    have h1 : matMul AInv (matAdd (matMul B_ES (matTrans B_OS)) (matMul B_ESbar (matTrans B_OSbar))) =
              matZero nE kO := by
      rw [hOrth]; funext i j; simp only [matMul, matZero]
      have hz : ∀ t : Fin nE, CRing.mul (AInv i t) (CRing.zero : Int) = CRing.zero := fun _ => Int.mul_zero _
      rw [finSum_congr hz]; exact finSum_zero nE
    rw [matMul_add_left, ← matMul_assoc, hAInv, matMul_id_left, ← matMul_assoc] at h1
    have hT : matTrans B_OS = matNeg (matMul U (matTrans B_OSbar)) := by
      funext i j
      have hij := congrFun (congrFun h1 i) j
      change matTrans B_OS i j + matMul U (matTrans B_OSbar) i j = 0 at hij
      change matTrans B_OS i j = -(matMul U (matTrans B_OSbar) i j)
      omega
    have hTT := congrArg matTrans hT
    have htrans_invol : matTrans (matTrans B_OS) = B_OS := rfl
    have htrans_neg : matTrans (matNeg (matMul U (matTrans B_OSbar))) =
                      matNeg (matTrans (matMul U (matTrans B_OSbar))) := rfl
    rw [htrans_invol, htrans_neg, matTrans_mul] at hTT
    exact hTT
  -- (c) `L_O_s = B_OSbar * (I + U^T * U) * B_OSbar^T`!
  have hLO_U : L_O_s = matMul (matMul B_OSbar (matAdd (matId kO) (matMul (matTrans U) U))) (matTrans B_OSbar) := by
    rw [← hGramO, hBOS_eq]
    have hneg_prod : matMul (matNeg (matMul B_OSbar (matTrans U))) (matTrans (matNeg (matMul B_OSbar (matTrans U)))) =
                     matMul (matMul B_OSbar (matMul (matTrans U) U)) (matTrans B_OSbar) := by
      have hneg_cancel : ∀ {p q r : Nat} (X : Mat Int p q) (Y : Mat Int q r),
          matMul (matNeg X) (matNeg Y) = matMul X Y := by
        intro p q r X Y; funext i j; simp only [matMul, matNeg]
        apply finSum_congr; intro t; exact Int.neg_mul_neg _ _
      have htn : matTrans (matNeg (matMul B_OSbar (matTrans U))) =
                 matNeg (matTrans (matMul B_OSbar (matTrans U))) := rfl
      rw [htn, hneg_cancel, matTrans_mul B_OSbar (matTrans U)]
      have hUU : matTrans (matTrans U) = U := rfl
      rw [hUU]
      calc matMul (matMul B_OSbar (matTrans U)) (matMul U (matTrans B_OSbar))
          = matMul B_OSbar (matMul (matTrans U) (matMul U (matTrans B_OSbar))) := matMul_assoc _ _ _
        _ = matMul B_OSbar (matMul (matMul (matTrans U) U) (matTrans B_OSbar)) := by rw [← matMul_assoc (matTrans U) U (matTrans B_OSbar)]
        _ = matMul (matMul B_OSbar (matMul (matTrans U) U)) (matTrans B_OSbar) := (matMul_assoc _ _ _).symm
    rw [hneg_prod, matMul_add_left, matMul_add_right, matMul_id_right]
    funext i j; simp only [matAdd]; exact Int.add_comm _ _
  -- (d) Determinants: `det B_ES^2 = 1`, `det AInv^2 = 1`, `det B_OSbar^2 = 1`, and `det(I + U U^T) = det(I + U^T U)`!
  have hdet_BES_sq : det B_ES * det B_ES = 1 := by
    rw [det_lowerTriangular B_ES hBES_lt]
    change CRing.mul (finProd (R := Int) (fun i => B_ES i i)) (finProd (R := Int) (fun i => B_ES i i)) = CRing.one
    rw [← finProd_mul, finProd_congr hBES_diag, finProd_one]
  have hdet_AInv_sq : det AInv * det AInv = 1 := by
    have h1 := congrArg det hAInv
    rw [det_mul, det_id] at h1
    change det AInv * det B_ES = 1 at h1
    calc det AInv * det AInv
        = (det AInv * det AInv) * (det B_ES * det B_ES) := by rw [hdet_BES_sq, Int.mul_one]
      _ = det AInv * (det AInv * (det B_ES * det B_ES)) := Int.mul_assoc _ _ _
      _ = det AInv * ((det AInv * det B_ES) * det B_ES) := by rw [← Int.mul_assoc (det AInv) (det B_ES) (det B_ES)]
      _ = det AInv * (1 * det B_ES) := by rw [h1]
      _ = det AInv * det B_ES := by rw [Int.one_mul]
      _ = 1 := h1
  have hdet_BOSbar_sq : det B_OSbar * det B_OSbar = 1 := by
    rw [det_lowerTriangular B_OSbar hBOSbar_lt]
    change CRing.mul (finProd (R := Int) (fun i => B_OSbar i i)) (finProd (R := Int) (fun i => B_OSbar i i)) = CRing.one
    have hsq : ∀ i : Fin kO, CRing.mul (B_OSbar i i) (B_OSbar i i) = CRing.one := by
      intro i; rw [hBOSbar_diag i]; rfl
    rw [← finProd_mul, finProd_congr hsq, finProd_one]
  have hdet_E : det L_E_s = det (matAdd (matId nE) (matMul U (matTrans U))) := by
    have h := congrArg det hLE_U
    rw [det_mul, det_mul, det_transpose] at h
    change (det AInv * det L_E_s) * det AInv = det (matAdd (matId nE) (matMul U (matTrans U))) at h
    rw [Int.mul_comm (det AInv) (det L_E_s), Int.mul_assoc, hdet_AInv_sq, Int.mul_one] at h
    exact h
  have hdet_O : det L_O_s = det (matAdd (matId kO) (matMul (matTrans U) U)) := by
    have h := congrArg det hLO_U
    rw [det_mul, det_mul, det_transpose] at h
    change det L_O_s = (det B_OSbar * det (matAdd (matId kO) (matMul (matTrans U) U))) * det B_OSbar at h
    rw [Int.mul_comm (det B_OSbar) (det _), Int.mul_assoc, hdet_BOSbar_sq, Int.mul_one] at h
    exact h
  -- Sylvester: `det(I + U U^T) = det(I + U^T U)` using `det_scaled_sylvester 1 U (-U^T)`!
  have hsylv := det_scaled_sylvester (R := Int) (1 : Int) U (matNeg (matTrans U))
  have h1_pow : ∀ r, CRing.pow (1 : Int) r = 1 := by
    intro r; induction r with
    | zero => rfl
    | succ k ih => unfold CRing.pow; rw [ih]; rfl
  rw [h1_pow nE, h1_pow kO] at hsylv
  have hsub1 : matSub (matSmul (1 : Int) (matId nE)) (matMul U (matNeg (matTrans U))) =
               matAdd (matId nE) (matMul U (matTrans U)) := by
    funext i j; simp only [matSub, matSmul, matAdd, matMul, matNeg, CRing.sub]
    have hf : ∀ t : Fin kO, CRing.mul (U i t) (CRing.neg (matTrans U t j)) =
              CRing.neg (CRing.mul (U i t) (matTrans U t j)) := fun t => Int.mul_neg _ _
    rw [finSum_congr hf, finSum_neg]
    change 1 * matId nE i j + -(-(finSum (R := Int) (fun t => CRing.mul (U i t) (matTrans U t j)))) =
           matId nE i j + finSum (R := Int) (fun t => CRing.mul (U i t) (matTrans U t j))
    rw [Int.one_mul, Int.neg_neg]
  have hsub2 : matSub (matSmul (1 : Int) (matId kO)) (matMul (matNeg (matTrans U)) U) =
               matAdd (matId kO) (matMul (matTrans U) U) := by
    funext i j; simp only [matSub, matSmul, matAdd, matMul, matNeg, CRing.sub]
    have hf : ∀ t : Fin nE, CRing.mul (CRing.neg (matTrans U i t)) (U t j) =
              CRing.neg (CRing.mul (matTrans U i t) (U t j)) := fun t => Int.neg_mul _ _
    rw [finSum_congr hf, finSum_neg]
    change 1 * matId kO i j + -(-(finSum (R := Int) (fun t => CRing.mul (matTrans U i t) (U t j)))) =
           matId kO i j + finSum (R := Int) (fun t => CRing.mul (matTrans U i t) (U t j))
    rw [Int.one_mul, Int.neg_neg]
  rw [hsub1, hsub2] at hsylv
  change 1 * det (matAdd (matId kO) (matMul (matTrans U) U)) =
         1 * det (matAdd (matId nE) (matMul U (matTrans U))) at hsylv
  rw [Int.one_mul, Int.one_mul] at hsylv
  rw [hdet_E, hdet_O, hsylv]

/-! ### The Master Theorem & Exact Dimension / Symmetry Corollaries -/

/-- **MASTER THEOREM (Links 1–4 Complete)**:
    For all `m, n ≥ 1`, the number `T m n` of single-loop mirror curves on an `m × n` dot grid
    satisfies:
      `(T m n : Int) = 4 ^ ⌈(m-1)(n-1)/2⌉ * det (L_O(m, n))`. -/
theorem T_master (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (T m n : Int) = (4 : Int) ^ evenIntCount m n * det (oddIntLaplacian m n) := by
  rw [T_eq_det_wall m n hm hn, det_wall_eq_pow4_det_evenFull m n hm hn, det_evenFull_eq_det_oddInt m n hm hn]

/-- Exact size of `O_int(m, n)`: `(oddIntList m n).length = ((m - 1) * (n - 1)) / 2`. -/
theorem oddIntList_length (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (oddIntList m n).length = ((m - 1) * (n - 1)) / 2 := by
  -- Biject `oddIntList m n` onto `{(r, c) ∈ Fin (m - 1) × Fin (n - 1) : (r + c) % 2 = 1}`!
  let box := prodList (finList (m - 1)) (finList (n - 1))
  have hbij : (oddIntList m n).length =
              (box.filter (fun p => decide ((p.1.val + p.2.val) % 2 = 1))).length := by
    by_cases h0 : m = 1 ∨ n = 1
    · rcases h0 with rfl | rfl
      · have hL : oddIntList 1 n = [] := by
          rw [oddIntList, List.filter_eq_nil_iff]; intro v _
          unfold isOddInt; rw [decide_eq_false (by omega)]; exact Bool.false_ne_true
        have hR : box.filter (fun p => decide ((p.1.val + p.2.val) % 2 = 1)) = [] := rfl
        rw [hL, hR]; rfl
      · have hL : oddIntList m 1 = [] := by
          rw [oddIntList, List.filter_eq_nil_iff]; intro v _
          unfold isOddInt; rw [decide_eq_false (by omega)]; exact Bool.false_ne_true
        have hR : box.filter (fun p => decide ((p.1.val + p.2.val) % 2 = 1)) = [] := by
          dsimp only [box, prodList]; simp [finList]
        rw [hL, hR]; rfl
    · have hm2 : 2 ≤ m := by omega
      have hn2 : 2 ≤ n := by omega
      let fwd : Fin (gridN m n) → Fin (m - 1) × Fin (n - 1) := fun v =>
        let R := gridR m n v.castSucc; let C := gridC m n v.castSucc
        (if h : 0 < R ∧ R < m then ⟨R - 1, by omega⟩ else ⟨0, by omega⟩,
         if h : 0 < C ∧ C < n then ⟨C - 1, by omega⟩ else ⟨0, by omega⟩)
      let bwd : Fin (m - 1) × Fin (n - 1) → Fin (gridN m n) := fun p =>
        ⟨(gridV m n (p.1.val + 1) (p.2.val + 1) (by have := p.1.isLt; omega) (by have := p.2.isLt; omega)).val, by
          unfold gridV
          have hne0 : ¬(p.1.val + 1 = 0 ∧ p.2.val + 1 = 0) := by omega
          rw [ite_eq_right hne0]; dsimp only
          have h1 : (p.1.val + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) (by have := p.1.isLt; omega)
          have h2 : (m + 1) * (n + 1) = m * (n + 1) + (n + 1) := Nat.add_one_mul m (n + 1)
          have h3 := gridN_succ m n
          have h4 : 1 * (n + 1) ≤ (p.1.val + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
          rw [Nat.one_mul] at h4; have := p.2.isLt; omega⟩
      apply length_eq_of_bij (nodup_oddIntList m n)
        (nodup_filter (nodup_prodList (nodup_finList _) (nodup_finList _)) _) fwd bwd
      · intro v hv
        have hs := (mem_oddIntList m n v).mp hv
        rw [List.mem_filter]
        refine ⟨mem_prodList.mpr ⟨mem_finList _, mem_finList _⟩, decide_eq_true ?_⟩
        dsimp only [fwd]
        rw [dite_eq_left ⟨hs.1, hs.2.1⟩, dite_eq_left ⟨hs.2.2.1, hs.2.2.2.1⟩]; dsimp only; omega
      · intro p hp
        have hpar := of_decide_eq_true (List.mem_filter.mp hp).2
        rw [mem_oddIntList]
        have hc : (bwd p).castSucc = gridV m n (p.1.val + 1) (p.2.val + 1) (by have := p.1.isLt; omega) (by have := p.2.isLt; omega) := Fin.ext rfl
        have hd := gridV_decode m n (p.1.val + 1) (p.2.val + 1) (by have := p.1.isLt; omega) (by have := p.2.isLt; omega)
        rw [hc, hd.1, hd.2]
        exact ⟨Nat.succ_pos _, by have := p.1.isLt; omega, Nat.succ_pos _, by have := p.2.isLt; omega, by omega⟩
      · intro v hv
        have hs := (mem_oddIntList m n v).mp hv
        apply Fin.ext; dsimp only [bwd, fwd]
        rw [dite_eq_left ⟨hs.1, hs.2.1⟩, dite_eq_left ⟨hs.2.2.1, hs.2.2.2.1⟩]; dsimp only
        have heq := gridV_eq_of_eq m n (by omega : gridR m n v.castSucc - 1 + 1 = gridR m n v.castSucc)
          (by omega : gridC m n v.castSucc - 1 + 1 = gridC m n v.castSucc)
          (hR1 := by omega) (hC1 := by omega)
          (hR2 := (gridRC_bounds m n v.castSucc).1) (hC2 := (gridRC_bounds m n v.castSucc).2)
        exact (congrArg Fin.val heq).trans (congrArg Fin.val (gridV_reconstruct m n v.castSucc))
      · intro p _
        have hc : (bwd p).castSucc = gridV m n (p.1.val + 1) (p.2.val + 1) (by have := p.1.isLt; omega) (by have := p.2.isLt; omega) := Fin.ext rfl
        have hd := gridV_decode m n (p.1.val + 1) (p.2.val + 1) (by have := p.1.isLt; omega) (by have := p.2.isLt; omega)
        have hR : 0 < gridR m n (bwd p).castSucc ∧ gridR m n (bwd p).castSucc < m := by
          rw [hc, hd.1]; exact ⟨Nat.succ_pos _, by have := p.1.isLt; omega⟩
        have hC : 0 < gridC m n (bwd p).castSucc ∧ gridC m n (bwd p).castSucc < n := by
          rw [hc, hd.2]; exact ⟨Nat.succ_pos _, by have := p.2.isLt; omega⟩
        dsimp only [fwd]; rw [dite_eq_left hR, dite_eq_left hC]
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · change gridR m n (bwd p).castSucc - 1 = p.1.val; rw [hc, hd.1]; exact Nat.add_sub_cancel p.1.val 1
        · change gridC m n (bwd p).castSucc - 1 = p.2.val; rw [hc, hd.2]; exact Nat.add_sub_cancel p.2.val 1
  rw [hbij]
  -- Count `{(r, c) ∈ Fin a × Fin b : (r + c) % 2 = 1}` by induction on `a`!
  have hcount_box : ∀ a b : Nat,
      ((prodList (finList a) (finList b)).filter (fun p => decide ((p.1.val + p.2.val) % 2 = 1))).length =
      (a * b) / 2 := by
    intro a b
    have hprod_len : ∀ {α β : Type} (la : List α) (lb : List β) (p : α × β → Bool),
        ((prodList la lb).filter p).length =
        (la.map (fun x => (lb.filter (fun y => p (x, y))).length)).foldr (· + ·) 0 := by
      intro α β la lb p
      induction la with
      | nil => rfl
      | cons x xs ih =>
        unfold prodList; rw [List.flatMap_cons, List.filter_append, List.length_append, List.filter_map, List.length_map]
        simp only [List.map_cons, List.foldr_cons]; rw [← ih]; rfl
    have hfold_append : ∀ l1 l2 : List Nat, (l1 ++ l2).foldr (· + ·) 0 = l1.foldr (· + ·) 0 + l2.foldr (· + ·) 0 := by
      intro l1 l2; induction l1 with | nil => simp | cons x xs ih => simp [ih]; omega
    have hrow : ∀ r : Nat,
        ((finList b).filter (fun c => decide ((r + c.val) % 2 = 1))).length =
        if r % 2 = 0 then b / 2 else (b + 1) / 2 := by
      intro r
      cases b with
      | zero => simp [finList]
      | succ b' =>
        have h := count_fin_parity b' (r + 1)
        have hc : (finList (b' + 1)).filter (fun c => decide ((r + c.val) % 2 = 1)) =
                  (finList (b' + 1)).filter (fun c => decide ((c.val + (r + 1)) % 2 = 0)) := by
          apply List.filter_congr; intro c _
          by_cases h1 : (r + c.val) % 2 = 1
          · have h2 : (c.val + (r + 1)) % 2 = 0 := by omega
            rw [decide_eq_true h1, decide_eq_true h2]
          · have h2 : ¬((c.val + (r + 1)) % 2 = 0) := by omega
            rw [decide_eq_false h1, decide_eq_false h2]
        rw [hc, h]
        by_cases hr : r % 2 = 0
        · have hr1 : ¬((r + 1) % 2 = 0) := by omega
          rw [ite_eq_left hr, ite_eq_right hr1]
        · have hr1 : (r + 1) % 2 = 0 := by omega
          rw [ite_eq_right hr, ite_eq_left hr1]; omega
    induction a with
    | zero => simp [finList, prodList]
    | succ a' ih =>
      rw [hprod_len] at ih ⊢
      rw [finList_succ a', List.map_append, hfold_append, List.map_map]
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.add_zero, Fin.val_last]
      have hcast : (finList a').map ((fun x : Fin (a' + 1) => ((finList b).filter (fun y => decide ((x.val + y.val) % 2 = 1))).length) ∘ Fin.castSucc) =
                   (finList a').map (fun x : Fin a' => ((finList b).filter (fun y => decide ((x.val + y.val) % 2 = 1))).length) := rfl
      rw [hcast, ih, hrow a', Nat.add_one_mul]
      have hmod : (a' * b) % 2 = ((a' % 2) * (b % 2)) % 2 := Nat.mul_mod a' b 2
      by_cases ha : a' % 2 = 0 <;> by_cases hb : b % 2 = 0
      · rw [ha, hb] at hmod; simp only [Nat.zero_mul, Nat.zero_mod] at hmod
        rw [ite_eq_left ha]; omega
      · rw [ha] at hmod; simp only [Nat.zero_mul, Nat.zero_mod] at hmod
        rw [ite_eq_left ha]; omega
      · rw [hb] at hmod; simp only [Nat.mul_zero, Nat.zero_mod] at hmod
        rw [ite_eq_right ha]; omega
      · have ha1 : a' % 2 = 1 := by omega
        have hb1 : b % 2 = 1 := by omega
        rw [ha1, hb1] at hmod; have h1 : (a' * b) % 2 = 1 := hmod
        rw [ite_eq_right ha]; omega
  exact hcount_box (m - 1) (n - 1)

/-- Helper: transpose map on `oddIntList m n → oddIntList n m` sending `(R, C) ↦ (C, R)`. -/
def swapOddIdx (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (hpos : 0 < (oddIntList n m).length)
    (i : Fin (oddIntList m n).length) : Fin (oddIntList n m).length :=
  let vi := (oddIntList m n)[i]
  let R := gridR m n vi.castSucc
  let C := gridC m n vi.castSucc
  let w : Fin (gridN n m) :=
    if h : 0 < R ∧ R < m ∧ 0 < C ∧ C < n then
      ⟨(gridV n m C R (by omega) (by omega)).val, by
        unfold gridV
        have hne0 : ¬(C = 0 ∧ R = 0) := by omega
        rw [ite_eq_right hne0]; dsimp only
        have h1 : C * (m + 1) ≤ n * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
        have h2 : (n + 1) * (m + 1) = n * (m + 1) + (m + 1) := Nat.add_one_mul n (m + 1)
        have h3 := gridN_succ n m
        have h4 : 1 * (m + 1) ≤ C * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
        rw [Nat.one_mul] at h4; omega⟩
    else ⟨0, by
      have h3 := gridN_succ n m
      have : 2 * 2 ≤ (n + 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega); omega⟩
  match (finList (oddIntList n m).length).find? (fun k => decide ((oddIntList n m)[k] = w)) with
  | some k => k
  | none => ⟨0, hpos⟩

theorem swapOddIdx_spec (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (hpos : 0 < (oddIntList n m).length)
    (i : Fin (oddIntList m n).length) :
    gridR n m ((oddIntList n m)[swapOddIdx m n hm hn hpos i]).castSucc =
      gridC m n ((oddIntList m n)[i]).castSucc ∧
    gridC n m ((oddIntList n m)[swapOddIdx m n hm hn hpos i]).castSucc =
      gridR m n ((oddIntList m n)[i]).castSucc := by
  let vi := (oddIntList m n)[i]
  have hs := (mem_oddIntList m n vi).mp (List.getElem_mem i.isLt)
  let R := gridR m n vi.castSucc; let C := gridC m n vi.castSucc
  let w : Fin (gridN n m) :=
    if h : 0 < R ∧ R < m ∧ 0 < C ∧ C < n then
      ⟨(gridV n m C R (by omega) (by omega)).val, by
        unfold gridV
        have hne0 : ¬(C = 0 ∧ R = 0) := by omega
        rw [ite_eq_right hne0]; dsimp only
        have h1 : C * (m + 1) ≤ n * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
        have h2 : (n + 1) * (m + 1) = n * (m + 1) + (m + 1) := Nat.add_one_mul n (m + 1)
        have h3 := gridN_succ n m
        have h4 : 1 * (m + 1) ≤ C * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
        rw [Nat.one_mul] at h4; omega⟩
    else ⟨0, by
      have h3 := gridN_succ n m
      have : 2 * 2 ≤ (n + 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega); omega⟩
  have hw_cast : w.castSucc = gridV n m C R (by omega) (by omega) := by
    apply Fin.ext; dsimp only [w]; rw [dite_eq_left ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩]; rfl
  have hd := gridV_decode n m C R (by omega) (by omega)
  have hmem : w ∈ oddIntList n m := by
    rw [mem_oddIntList, hw_cast, hd.1, hd.2]
    exact ⟨hs.2.2.1, hs.2.2.2.1, hs.1, hs.2.1, by omega⟩
  rcases List.getElem_of_mem hmem with ⟨k, hk, heq⟩
  have hfind_eq : ∃ j : Fin (oddIntList n m).length,
      (finList (oddIntList n m).length).find? (fun x => decide ((oddIntList n m)[x] = w)) = some j ∧
      (oddIntList n m)[j] = w := by
    cases hf : (finList (oddIntList n m).length).find? (fun x => decide ((oddIntList n m)[x] = w)) with
    | none =>
      have hnone := List.find?_eq_none.mp hf ⟨k, hk⟩ (mem_finList _)
      exact False.elim (hnone (decide_eq_true heq))
    | some j =>
      have hsome : decide ((oddIntList n m)[j] = w) = true :=
        List.find?_some (p := fun x => decide ((oddIntList n m)[x] = w)) hf
      exact ⟨j, rfl, of_decide_eq_true hsome⟩
  rcases hfind_eq with ⟨j, hj_find, hj_eq⟩
  have hfwd_j : swapOddIdx m n hm hn hpos i = j := by
    unfold swapOddIdx; dsimp only; rw [hj_find]
  have hfind : (oddIntList n m)[swapOddIdx m n hm hn hpos i] = w :=
    (congrArg (fun x => (oddIntList n m)[x]) hfwd_j).trans hj_eq
  rw [hfind, hw_cast]; exact hd

/-- **Transpose Symmetry of `T(m, n)`**: `T m n = T n m` for all `m, n ≥ 1`. -/
theorem T_symm (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) : T m n = T n m := by
  suffices hInt : (T m n : Int) = (T n m : Int) from Int.ofNat.inj hInt
  rw [T_master m n hm hn, T_master n m hn hm, evenIntCount_symm m n]
  congr 1
  have hlen : (oddIntList m n).length = (oddIntList n m).length := by
    rw [oddIntList_length m n hm hn, oddIntList_length n m hn hm, Nat.mul_comm]
  by_cases h0 : (oddIntList m n).length = 0
  · have h0' : (oddIntList n m).length = 0 := by omega
    have hzero_det : ∀ {r : Nat} (A : Mat Int r r), r = 0 → det A = 1 := by
      intro r A hr; subst hr; rfl
    rw [hzero_det (oddIntLaplacian m n) h0, hzero_det (oddIntLaplacian n m) h0']
  · have hpos_nm : 0 < (oddIntList n m).length := by omega
    have hpos_mn : 0 < (oddIntList m n).length := by omega
    let fwd := swapOddIdx m n hm hn hpos_nm
    let bwd := swapOddIdx n m hn hm hpos_mn
    have hinv_l : ∀ i, bwd (fwd i) = i := by
      intro i
      have h1 := swapOddIdx_spec m n hm hn hpos_nm i
      have h2 := swapOddIdx_spec n m hn hm hpos_mn (fwd i)
      have hR : gridR m n ((oddIntList m n)[bwd (fwd i)]).castSucc = gridR m n ((oddIntList m n)[i]).castSucc :=
        h2.1.trans h1.2
      have hC : gridC m n ((oddIntList m n)[bwd (fwd i)]).castSucc = gridC m n ((oddIntList m n)[i]).castSucc :=
        h2.2.trans h1.1
      have hv : (oddIntList m n)[bwd (fwd i)] = (oddIntList m n)[i] := by
        apply Fin.ext
        change ((oddIntList m n)[bwd (fwd i)]).castSucc.val = ((oddIntList m n)[i]).castSucc.val
        rw [← gridV_reconstruct m n ((oddIntList m n)[bwd (fwd i)]).castSucc,
            ← gridV_reconstruct m n ((oddIntList m n)[i]).castSucc]
        exact congrArg Fin.val (gridV_eq_of_eq m n hR hC)
      exact Fin.ext (list_nodup_getElem_inj (nodup_oddIntList m n) (bwd (fwd i)).isLt i.isLt hv)
    have hinv_r : ∀ j, fwd (bwd j) = j := by
      intro j
      have h1 := swapOddIdx_spec n m hn hm hpos_mn j
      have h2 := swapOddIdx_spec m n hm hn hpos_nm (bwd j)
      have hR : gridR n m ((oddIntList n m)[fwd (bwd j)]).castSucc = gridR n m ((oddIntList n m)[j]).castSucc :=
        h2.1.trans h1.2
      have hC : gridC n m ((oddIntList n m)[fwd (bwd j)]).castSucc = gridC n m ((oddIntList n m)[j]).castSucc :=
        h2.2.trans h1.1
      have hv : (oddIntList n m)[fwd (bwd j)] = (oddIntList n m)[j] := by
        apply Fin.ext
        change ((oddIntList n m)[fwd (bwd j)]).castSucc.val = ((oddIntList n m)[j]).castSucc.val
        rw [← gridV_reconstruct n m ((oddIntList n m)[fwd (bwd j)]).castSucc,
            ← gridV_reconstruct n m ((oddIntList n m)[j]).castSucc]
        exact congrArg Fin.val (gridV_eq_of_eq n m hR hC)
      exact Fin.ext (list_nodup_getElem_inj (nodup_oddIntList n m) (fwd (bwd j)).isLt j.isLt hv)
    apply det_eq_of_bij hlen (oddIntLaplacian m n) (oddIntLaplacian n m) fwd bwd hinv_l hinv_r
    intro i j
    let Ri := gridR m n ((oddIntList m n)[i]).castSucc
    let Ci := gridC m n ((oddIntList m n)[i]).castSucc
    let Rj := gridR m n ((oddIntList m n)[j]).castSucc
    let Cj := gridC m n ((oddIntList m n)[j]).castSucc
    have hi := swapOddIdx_spec m n hm hn hpos_nm i
    have hj := swapOddIdx_spec m n hm hn hpos_nm j
    change (if i = j then (4 : Int) else if (Ri + 1 = Rj ∨ Rj + 1 = Ri) ∧ (Ci + 1 = Cj ∨ Cj + 1 = Ci) then -1 else 0) =
           (if fwd i = fwd j then (4 : Int)
            else if (gridR n m ((oddIntList n m)[fwd i]).castSucc + 1 = gridR n m ((oddIntList n m)[fwd j]).castSucc ∨
                     gridR n m ((oddIntList n m)[fwd j]).castSucc + 1 = gridR n m ((oddIntList n m)[fwd i]).castSucc) ∧
                    (gridC n m ((oddIntList n m)[fwd i]).castSucc + 1 = gridC n m ((oddIntList n m)[fwd j]).castSucc ∨
                     gridC n m ((oddIntList n m)[fwd j]).castSucc + 1 = gridC n m ((oddIntList n m)[fwd i]).castSucc) then -1 else 0)
    rw [hi.1, hi.2, hj.1, hj.2]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
    · have hne : fwd i ≠ fwd j := fun h => hij (by rw [← hinv_l i, ← hinv_l j, h])
      rw [ite_eq_right hij, ite_eq_right hne]
      by_cases h1 : (Ri + 1 = Rj ∨ Rj + 1 = Ri) ∧ (Ci + 1 = Cj ∨ Cj + 1 = Ci)
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.2, h1.1⟩]
      · rw [ite_eq_right h1, ite_eq_right (fun (h : _ ∧ _) => h1 ⟨h.2, h.1⟩)]

end A400778
