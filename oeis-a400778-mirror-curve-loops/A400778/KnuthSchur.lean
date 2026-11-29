import A400778.MirrorCurve

/-!
# Links 2 & 3: Knuth Line-Graph Reduction and Bipartite Schur Complement

Starting from Link 1 (`T_eq_det_wall`), this module proves over `Int` (with ZERO division):
1. **Link 2 (Knuth Line-Graph Reduction)** via `det_scaled_sylvester` (`c = 2`):
   `det (outLaplacian (wallDigraph m n hm hn).adjWeight) = 2 ^ ((m - 1) * (n - 1)) * det (gridOutLaplacian m n hm hn)`.
2. **Link 3 (Bipartite Schur Complement)** via block multiplication and `det_blockUpper`/`det_blockLower`:
   `2 ^ evenMidCount m n * det (gridOutLaplacian m n hm hn) = 2 ^ oddMidCount m n * det (evenFullLaplacian m n)`.
3. **Combined Parity Identity**:
   `(m - 1) * (n - 1) + oddMidCount m n = evenMidCount m n + 2 * evenIntCount m n`,
   yielding:
   `det (outLaplacian (wallDigraph m n hm hn).adjWeight) = 4 ^ evenIntCount m n * det (evenFullLaplacian m n)`.
-/

namespace A400778

/-! ### Elementary Helpers: Cancellation of `2^k` and Generic Sorting -/

theorem int_pow_pos (b : Int) (hb : 0 < b) (k : Nat) : (0 : Int) < b ^ k := by
  induction k with
  | zero => rw [Int.pow_zero]; omega
  | succ m ih =>
    rw [Int.pow_succ]
    exact Int.mul_pos ih hb

theorem int_mul_pow_cancel {b : Int} (hb : 0 < b) {k : Nat} {x y : Int}
    (h : b ^ k * x = b ^ k * y) : x = y := by
  have hpos := int_pow_pos b hb k
  have hne : b ^ k ≠ 0 := by omega
  exact Int.eq_of_mul_eq_mul_left hne h

theorem finList_succ (k : Nat) :
    finList (k + 1) = (finList k).map Fin.castSucc ++ [Fin.last k] := rfl

private theorem hWall_eq (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {r1 c1 r2 c2 : Nat} {hr1 : r1 ≤ m} {hc1 : c1 < n} {hr2 : r2 ≤ m} {hc2 : c2 < n}
    (hr : r1 = r2) (hc : c1 = c2) :
    hWall m n hm hn r1 c1 hr1 hc1 = hWall m n hm hn r2 c2 hr2 hc2 := by
  apply Fin.ext; dsimp only [hWall]; rw [hr, hc]

private theorem vWall_eq (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {r1 c1 r2 c2 : Nat} {hr1 : r1 < m} {hc1 : c1 ≤ n} {hr2 : r2 < m} {hc2 : c2 ≤ n}
    (hr : r1 = r2) (hc : c1 = c2) :
    vWall m n hm hn r1 c1 hr1 hc1 = vWall m n hm hn r2 c2 hr2 hc2 := by
  subst hr; subst hc; rfl

theorem finProd_pow_two_bool {n : Nat} (p : Fin n → Bool) :
    finProd (R := Int) (fun i => if p i then (2 : Int) else 1) =
    (2 : Int) ^ ((finList n).filter p).length := by
  have hlen : ∀ (k : Nat) (q : Fin k → Bool),
      finProd (R := Int) (fun i => if q i then (2 : Int) else 1) =
      (2 : Int) ^ ((finList k).filter q).length := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro q
      change finProd (R := Int) (fun i : Fin m => if q i.castSucc then (2 : Int) else 1) *
             (if q (Fin.last m) then (2 : Int) else 1) = _
      rw [ih (fun i => q i.castSucc)]
      have hfl : ((finList (m + 1)).filter q).length =
                 ((finList m).filter (fun i => q i.castSucc)).length +
                 (if q (Fin.last m) then 1 else 0) := by
        rw [finList_succ, List.filter_append, List.length_append, List.filter_map, List.length_map]
        simp only [List.filter_cons, List.filter_nil]
        cases q (Fin.last m) <;> rfl
      rw [hfl]
      cases q (Fin.last m)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Int.mul_one]
      · simp only [↓reduceIte, Int.pow_succ]
  exact hlen n p

/-- Generic insertion sort by `key : α → Nat` (ascending: `key a ≤ key b`). -/
def insertBy {α : Type} (key : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertBy key x ys

def sortBy {α : Type} (key : α → Nat) : List α → List α
  | [] => []
  | x :: xs => insertBy key x (sortBy key xs)

theorem mem_insertBy {α : Type} (key : α → Nat) (x z : α) (l : List α) :
    z ∈ insertBy key x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertBy]
  | cons y ys ih =>
    unfold insertBy
    by_cases h : key x ≤ key y
    · simp [h]
    · simp only [h, ↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | hmem)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)
      · rintro (rfl | rfl | hmem)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)

theorem mem_sortBy {α : Type} (key : α → Nat) (z : α) (l : List α) :
    z ∈ sortBy key l ↔ z ∈ l := by
  induction l with
  | nil => simp [sortBy]
  | cons x xs ih =>
    simp only [sortBy, mem_insertBy, List.mem_cons, ih]

theorem length_insertBy {α : Type} (key : α → Nat) (x : α) (l : List α) :
    (insertBy key x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    unfold insertBy
    split <;> simp [ih]

theorem length_sortBy {α : Type} (key : α → Nat) (l : List α) :
    (sortBy key l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortBy, length_insertBy, ih]

theorem nodup_insertBy {α : Type} (key : α → Nat) (x : α) (l : List α)
    (hx : x ∉ l) (hnd : l.Nodup) : (insertBy key x l).Nodup := by
  induction l with
  | nil => simp [insertBy]
  | cons y ys ih =>
    have hc := List.nodup_cons.mp hnd
    have hxy : x ≠ y := fun heq => hx (by simp [heq])
    have hxys : x ∉ ys := fun hm => hx (by simp [hm])
    unfold insertBy
    split
    · exact List.nodup_cons.mpr ⟨hx, hnd⟩
    · rw [List.nodup_cons]
      refine ⟨fun hm => ?_, ih hxys hc.2⟩
      rcases (mem_insertBy key x y ys).mp hm with rfl | hmem
      · exact hxy rfl
      · exact hc.1 hmem

theorem nodup_sortBy {α : Type} (key : α → Nat) (l : List α) (hnd : l.Nodup) :
    (sortBy key l).Nodup := by
  induction l with
  | nil => simp [sortBy]
  | cons x xs ih =>
    have hc := List.nodup_cons.mp hnd
    apply nodup_insertBy key x (sortBy key xs)
    · intro hm; exact hc.1 ((mem_sortBy key x xs).mp hm)
    · exact ih hc.2

theorem pairwise_insertBy {α : Type} (key : α → Nat) (x : α) (l : List α)
    (hp : l.Pairwise (fun a b => key a ≤ key b)) :
    (insertBy key x l).Pairwise (fun a b => key a ≤ key b) := by
  induction l with
  | nil => simp [insertBy]
  | cons y ys ih =>
    have hc := List.pairwise_cons.mp hp
    unfold insertBy
    by_cases h : key x ≤ key y
    · simp only [h, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mp hp⟩
      rcases List.mem_cons.mp hz with rfl | hys
      · exact h
      · exact Nat.le_trans h (hc.1 z hys)
    · simp only [h, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hc.2⟩
      rcases (mem_insertBy key x z ys).mp hz with rfl | hys
      · omega
      · exact hc.1 z hys

theorem pairwise_sortBy {α : Type} (key : α → Nat) (l : List α) :
    (sortBy key l).Pairwise (fun a b => key a ≤ key b) := by
  induction l with
  | nil => simp [sortBy]
  | cons x xs ih => exact pairwise_insertBy key x (sortBy key xs) ih

theorem getElem_le_of_pairwise {α : Type} {R : α → α → Prop} {l : List α}
    (hp : l.Pairwise R) {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    R l[i] l[j] := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    have hc := List.pairwise_cons.mp hp
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact hc.1 (xs[j']'(by simp at hj; omega)) (List.getElem_mem _)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih hc.2 (by simp at hi; omega) (by simp at hj; omega) (by omega)

/-! ### Grid Corners `Fin (gridN m n + 1)` and Line-Graph Maps `wallTail`, `wallHead` -/

/-- Number of non-root grid corners in the `(m+1) × (n+1)` grid: `(m+1)*(n+1) - 1`. -/
def gridN (m n : Nat) : Nat := (m + 1) * (n + 1) - 1

theorem gridN_succ (m n : Nat) : gridN m n + 1 = (m + 1) * (n + 1) := by
  unfold gridN
  have hpos : 1 ≤ (m + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n)
  omega

/-- Index of grid corner `(R, C)` (`0 ≤ R ≤ m, 0 ≤ C ≤ n`), placing root `(0, 0)` at `Fin.last (gridN m n)`. -/
def gridV (m n R C : Nat) (hR : R ≤ m) (hC : C ≤ n) : Fin (gridN m n + 1) :=
  if R = 0 ∧ C = 0 then
    Fin.last (gridN m n)
  else
    ⟨R * (n + 1) + C - 1, by
      rw [gridN_succ]
      have h1 : R * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) hR
      have h2 : (m + 1) * (n + 1) = m * (n + 1) + (n + 1) := Nat.add_one_mul m (n + 1)
      omega⟩

/-- Decode `v : Fin (gridN m n + 1)` back to `(R, C)`. -/
def gridR (m n : Nat) (v : Fin (gridN m n + 1)) : Nat :=
  (if v.val = gridN m n then 0 else v.val + 1) / (n + 1)

def gridC (m n : Nat) (v : Fin (gridN m n + 1)) : Nat :=
  (if v.val = gridN m n then 0 else v.val + 1) % (n + 1)

theorem gridRC_bounds (m n : Nat) (v : Fin (gridN m n + 1)) :
    gridR m n v ≤ m ∧ gridC m n v ≤ n := by
  unfold gridR gridC
  have hlt : (if v.val = gridN m n then 0 else v.val + 1) < (m + 1) * (n + 1) := by
    have hs := gridN_succ m n
    have hv := v.isLt
    split
    · exact Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n)
    · omega
  have hR : (if v.val = gridN m n then 0 else v.val + 1) / (n + 1) < m + 1 :=
    Nat.div_lt_of_lt_mul (Nat.mul_comm (m + 1) (n + 1) ▸ hlt)
  have hC : (if v.val = gridN m n then 0 else v.val + 1) % (n + 1) < n + 1 :=
    Nat.mod_lt _ (Nat.succ_pos n)
  omega

theorem gridV_decode (m n R C : Nat) (hR : R ≤ m) (hC : C ≤ n) :
    gridR m n (gridV m n R C hR hC) = R ∧ gridC m n (gridV m n R C hR hC) = C := by
  unfold gridR gridC gridV
  by_cases h0 : R = 0 ∧ C = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hpos : 1 ≤ R * (n + 1) + C := by
      by_cases hr0 : R = 0
      · have : C ≠ 0 := fun hc => h0 ⟨hr0, hc⟩; omega
      · have : 1 * (n + 1) ≤ R * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega); omega
    have hlt : R * (n + 1) + C < (m + 1) * (n + 1) := by
      have ha : R * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) hR
      have hb : (m + 1) * (n + 1) = m * (n + 1) + (n + 1) := Nat.add_one_mul m (n + 1)
      omega
    have hne : R * (n + 1) + C - 1 ≠ gridN m n := by have := gridN_succ m n; omega
    rw [ite_eq_right hne]
    have hadd : R * (n + 1) + C - 1 + 1 = R * (n + 1) + C := by omega
    rw [hadd]
    constructor
    · rw [Nat.mul_comm R (n + 1), Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem gridV_reconstruct (m n : Nat) (v : Fin (gridN m n + 1)) :
    gridV m n (gridR m n v) (gridC m n v) (gridRC_bounds m n v).1 (gridRC_bounds m n v).2 = v := by
  apply Fin.ext
  unfold gridV gridR gridC
  by_cases hlast : v.val = gridN m n
  · simp [hlast]
  · simp only [hlast, ↓reduceIte]
    have hdm : (v.val + 1) / (n + 1) * (n + 1) + (v.val + 1) % (n + 1) = v.val + 1 := by
      have := Nat.div_add_mod (v.val + 1) (n + 1); rw [Nat.mul_comm] at this; exact this
    have hne0 : ¬((v.val + 1) / (n + 1) = 0 ∧ (v.val + 1) % (n + 1) = 0) := by
      intro h; rw [h.1, h.2] at hdm; omega
    rw [ite_eq_right hne0]
    dsimp only; rw [hdm]; omega

theorem gridV_inj (m n : Nat) {R1 C1 R2 C2 : Nat} {hR1 : R1 ≤ m} {hC1 : C1 ≤ n} {hR2 : R2 ≤ m} {hC2 : C2 ≤ n}
    (h : gridV m n R1 C1 hR1 hC1 = gridV m n R2 C2 hR2 hC2) : R1 = R2 ∧ C1 = C2 := by
  have d1 := gridV_decode m n R1 C1 hR1 hC1
  have d2 := gridV_decode m n R2 C2 hR2 hC2
  rw [h] at d1
  exact ⟨d1.1.symm.trans d2.1, d1.2.symm.trans d2.2⟩

theorem gridV_eq_of_eq (m n : Nat) {R1 C1 R2 C2 : Nat} {hR1 : R1 ≤ m} {hC1 : C1 ≤ n} {hR2 : R2 ≤ m} {hC2 : C2 ≤ n}
    (hR : R1 = R2) (hC : C1 = C2) : gridV m n R1 C1 hR1 hC1 = gridV m n R2 C2 hR2 hC2 := by
  subst hR; subst hC; rfl

theorem gridV_zero (m n : Nat) : gridV m n 0 0 (Nat.zero_le m) (Nat.zero_le n) = Fin.last (gridN m n) := by
  simp [gridV]

/-- Tail corner of wall `w` in the canonically oriented grid `K_{m,n}`:
    H-walls go Even → Odd; V-walls go Odd → Even. -/
def wallTail (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (w : Fin (wallN m n + 1)) : Fin (gridN m n + 1) :=
  if hw : w.val < (m + 1) * n then
    let R := w.val / n
    let c := w.val % n
    have hR : R ≤ m := by have := Nat.div_lt_of_lt_mul (Nat.mul_comm (m + 1) n ▸ hw); omega
    have hc : c < n := Nat.mod_lt _ hn
    gridV m n R (c + (R + c) % 2) hR (by omega)
  else
    let t := if w.val = wallN m n then 0 else w.val - (m + 1) * n + 1
    let r := t / (n + 1)
    let C := t % (n + 1)
    have ht : t < m * (n + 1) := by
      have hws := wallN_succ m n hm hn
      have hlt := w.isLt
      dsimp only [t]; split
      · exact Nat.mul_pos hm (Nat.succ_pos n)
      · omega
    have hr : r < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m (n + 1) ▸ ht)
    have hC : C ≤ n := by have := Nat.mod_lt t (by omega : 0 < n + 1); omega
    gridV m n (r + (1 - (r + C) % 2)) C (by omega) hC

/-- Head corner of wall `w` in the canonically oriented grid `K_{m,n}`. -/
def wallHead (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (w : Fin (wallN m n + 1)) : Fin (gridN m n + 1) :=
  if hw : w.val < (m + 1) * n then
    let R := w.val / n
    let c := w.val % n
    have hR : R ≤ m := by have := Nat.div_lt_of_lt_mul (Nat.mul_comm (m + 1) n ▸ hw); omega
    have hc : c < n := Nat.mod_lt _ hn
    gridV m n R (c + (1 - (R + c) % 2)) hR (by omega)
  else
    let t := if w.val = wallN m n then 0 else w.val - (m + 1) * n + 1
    let r := t / (n + 1)
    let C := t % (n + 1)
    have ht : t < m * (n + 1) := by
      have hws := wallN_succ m n hm hn
      have hlt := w.isLt
      dsimp only [t]; split
      · exact Nat.mul_pos hm (by omega : 0 < n + 1)
      · omega
    have hr : r < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m (n + 1) ▸ ht)
    have hC : C ≤ n := by have := Nat.mod_lt t (by omega : 0 < n + 1); omega
    gridV m n (r + (r + C) % 2) C (by omega) hC

theorem wallTail_hWall (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (R c : Nat) (hR : R ≤ m) (hc : c < n) :
    wallTail m n hm hn (hWall m n hm hn R c hR hc) = gridV m n R (c + (R + c) % 2) hR (by omega) := by
  unfold wallTail
  have hw := hWall_lt m n hm hn R c hR hc
  rw [dite_eq_left hw]
  have hdiv : (hWall m n hm hn R c hR hc).val / n = R := by
    dsimp only [hWall]; rw [Nat.mul_comm R n, Nat.mul_add_div hn, Nat.div_eq_of_lt hc, Nat.add_zero]
  have hmod : (hWall m n hm hn R c hR hc).val % n = c := by
    dsimp only [hWall]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
  exact gridV_eq_of_eq m n hdiv (by rw [hdiv, hmod])

theorem wallHead_hWall (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (R c : Nat) (hR : R ≤ m) (hc : c < n) :
    wallHead m n hm hn (hWall m n hm hn R c hR hc) = gridV m n R (c + (1 - (R + c) % 2)) hR (by omega) := by
  unfold wallHead
  have hw := hWall_lt m n hm hn R c hR hc
  rw [dite_eq_left hw]
  have hdiv : (hWall m n hm hn R c hR hc).val / n = R := by
    dsimp only [hWall]; rw [Nat.mul_comm R n, Nat.mul_add_div hn, Nat.div_eq_of_lt hc, Nat.add_zero]
  have hmod : (hWall m n hm hn R c hR hc).val % n = c := by
    dsimp only [hWall]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
  exact gridV_eq_of_eq m n hdiv (by rw [hdiv, hmod])

private theorem vWall_t_val (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (r C : Nat) (hr : r < m) (hC : C ≤ n) :
    (if (vWall m n hm hn r C hr hC).val = wallN m n then 0
     else (vWall m n hm hn r C hr hC).val - (m + 1) * n + 1) = r * (n + 1) + C := by
  unfold vWall
  by_cases h0 : r = 0 ∧ C = 0
  · simp [h0]
  · rw [ite_eq_right h0]
    have hpos : 1 ≤ r * (n + 1) + C := by
      by_cases hr0 : r = 0
      · have : C ≠ 0 := fun hc => h0 ⟨hr0, hc⟩; omega
      · have : 1 * (n + 1) ≤ r * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega); omega
    have hlt : r * (n + 1) + C < m * (n + 1) := by
      have ha : (r + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) hr
      have hb : (r + 1) * (n + 1) = r * (n + 1) + (n + 1) := Nat.add_one_mul r (n + 1)
      omega
    have hws := wallN_succ m n hm hn
    have hne : (m + 1) * n + (r * (n + 1) + C - 1) ≠ wallN m n := by omega
    dsimp only; rw [ite_eq_right hne]; omega

theorem wallTail_vWall (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (r C : Nat) (hr : r < m) (hC : C ≤ n) :
    wallTail m n hm hn (vWall m n hm hn r C hr hC) = gridV m n (r + (1 - (r + C) % 2)) C (by omega) hC := by
  unfold wallTail
  have hw := vWall_ge m n hm hn r C hr hC
  have hnlt : ¬((vWall m n hm hn r C hr hC).val < (m + 1) * n) := by omega
  rw [dite_eq_right hnlt]
  have ht := vWall_t_val m n hm hn r C hr hC
  have hdiv : (if (vWall m n hm hn r C hr hC).val = wallN m n then 0
               else (vWall m n hm hn r C hr hC).val - (m + 1) * n + 1) / (n + 1) = r := by
    rw [ht, Nat.mul_comm r (n + 1), Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod : (if (vWall m n hm hn r C hr hC).val = wallN m n then 0
               else (vWall m n hm hn r C hr hC).val - (m + 1) * n + 1) % (n + 1) = C := by
    rw [ht, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  exact gridV_eq_of_eq m n (by rw [hdiv, hmod]) hmod

theorem wallHead_vWall (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (r C : Nat) (hr : r < m) (hC : C ≤ n) :
    wallHead m n hm hn (vWall m n hm hn r C hr hC) = gridV m n (r + (r + C) % 2) C (by omega) hC := by
  unfold wallHead
  have hw := vWall_ge m n hm hn r C hr hC
  have hnlt : ¬((vWall m n hm hn r C hr hC).val < (m + 1) * n) := by omega
  rw [dite_eq_right hnlt]
  have ht := vWall_t_val m n hm hn r C hr hC
  have hdiv : (if (vWall m n hm hn r C hr hC).val = wallN m n then 0
               else (vWall m n hm hn r C hr hC).val - (m + 1) * n + 1) / (n + 1) = r := by
    rw [ht, Nat.mul_comm r (n + 1), Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod : (if (vWall m n hm hn r C hr hC).val = wallN m n then 0
               else (vWall m n hm hn r C hr hC).val - (m + 1) * n + 1) % (n + 1) = C := by
    rw [ht, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  exact gridV_eq_of_eq m n (by rw [hdiv, hmod]) hmod

/-- Every non-root wall `a : Fin (wallN m n)` has `wallHead a.castSucc ≠ Fin.last (gridN m n)`. -/
theorem wallHead_ne_last (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (a : Fin (wallN m n)) :
    (wallHead m n hm hn a.castSucc).val < gridN m n := by
  have hlt := (wallHead m n hm hn a.castSucc).isLt
  have hne : wallHead m n hm hn a.castSucc ≠ Fin.last (gridN m n) := by
    intro heq
    rw [← gridV_zero m n] at heq
    by_cases hw : a.castSucc.val < (m + 1) * n
    · have hrec := hWall_reconstruct m n hm hn a.castSucc hw
      rw [← hrec, wallHead_hWall] at heq
      have hrc := gridV_inj m n heq
      omega
    · have hrec := vWall_reconstruct m n hm hn a.castSucc hw
      dsimp only at hrec
      rw [← hrec, wallHead_vWall] at heq
      have hrc := gridV_inj m n heq
      have hne_last : a.castSucc.val ≠ wallN m n := by
        simp only [Fin.val_castSucc]; have := a.isLt; omega
      have hdm : ((a.castSucc.val - (m + 1) * n + 1) / (n + 1)) * (n + 1) +
                 (a.castSucc.val - (m + 1) * n + 1) % (n + 1) = a.castSucc.val - (m + 1) * n + 1 := by
        have := Nat.div_add_mod (a.castSucc.val - (m + 1) * n + 1) (n + 1)
        rw [Nat.mul_comm] at this; exact this
      rw [ite_eq_right hne_last] at hrc
      have hge0 : 0 ≤ (a.castSucc.val - (m + 1) * n + 1) / (n + 1) := Nat.zero_le _
      have hr0 : (a.castSucc.val - (m + 1) * n + 1) / (n + 1) = 0 := by omega
      have hc0 : (a.castSucc.val - (m + 1) * n + 1) % (n + 1) = 0 := hrc.2
      rw [hr0, hc0] at hdm; omega
  have hvne : (wallHead m n hm hn a.castSucc).val ≠ gridN m n :=
    fun hv => hne (Fin.ext (by simpa using hv))
  omega

/-- Head corner of a non-root wall `a : Fin (wallN m n)` as a non-root vertex `Fin (gridN m n)`. -/
def wallHeadV (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (a : Fin (wallN m n)) : Fin (gridN m n) :=
  ⟨(wallHead m n hm hn a.castSucc).val, wallHead_ne_last m n hm hn a⟩

/-- **Exact Line-Graph Adjacency**:
    `(wallDigraph m n hm hn).adjWeight a b = 1` iff `wallHead a.castSucc = wallTail b`! -/
theorem wallDigraph_adjWeight_eq_lineGraph (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (a : Fin (wallN m n)) (b : Fin (wallN m n + 1)) :
    (wallDigraph m n hm hn).adjWeight a b =
    if wallHead m n hm hn a.castSucc = wallTail m n hm hn b then 1 else 0 := by
  have hiff : (wallDigraph m n hm hn).adjWeight a b = 1 ↔
              wallHead m n hm hn a.castSucc = wallTail m n hm hn b := by
    rw [(wallDigraph m n hm hn).adjWeight_eq_one_iff]
    dsimp only [wallDigraph]
    by_cases ha : a.castSucc.val < (m + 1) * n
    · -- `a` is H-wall `H(R, c)`!
      let R := a.castSucc.val / n
      let c := a.castSucc.val % n
      have hR : R ≤ m := by have := Nat.div_lt_of_lt_mul (Nat.mul_comm (m + 1) n ▸ ha); omega
      have hc : c < n := Nat.mod_lt _ hn
      have ha_rec : hWall m n hm hn R c hR hc = a.castSucc := hWall_reconstruct m n hm hn a.castSucc ha
      have hhead : wallHead m n hm hn a.castSucc = gridV m n R (c + (1 - (R + c) % 2)) hR (by omega) := by
        rw [← ha_rec]; exact wallHead_hWall m n hm hn R c hR hc
      let C := c + (1 - (R + c) % 2)
      have hC_odd : (R + C) % 2 = 1 := by dsimp only [C]; omega
      have hout0_dst : wallDst m n hm hn (wallOut0 m n hm hn a.castSucc) =
          vWall m n hm hn (if R = 0 then 0 else R - 1) C (by split <;> omega) (by omega) := by
        dsimp only [wallOut0]; rw [dite_eq_left ha]
        by_cases hR0 : R = 0
        · rw [dite_eq_left hR0, wallDst_segIdx, ite_eq_right (by dsimp only [C] at hC_odd; omega)]
          exact vWall_eq m n hm hn (by simp [hR0]) rfl
        · rw [dite_eq_right hR0, wallDst_segIdx]
          have hge1 : 1 ≤ R := Nat.pos_of_ne_zero hR0
          rw [ite_eq_right (by dsimp only [R, c, C] at hC_odd hge1 ⊢; omega)]
          exact vWall_eq m n hm hn (by change R - 1 = _; rw [ite_eq_right hR0]) rfl
      have hout1_dst : wallDst m n hm hn (wallOut1 m n hm hn a.castSucc) =
          vWall m n hm hn (if R = m then m - 1 else R) C (by split <;> omega) (by omega) := by
        dsimp only [wallOut1]; rw [dite_eq_left ha]
        by_cases hRm : R = m
        · rw [dite_eq_left hRm, wallDst_segIdx, ite_eq_right (by dsimp only [R, c, C] at hC_odd hRm ⊢; omega)]
          exact vWall_eq m n hm hn (by rw [ite_eq_left hRm]) rfl
        · rw [dite_eq_right hRm, wallDst_segIdx, ite_eq_right (by dsimp only [R, c, C] at hC_odd ⊢; omega)]
          exact vWall_eq m n hm hn (by change R = _; rw [ite_eq_right hRm]) rfl
      rw [hout0_dst, hout1_dst, hhead]
      constructor
      · intro h
        rcases h with hb | hb <;> rw [← hb, wallTail_vWall]
        · apply gridV_eq_of_eq _ _ _ rfl
          by_cases hR0 : R = 0
          · simp only [hR0, ↓reduceIte]; omega
          · have hge1 : 1 ≤ R := Nat.pos_of_ne_zero hR0
            simp only [hR0, ↓reduceIte]; omega
        · apply gridV_eq_of_eq _ _ _ rfl
          by_cases hRm : R = m <;> simp only [hRm, ↓reduceIte] <;> omega
      · intro htail
        by_cases hb : b.val < (m + 1) * n
        · have hb_rec := hWall_reconstruct m n hm hn b hb
          rw [← hb_rec, wallTail_hWall] at htail
          have hrc := gridV_inj m n htail
          omega
        · have hb_rec := vWall_reconstruct m n hm hn b hb
          dsimp only at hb_rec
          let tb := if b.val = wallN m n then 0 else b.val - (m + 1) * n + 1
          let rb := tb / (n + 1)
          let Cb := tb % (n + 1)
          have htb : tb < m * (n + 1) := by
            have hws := wallN_succ m n hm hn; have := b.isLt; dsimp only [tb]
            split
            · exact Nat.mul_pos hm (by omega : 0 < n + 1)
            · omega
          have hrb : rb < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m (n + 1) ▸ htb)
          have hCb : Cb ≤ n := by have := Nat.mod_lt tb (by omega : 0 < n + 1); omega
          have hb_eq : vWall m n hm hn rb Cb hrb hCb = b := hb_rec
          rw [← hb_eq, wallTail_vWall] at htail
          have hrc := gridV_inj m n htail
          have hcases : rb = R ∨ rb + 1 = R := by omega
          rcases hcases with h1 | h2
          · right; rw [← hb_eq]
            apply vWall_eq m n hm hn
            · have hnem : R ≠ m := by omega
              rw [ite_eq_right hnem]; exact h1.symm
            · exact hrc.2
          · left; rw [← hb_eq]
            apply vWall_eq m n hm hn
            · have hne0 : R ≠ 0 := by intro h; rw [h] at h2; exact Nat.succ_ne_zero rb h2
              rw [ite_eq_right hne0, ← h2]; exact Nat.add_sub_cancel rb 1
            · exact hrc.2
    · -- `a` is V-wall `V(r, C)`!
      have ha_rec := vWall_reconstruct m n hm hn a.castSucc ha
      dsimp only at ha_rec
      let ta := if a.castSucc.val = wallN m n then 0 else a.castSucc.val - (m + 1) * n + 1
      let r := ta / (n + 1)
      let C := ta % (n + 1)
      have hta : ta < m * (n + 1) := by
        have hws := wallN_succ m n hm hn; have := a.castSucc.isLt; dsimp only [ta]
        split
        · exact Nat.mul_pos hm (by omega : 0 < n + 1)
        · omega
      have hr : r < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m (n + 1) ▸ hta)
      have hC : C ≤ n := by have := Nat.mod_lt ta (by omega : 0 < n + 1); omega
      have ha_eq : vWall m n hm hn r C hr hC = a.castSucc := ha_rec
      have hhead : wallHead m n hm hn a.castSucc = gridV m n (r + (r + C) % 2) C (by omega) hC := by
        rw [← ha_eq]; exact wallHead_vWall m n hm hn r C hr hC
      let R := r + (r + C) % 2
      have hR_even : (R + C) % 2 = 0 := by dsimp only [R]; omega
      have hout0_dst : wallDst m n hm hn (wallOut0 m n hm hn a.castSucc) =
          hWall m n hm hn R (if C = 0 then 0 else C - 1) (by omega) (by split <;> omega) := by
        dsimp only [wallOut0]; rw [dite_eq_right ha]
        by_cases hC0 : C = 0
        · change wallDst m n hm hn (if h : C = 0 then _ else _) = _
          rw [dite_eq_left hC0, wallDst_segIdx, ite_eq_left (by dsimp only [R, r, C, ta] at hR_even hC0 ⊢; omega)]
          exact hWall_eq m n hm hn rfl (by simp [C, ta, hC0])
        · change wallDst m n hm hn (if h : C = 0 then _ else _) = _
          rw [dite_eq_right hC0, wallDst_segIdx]
          have hge1 : 1 ≤ C := Nat.pos_of_ne_zero hC0
          rw [ite_eq_left (by dsimp only [R, r, C, ta] at hR_even hge1 ⊢; omega)]
          exact hWall_eq m n hm hn rfl (by change C - 1 = _; rw [ite_eq_right hC0])
      have hout1_dst : wallDst m n hm hn (wallOut1 m n hm hn a.castSucc) =
          hWall m n hm hn R (if C = n then n - 1 else C) (by omega) (by split <;> omega) := by
        dsimp only [wallOut1]; rw [dite_eq_right ha]
        by_cases hCn : C = n
        · change wallDst m n hm hn (if h : C = n then _ else _) = _
          rw [dite_eq_left hCn, wallDst_segIdx, ite_eq_left (by dsimp only [R, r, C, ta] at hR_even hCn ⊢; omega)]
          exact hWall_eq m n hm hn rfl (by rw [ite_eq_left hCn])
        · change wallDst m n hm hn (if h : C = n then _ else _) = _
          rw [dite_eq_right hCn, wallDst_segIdx, ite_eq_left (by dsimp only [R, r, C, ta] at hR_even ⊢; omega)]
          exact hWall_eq m n hm hn rfl (by change C = _; rw [ite_eq_right hCn])
      rw [hout0_dst, hout1_dst, hhead]
      constructor
      · intro h
        rcases h with hb | hb <;> rw [← hb, wallTail_hWall]
        · apply gridV_eq_of_eq _ _ rfl
          by_cases hC0 : C = 0
          · simp only [hC0, ↓reduceIte]; omega
          · have hge1 : 1 ≤ C := Nat.pos_of_ne_zero hC0
            simp only [hC0, ↓reduceIte]; omega
        · apply gridV_eq_of_eq _ _ rfl
          by_cases hCn : C = n <;> simp only [hCn, ↓reduceIte] <;> omega
      · intro htail
        by_cases hb : b.val < (m + 1) * n
        · have hb_rec := hWall_reconstruct m n hm hn b hb
          let Rb := b.val / n
          let cb := b.val % n
          have hRb : Rb ≤ m := by have := Nat.div_lt_of_lt_mul (Nat.mul_comm (m + 1) n ▸ hb); omega
          have hcb : cb < n := Nat.mod_lt _ hn
          have hb_eq : hWall m n hm hn Rb cb hRb hcb = b := hb_rec
          rw [← hb_eq, wallTail_hWall] at htail
          have hrc := gridV_inj m n htail
          have hcases : cb = C ∨ cb + 1 = C := by omega
          rcases hcases with h1 | h2
          · right; rw [← hb_eq]
            apply hWall_eq m n hm hn hrc.1
            have hnen : C ≠ n := by omega
            rw [ite_eq_right hnen]; exact h1.symm
          · left; rw [← hb_eq]
            apply hWall_eq m n hm hn hrc.1
            have hne0 : C ≠ 0 := by omega
            rw [ite_eq_right hne0]; omega
        · -- `b` is a V-wall: its tail is Odd, impossible since `(R, C)` is Even!
          have hb_rec := vWall_reconstruct m n hm hn b hb
          dsimp only at hb_rec
          rw [← hb_rec, wallTail_vWall] at htail
          have hrc := gridV_inj m n htail
          omega
  by_cases h : wallHead m n hm hn a.castSucc = wallTail m n hm hn b
  · rw [ite_eq_left h]; exact hiff.mpr h
  · rw [ite_eq_right h]
    have h01 : (wallDigraph m n hm hn).adjWeight a b = 0 ∨ (wallDigraph m n hm hn).adjWeight a b = 1 := by
      unfold Deg12Digraph.adjWeight; split <;> first | exact Or.inr rfl | exact Or.inl rfl
    rcases h01 with h0 | h1
    · exact h0
    · exact False.elim (h (hiff.mp h1))

/-! ### Link 2: Knuth Line-Graph Reduction `det(L_out(G)) = 2^((m-1)(n-1)) * det(L_out(K))` -/

/-- Out-degree of corner `v` in `K_{m,n}`: Even corners have horizontal out-edges (`2` if `0 < C < n`, else `1`);
    Odd corners have vertical out-edges (`2` if `0 < R < m`, else `1`). -/
def gridOutDeg (m n : Nat) (v : Fin (gridN m n + 1)) : Nat :=
  let R := gridR m n v
  let C := gridC m n v
  if (R + C) % 2 = 0 then
    if 0 < C ∧ C < n then 2 else 1
  else
    if 0 < R ∧ R < m then 2 else 1

/-- Adjacency predicate in `K_{m,n}` between non-root corners `u, v : Fin (gridN m n)`. -/
def gridAdj (m n : Nat) (u v : Fin (gridN m n)) : Bool :=
  let Ru := gridR m n u.castSucc
  let Cu := gridC m n u.castSucc
  let Rv := gridR m n v.castSucc
  let Cv := gridC m n v.castSucc
  if (Ru + Cu) % 2 = 0 then
    decide (Ru = Rv ∧ (Cu + 1 = Cv ∨ Cv + 1 = Cu))
  else
    decide (Cu = Cv ∧ (Ru + 1 = Rv ∨ Rv + 1 = Ru))

/-- Out-Laplacian of `K_{m,n}` with root `(0, 0)` deleted: `gridOutLaplacian m n`. -/
def gridOutLaplacian (m n : Nat) : Mat Int (gridN m n) (gridN m n) :=
  fun u v =>
    if u = v then (gridOutDeg m n u.castSucc : Int)
    else if gridAdj m n u v then -1
    else 0

/-- Out-degree of non-root wall `a` in `wallDigraph` equals `gridOutDeg` of `wallHead a`! -/
theorem wallOutDeg_eq_gridOutDeg (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (a : Fin (wallN m n)) :
    (if wallIsDeg2 m n a.castSucc then (2 : Int) else 1) =
    (gridOutDeg m n (wallHead m n hm hn a.castSucc) : Int) := by
  by_cases ha : a.castSucc.val < (m + 1) * n
  · have ha_rec := hWall_reconstruct m n hm hn a.castSucc ha
    rw [← ha_rec, wallHead_hWall]
    unfold gridOutDeg wallIsDeg2
    have hd := gridV_decode m n (a.castSucc.val / n) (a.castSucc.val % n + (1 - (a.castSucc.val / n + a.castSucc.val % n) % 2))
      (by have := Nat.div_lt_of_lt_mul (Nat.mul_comm (m + 1) n ▸ ha); omega)
      (by have := Nat.mod_lt a.castSucc.val hn; omega)
    rw [hd.1, hd.2]
    have hodd : ¬((a.castSucc.val / n + (a.castSucc.val % n + (1 - (a.castSucc.val / n + a.castSucc.val % n) % 2))) % 2 = 0) := by omega
    rw [ite_eq_right hodd]
    have hwlt := hWall_lt m n hm hn (a.castSucc.val / n) (a.castSucc.val % n)
      (by have := Nat.div_lt_of_lt_mul (Nat.mul_comm (m + 1) n ▸ ha); omega) (Nat.mod_lt _ hn)
    rw [ite_eq_left hwlt]
    have hdiv : (hWall m n hm hn (a.castSucc.val / n) (a.castSucc.val % n)
        (by have := Nat.div_lt_of_lt_mul (Nat.mul_comm (m + 1) n ▸ ha); omega) (Nat.mod_lt _ hn)).val / n = a.castSucc.val / n := by
      dsimp only [hWall]
      rw [Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt (Nat.mod_lt _ hn), Nat.add_zero]
    rw [hdiv]
    by_cases hInt : 0 < a.castSucc.val / n ∧ a.castSucc.val / n < m
    · rw [decide_eq_true hInt, ite_eq_left rfl, ite_eq_left hInt]; rfl
    · rw [decide_eq_false hInt, ite_eq_right Bool.false_ne_true, ite_eq_right hInt]; rfl
  · have ha_rec := vWall_reconstruct m n hm hn a.castSucc ha
    dsimp only at ha_rec
    have hne_last : a.castSucc.val ≠ wallN m n := by
      simp only [Fin.val_castSucc]; have := a.isLt; omega
    let t := a.castSucc.val - (m + 1) * n + 1
    have ht_if : (if a.castSucc.val = wallN m n then 0 else a.castSucc.val - (m + 1) * n + 1) = t :=
      ite_eq_right hne_last
    have ht : t < m * (n + 1) := by have := wallN_succ m n hm hn; have := a.isLt; omega
    have hr : t / (n + 1) < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m (n + 1) ▸ ht)
    have hC : t % (n + 1) ≤ n := by have := Nat.mod_lt t (by omega : 0 < n + 1); omega
    have ha_eq : vWall m n hm hn (t / (n + 1)) (t % (n + 1)) hr hC = a.castSucc := by
      refine Eq.trans ?_ ha_rec
      apply vWall_eq m n hm hn <;> rw [ht_if]
    rw [← ha_eq, wallHead_vWall]
    unfold gridOutDeg wallIsDeg2
    have hd := gridV_decode m n (t / (n + 1) + (t / (n + 1) + t % (n + 1)) % 2) (t % (n + 1)) (by omega) hC
    rw [hd.1, hd.2]
    have hev : (t / (n + 1) + (t / (n + 1) + t % (n + 1)) % 2 + t % (n + 1)) % 2 = 0 := by omega
    rw [ite_eq_left hev]
    rw [ha_eq, ite_eq_right ha, ite_eq_right hne_last]
    change (if decide (0 < t % (n + 1) ∧ t % (n + 1) < n) = true then (2 : Int) else 1) =
           ((if 0 < t % (n + 1) ∧ t % (n + 1) < n then 2 else 1 : Nat) : Int)
    by_cases hInt : 0 < t % (n + 1) ∧ t % (n + 1) < n
    · rw [decide_eq_true hInt, ite_eq_left rfl, ite_eq_left hInt]; rfl
    · rw [decide_eq_false hInt, ite_eq_right Bool.false_ne_true, ite_eq_right hInt]; rfl

/-- For every non-root wall `a`, its out-degree in `wallDigraph` equals `if wallIsDeg2 a then 2 else 1`. -/
theorem wallDigraph_outLaplacian_diag (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (a : Fin (wallN m n)) :
    outLaplacian (wallDigraph m n hm hn).adjWeight a a =
    if wallIsDeg2 m n a.castSucc then 2 else 1 := by
  unfold outLaplacian
  simp only [↓reduceIte]
  let G := wallDigraph m n hm hn
  let v0 := G.dst (G.out0 a.castSucc)
  let v1 := G.dst (G.out1 a.castSucc)
  by_cases hd2 : wallIsDeg2 m n a.castSucc = true
  · rw [ite_eq_left hd2]
    have hne : v0 ≠ v1 := fun h =>
      G.out_deg2_ne a.castSucc hd2 (G.simple _ _ ((G.src_out0 _).trans (G.src_out1 _).symm) h)
    have hw : ∀ t : Fin (wallN m n + 1),
        (G.adjWeight a t : Int) = CRing.add (if t = v0 then (1 : Int) else 0) (if t = v1 then (1 : Int) else 0) := by
      intro t
      by_cases h0 : t = v0
      · subst h0
        have hne' : v0 ≠ v1 := hne
        rw [ite_eq_left rfl, ite_eq_right hne']; change (G.adjWeight a v0 : Int) = 1 + 0
        rw [Int.add_zero]
        have h1 : G.adjWeight a v0 = 1 := (G.adjWeight_eq_one_iff a v0).mpr (Or.inl rfl)
        rw [h1]; rfl
      · by_cases h1 : t = v1
        · subst h1
          rw [ite_eq_right h0, ite_eq_left rfl]; change (G.adjWeight a v1 : Int) = 0 + 1
          rw [Int.zero_add]
          have h1' : G.adjWeight a v1 = 1 := (G.adjWeight_eq_one_iff a v1).mpr (Or.inr rfl)
          rw [h1']; rfl
        · rw [ite_eq_right h0, ite_eq_right h1]; change (G.adjWeight a t : Int) = 0 + 0
          rw [Int.add_zero]
          have hzero : G.adjWeight a t = 0 := by
            unfold Deg12Digraph.adjWeight
            have hnot : ¬(G.dst (G.out0 a.castSucc) = t ∨ G.dst (G.out1 a.castSucc) = t) :=
              fun hor => hor.elim (fun e => h0 e.symm) (fun e => h1 e.symm)
            rw [ite_eq_right hnot]
          rw [hzero]; rfl
    rw [finSum_congr hw, finSum_add, finSum_single v0, finSum_single v1]
    · simp only [↓reduceIte]; rfl
    · intro t ht; rw [ite_eq_right ht]; rfl
    · intro t ht; rw [ite_eq_right ht]; rfl
  · have hdf : wallIsDeg2 m n a.castSucc = false := by cases h : wallIsDeg2 m n a.castSucc <;> simp_all
    rw [ite_eq_right hd2]
    have h01 : v0 = v1 := congrArg G.dst (G.out_deg1_eq a.castSucc hdf).symm
    rw [finSum_single v0]
    · have h1 : G.adjWeight a v0 = 1 := (G.adjWeight_eq_one_iff a v0).mpr (Or.inl rfl)
      rw [h1]; rfl
    · intro t ht
      have hzero : G.adjWeight a t = 0 := by
        unfold Deg12Digraph.adjWeight
        have hnot : ¬(G.dst (G.out0 a.castSucc) = t ∨ G.dst (G.out1 a.castSucc) = t) :=
          fun hor => hor.elim (fun e => ht e.symm) (fun e => ht (h01.trans e).symm)
        rw [ite_eq_right hnot]
      rw [hzero]; rfl

/-- Exact edge count of `K_{m,n}`: for `u, v : Fin (gridN m n)`, the number of non-root walls `a`
    with `wallTail a = u` and `wallHeadV a = v` is `1` if `gridAdj u v` else `0`! -/
theorem wall_edge_count_eq_gridAdj (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (u v : Fin (gridN m n)) :
    finSum (R := Int) (fun a : Fin (wallN m n) =>
      if wallTail m n hm hn a.castSucc = u.castSucc ∧ wallHeadV m n hm hn a = v then 1 else 0) =
    if gridAdj m n u v then 1 else 0 := by
  let Ru := gridR m n u.castSucc
  let Cu := gridC m n u.castSucc
  let Rv := gridR m n v.castSucc
  let Cv := gridC m n v.castSucc
  have hRu : Ru ≤ m := (gridRC_bounds m n u.castSucc).1
  have hCu : Cu ≤ n := (gridRC_bounds m n u.castSucc).2
  have hRv : Rv ≤ m := (gridRC_bounds m n v.castSucc).1
  have hCv : Cv ≤ n := (gridRC_bounds m n v.castSucc).2
  have hu_rec : gridV m n Ru Cu hRu hCu = u.castSucc := gridV_reconstruct m n u.castSucc
  have hv_rec : gridV m n Rv Cv hRv hCv = v.castSucc := gridV_reconstruct m n v.castSucc
  have hmatch_iff : ∀ a : Fin (wallN m n),
      (wallTail m n hm hn a.castSucc = u.castSucc ∧ wallHeadV m n hm hn a = v) ↔
      (wallTail m n hm hn a.castSucc = gridV m n Ru Cu hRu hCu ∧
       wallHead m n hm hn a.castSucc = gridV m n Rv Cv hRv hCv) := by
    intro a; rw [hu_rec, hv_rec]
    constructor
    · intro ⟨h1, h2⟩
      have hv : (wallHeadV m n hm hn a).val = v.val := congrArg Fin.val h2
      exact ⟨h1, Fin.ext hv⟩
    · intro ⟨h1, h2⟩
      have hv : (wallHead m n hm hn a.castSucc).val = v.castSucc.val := congrArg Fin.val h2
      exact ⟨h1, Fin.ext hv⟩
  by_cases hadj : gridAdj m n u v = true
  · rw [ite_eq_left hadj]
    unfold gridAdj at hadj
    by_cases hev : (Ru + Cu) % 2 = 0
    · rw [ite_eq_left hev] at hadj
      have ⟨hReq, hCadj⟩ := of_decide_eq_true hadj
      -- Unique wall is `hWall R c` where `R = Ru`, `c = min(Cu, Cv)`!
      let c := if Cu + 1 = Cv then Cu else Cv
      have hc : c < n := by dsimp only [c]; rcases hCadj with h1 | h2 <;> split <;> omega
      let w := hWall m n hm hn Ru c hRu hc
      have hw_lt : w.val < wallN m n := by
        have h1 := hWall_lt m n hm hn Ru c hRu hc
        have h2 := wallN_succ m n hm hn
        have hpos : 1 ≤ m * (n + 1) := Nat.mul_pos hm (by omega : 0 < n + 1)
        omega
      let a0 : Fin (wallN m n) := ⟨w.val, hw_lt⟩
      have ha0_eq : a0.castSucc = w := Fin.ext rfl
      rw [finSum_single a0]
      · rw [ite_eq_left]
        rw [hmatch_iff, ha0_eq, wallTail_hWall, wallHead_hWall]
        refine ⟨gridV_eq_of_eq m n rfl ?_, gridV_eq_of_eq m n hReq ?_⟩
        · dsimp only [c]; rcases hCadj with h1 | h2 <;> split <;> omega
        · dsimp only [c]; rcases hCadj with h1 | h2 <;> split <;> omega
      · intro a ha
        refine ite_eq_right (fun hm_a => ha ?_)
        rcases (hmatch_iff a).mp hm_a with ⟨ht, hh⟩
        by_cases haw : a.castSucc.val < (m + 1) * n
        · have hrec := hWall_reconstruct m n hm hn a.castSucc haw
          rw [← hrec, wallTail_hWall] at ht
          rw [← hrec, wallHead_hWall] at hh
          have h1 := gridV_inj m n ht
          have h2 := gridV_inj m n hh
          apply Fin.ext; change a.castSucc.val = w.val
          rw [← hrec]
          exact congrArg Fin.val (hWall_eq m n hm hn h1.1 (by dsimp only [c]; rcases hCadj with h | h <;> split <;> omega))
        · have hrec := vWall_reconstruct m n hm hn a.castSucc haw
          dsimp only at hrec
          rw [← hrec, wallTail_vWall] at ht
          have h1 := gridV_inj m n ht
          omega
    · rw [ite_eq_right hev] at hadj
      have ⟨hCeq, hRadj⟩ := of_decide_eq_true hadj
      let r := if Ru + 1 = Rv then Ru else Rv
      have hr : r < m := by dsimp only [r]; rcases hRadj with h1 | h2 <;> split <;> omega
      let w := vWall m n hm hn r Cu hr hCu
      have hne0 : ¬(r = 0 ∧ Cu = 0) := by
        intro ⟨hr0, hc0⟩
        have hv_ne : v.castSucc ≠ Fin.last (gridN m n) := by
          intro h; have := congrArg Fin.val h; simp at this; have := v.isLt; omega
        have hnotv0 : ¬(Rv = 0 ∧ Cv = 0) := by
          intro ⟨h1, h2⟩; apply hv_ne; rw [← hv_rec, ← gridV_zero m n]
          exact gridV_eq_of_eq m n h1 h2
        dsimp only [r] at hr0
        rcases hRadj with h1 | h2 <;> split at hr0 <;> omega
      have hw_lt : w.val < wallN m n := by
        dsimp only [w, vWall]; rw [ite_eq_right hne0]; dsimp only
        have hws := wallN_succ m n hm hn
        have hlt : r * (n + 1) + Cu < m * (n + 1) := by
          have ha : (r + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) hr
          have hb : (r + 1) * (n + 1) = r * (n + 1) + (n + 1) := Nat.add_one_mul r (n + 1)
          omega
        have hpos : 1 ≤ r * (n + 1) + Cu := by
          by_cases hr0 : r = 0
          · have : Cu ≠ 0 := fun hc => hne0 ⟨hr0, hc⟩; omega
          · have hmul : 1 * (n + 1) ≤ r * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
            rw [Nat.one_mul] at hmul; omega
        omega
      let a0 : Fin (wallN m n) := ⟨w.val, hw_lt⟩
      have ha0_eq : a0.castSucc = w := Fin.ext rfl
      rw [finSum_single a0]
      · rw [ite_eq_left]
        rw [hmatch_iff, ha0_eq, wallTail_vWall, wallHead_vWall]
        refine ⟨gridV_eq_of_eq m n ?_ rfl, gridV_eq_of_eq m n ?_ hCeq⟩
        · dsimp only [r]; rcases hRadj with h1 | h2 <;> split <;> omega
        · dsimp only [r]; rcases hRadj with h1 | h2 <;> split <;> omega
      · intro a ha
        refine ite_eq_right (fun hm_a => ha ?_)
        rcases (hmatch_iff a).mp hm_a with ⟨ht, hh⟩
        by_cases haw : a.castSucc.val < (m + 1) * n
        · have hrec := hWall_reconstruct m n hm hn a.castSucc haw
          rw [← hrec, wallTail_hWall] at ht
          have h1 := gridV_inj m n ht
          omega
        · have hrec := vWall_reconstruct m n hm hn a.castSucc haw
          dsimp only at hrec
          rw [← hrec, wallTail_vWall] at ht
          rw [← hrec, wallHead_vWall] at hh
          have h1 := gridV_inj m n ht
          have h2 := gridV_inj m n hh
          apply Fin.ext; change a.castSucc.val = w.val
          rw [← hrec]
          apply congrArg Fin.val
          apply vWall_eq m n hm hn _ h1.2
          have h11 := h1.1
          have h21 := h2.1
          dsimp only [r]
          by_cases hrr : Ru + 1 = Rv
          · rw [ite_eq_left hrr]; omega
          · rw [ite_eq_right hrr]; omega
  · rw [ite_eq_right hadj]
    change finSum (R := Int) _ = (CRing.zero : Int)
    rw [← finSum_zero (wallN m n)]
    apply finSum_congr
    intro a
    refine ite_eq_right (fun hm_a => hadj ?_)
    rcases (hmatch_iff a).mp hm_a with ⟨ht, hh⟩
    unfold gridAdj
    by_cases haw : a.castSucc.val < (m + 1) * n
    · have hrec := hWall_reconstruct m n hm hn a.castSucc haw
      rw [← hrec, wallTail_hWall] at ht
      rw [← hrec, wallHead_hWall] at hh
      have h1 := gridV_inj m n ht
      have h2 := gridV_inj m n hh
      have hev : (Ru + Cu) % 2 = 0 := by omega
      rw [ite_eq_left hev]
      exact decide_eq_true ⟨by omega, by omega⟩
    · have hrec := vWall_reconstruct m n hm hn a.castSucc haw
      dsimp only at hrec
      rw [← hrec, wallTail_vWall] at ht
      rw [← hrec, wallHead_vWall] at hh
      have h1 := gridV_inj m n ht
      have h2 := gridV_inj m n hh
      have hodd : ¬((Ru + Cu) % 2 = 0) := by omega
      rw [ite_eq_right hodd]
      exact decide_eq_true ⟨by omega, by omega⟩

/-- Count of degree-1 non-root walls in `wallDigraph`: always `2 * m + 2 * n - 1`! -/
theorem count_deg1_walls (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((finList (wallN m n)).filter (fun a => !(wallIsDeg2 m n a.castSucc))).length = 2 * m + 2 * n - 1 := by
  -- Complement of internal walls (which are in bijection with `Fin (internalWallCount m n)`)!
  have hcomp : ((finList (wallN m n)).filter (fun a => !(wallIsDeg2 m n a.castSucc))).length +
               ((finList (wallN m n)).filter (fun a => wallIsDeg2 m n a.castSucc)).length = wallN m n := by
    have hsplit : ∀ {α : Type} (l : List α) (p : α → Bool),
        (l.filter (fun x => !(p x))).length + (l.filter p).length = l.length := by
      intro α l p
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filter_cons, List.length_cons]
        cases p x <;> simp <;> omega
    rw [hsplit, length_finList]
  -- Count of `wallIsDeg2 a = true` among `Fin (wallN m n)` equals `internalWallCount m n = (m-1)*n + m*(n-1)`!
  have hint : ((finList (wallN m n)).filter (fun a => wallIsDeg2 m n a.castSucc)).length =
              internalWallCount m n := by
    by_cases h0 : internalWallCount m n = 0
    · rw [h0]
      have hm1 : m = 1 := by
        unfold internalWallCount at h0
        by_cases h : m = 1
        · exact h
        · have : 1 ≤ (m - 1) * n := Nat.mul_pos (by omega) hn; omega
      have hn1 : n = 1 := by
        unfold internalWallCount at h0
        by_cases h : n = 1
        · exact h
        · have : 1 ≤ m * (n - 1) := Nat.mul_pos hm (by omega); omega
      subst hm1; subst hn1
      have hnil : (finList (wallN 1 1)).filter (fun a => wallIsDeg2 1 1 a.castSucc) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a _
        dsimp only [wallIsDeg2]
        split
        · simp; omega
        · split
          · simp
          · simp; omega
      rw [hnil]; rfl
    · have hpos : 0 < internalWallCount m n := by omega
      let fwd' : Fin (wallN m n) → Fin (internalWallCount m n) := fun a =>
        if ha : a.val < (m + 1) * n then
          let R := a.val / n
          let c := a.val % n
          if hInt : 0 < R ∧ R < m then
            ⟨(R - 1) * n + c, by
              unfold internalWallCount
              have h1 : R * n ≤ (m - 1) * n := Nat.mul_le_mul_right n (by omega)
              have h2 : (R - 1) * n + n = R * n := by
                have : (R - 1) + 1 = R := by omega
                calc (R - 1) * n + n = ((R - 1) + 1) * n := (Nat.add_one_mul _ _).symm
                  _ = R * n := by rw [this]
              have hc := Nat.mod_lt a.val hn
              omega⟩
          else ⟨0, hpos⟩
        else
          let t := a.val - (m + 1) * n + 1
          let r := t / (n + 1)
          let C := t % (n + 1)
          if hInt : 0 < C ∧ C < n then
            ⟨(m - 1) * n + (r * (n - 1) + (C - 1)), by
              unfold internalWallCount
              have ht : t < m * (n + 1) := by have := wallN_succ m n hm hn; have := a.isLt; omega
              have hr : r < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m (n + 1) ▸ ht)
              have h1 : (r + 1) * (n - 1) ≤ m * (n - 1) := Nat.mul_le_mul_right (n - 1) hr
              have h2 : (r + 1) * (n - 1) = r * (n - 1) + (n - 1) := Nat.add_one_mul r (n - 1)
              omega⟩
          else ⟨0, hpos⟩
      let bwd' : Fin (internalWallCount m n) → Fin (wallN m n) := fun idx =>
        if h : idx.val < (m - 1) * n then
          let R := idx.val / n + 1
          let c := idx.val % n
          ⟨(hWall m n hm hn R c (by have := Nat.div_lt_of_lt_mul (Nat.mul_comm (m - 1) n ▸ h); omega) (Nat.mod_lt _ hn)).val, by
            have h1 := hWall_lt m n hm hn R c (by have := Nat.div_lt_of_lt_mul (Nat.mul_comm (m - 1) n ▸ h); omega) (Nat.mod_lt _ hn)
            have h2 := wallN_succ m n hm hn
            have h3 : 1 ≤ m * (n + 1) := Nat.mul_pos hm (by omega : 0 < n + 1)
            omega⟩
        else
          let j := idx.val - (m - 1) * n
          have hj : j < m * (n - 1) := by have := idx.isLt; unfold internalWallCount at this; omega
          have hn2 : 0 < n - 1 := by
            by_cases h1 : n = 1
            · simp [h1] at hj
            · omega
          let r := j / (n - 1)
          let C := j % (n - 1) + 1
          have hr : r < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m (n - 1) ▸ hj)
          have hC : C ≤ n := by have := Nat.mod_lt j hn2; omega
          ⟨(vWall m n hm hn r C hr hC).val, by
            dsimp only [vWall]
            have hne0 : ¬(r = 0 ∧ C = 0) := by omega
            rw [ite_eq_right hne0]; dsimp only
            have hws := wallN_succ m n hm hn
            have hlt_v : r * (n + 1) + C < m * (n + 1) := by
              have ha : (r + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) hr
              have hb : (r + 1) * (n + 1) = r * (n + 1) + (n + 1) := Nat.add_one_mul r (n + 1)
              omega
            have hCpos : 1 ≤ C := by dsimp only [C]; omega
            omega⟩
      rw [← length_finList (internalWallCount m n)]
      apply length_eq_of_bij (nodup_filter (nodup_finList _) _) (nodup_finList _) fwd' bwd'
      · intro a _; exact mem_finList _
      · intro idx _
        rw [List.mem_filter]
        refine ⟨mem_finList _, ?_⟩
        dsimp only [bwd', wallIsDeg2]
        by_cases h : idx.val < (m - 1) * n
        · rw [dite_eq_left h]
          simp only [Fin.val_castSucc]
          have hm2 : 2 ≤ m := by
            by_cases hm1 : m = 1
            · simp [hm1] at h
            · omega
          have hRlt : idx.val / n < m - 1 := Nat.div_lt_of_lt_mul (Nat.mul_comm (m - 1) n ▸ h)
          have hwlt := hWall_lt m n hm hn (idx.val / n + 1) (idx.val % n) (by omega) (Nat.mod_lt _ hn)
          rw [ite_eq_left hwlt]
          have hdiv : (hWall m n hm hn (idx.val / n + 1) (idx.val % n) (by omega) (Nat.mod_lt _ hn)).val / n = idx.val / n + 1 := by
            dsimp only [hWall]; rw [Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt (Nat.mod_lt _ hn), Nat.add_zero]
          exact decide_eq_true (by rw [hdiv]; exact ⟨Nat.succ_pos _, by omega⟩)
        · rw [dite_eq_right h]
          simp only [Fin.val_castSucc]
          let j := idx.val - (m - 1) * n
          have hj : j < m * (n - 1) := by have := idx.isLt; unfold internalWallCount at this; omega
          have hn2 : 0 < n - 1 := by
            by_cases h1 : n = 1
            · simp [h1] at hj
            · omega
          have hr : j / (n - 1) < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m (n - 1) ▸ hj)
          have hC : j % (n - 1) + 1 ≤ n := by have := Nat.mod_lt j hn2; omega
          have hwge := vWall_ge m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC
          have hnlt : ¬((vWall m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC).val < (m + 1) * n) := by omega
          have hne_last : (vWall m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC).val ≠ wallN m n := by
            dsimp only [vWall]
            have hne0 : ¬(j / (n - 1) = 0 ∧ j % (n - 1) + 1 = 0) := by omega
            rw [ite_eq_right hne0]; dsimp only
            have hws := wallN_succ m n hm hn
            have hlt_v : j / (n - 1) * (n + 1) + (j % (n - 1) + 1) < m * (n + 1) := by
              have ha : (j / (n - 1) + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) hr
              have hb : (j / (n - 1) + 1) * (n + 1) = j / (n - 1) * (n + 1) + (n + 1) := Nat.add_one_mul _ _
              omega
            omega
          rw [ite_eq_right hnlt, ite_eq_right hne_last]
          have ht := vWall_t_val m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC
          rw [ite_eq_right hne_last] at ht
          exact decide_eq_true (by
            rw [ht, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (show j % (n - 1) + 1 < n + 1 by omega)]
            exact ⟨Nat.succ_pos _, by have := Nat.mod_lt j hn2; omega⟩)
      · intro a ha_mem
        have hd2 := (List.mem_filter.mp ha_mem).2
        dsimp only [wallIsDeg2] at hd2
        simp only [Fin.val_castSucc] at hd2
        dsimp only [fwd', bwd']
        by_cases ha : a.val < (m + 1) * n
        · rw [ite_eq_left ha] at hd2
          have hInt := of_decide_eq_true hd2
          rw [dite_eq_left ha, dite_eq_left hInt]
          have hlt : (a.val / n - 1) * n + a.val % n < (m - 1) * n := by
            have h1 : (a.val / n) * n ≤ (m - 1) * n := Nat.mul_le_mul_right n (by omega)
            have h2 : (a.val / n - 1) * n + n = (a.val / n) * n := by
              have : (a.val / n - 1) + 1 = a.val / n := by omega
              calc (a.val / n - 1) * n + n = ((a.val / n - 1) + 1) * n := (Nat.add_one_mul _ _).symm
                _ = (a.val / n) * n := by rw [this]
            have := Nat.mod_lt a.val hn; omega
          rw [dite_eq_left hlt]
          apply Fin.ext; dsimp only [hWall]
          have hdiv : ((a.val / n - 1) * n + a.val % n) / n = a.val / n - 1 := by
            rw [Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt (Nat.mod_lt _ hn), Nat.add_zero]
          have hmod : ((a.val / n - 1) * n + a.val % n) % n = a.val % n := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hn)]
          rw [hdiv, hmod]
          have h1 : a.val / n - 1 + 1 = a.val / n := by omega
          rw [h1]
          have := Nat.div_add_mod a.val n; rw [Nat.mul_comm] at this; exact this
        · have hne_last : a.val ≠ wallN m n := by have := a.isLt; omega
          rw [ite_eq_right ha, ite_eq_right hne_last] at hd2
          have hInt := of_decide_eq_true hd2
          rw [dite_eq_right ha, dite_eq_left hInt]
          let t := a.val - (m + 1) * n + 1
          have hInt_t : 0 < t % (n + 1) ∧ t % (n + 1) < n := hInt
          have hge : ¬((m - 1) * n + (t / (n + 1) * (n - 1) + (t % (n + 1) - 1)) < (m - 1) * n) := by omega
          rw [dite_eq_right hge]
          apply Fin.ext
          have hn2 : 0 < n - 1 := by omega
          have hsub : (m - 1) * n + (t / (n + 1) * (n - 1) + (t % (n + 1) - 1)) - (m - 1) * n =
                      t / (n + 1) * (n - 1) + (t % (n + 1) - 1) := by omega
          have hdiv : (t / (n + 1) * (n - 1) + (t % (n + 1) - 1)) / (n - 1) = t / (n + 1) := by
            rw [Nat.mul_comm (t / (n + 1)) (n - 1), Nat.mul_add_div hn2,
                Nat.div_eq_of_lt (show t % (n + 1) - 1 < n - 1 by omega), Nat.add_zero]
          have hmod : (t / (n + 1) * (n - 1) + (t % (n + 1) - 1)) % (n - 1) = t % (n + 1) - 1 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (show t % (n + 1) - 1 < n - 1 by omega)]
          dsimp only [vWall]
          have hne0 : ¬(((m - 1) * n + (t / (n + 1) * (n - 1) + (t % (n + 1) - 1)) - (m - 1) * n) / (n - 1) = 0 ∧
                        ((m - 1) * n + (t / (n + 1) * (n - 1) + (t % (n + 1) - 1)) - (m - 1) * n) % (n - 1) + 1 = 0) :=
            fun h => Nat.succ_ne_zero _ h.2
          rw [ite_eq_right hne0]; dsimp only
          rw [hsub, hdiv, hmod]
          have h1 : t % (n + 1) - 1 + 1 = t % (n + 1) := by omega
          rw [h1]
          have hdm : t / (n + 1) * (n + 1) + t % (n + 1) = t := by
            have := Nat.div_add_mod t (n + 1); rw [Nat.mul_comm] at this; exact this
          rw [hdm]; dsimp only [t]; omega
      · intro idx _
        dsimp only [fwd', bwd']
        by_cases h : idx.val < (m - 1) * n
        · rw [dite_eq_left h]
          have hm2 : 2 ≤ m := by
            by_cases hm1 : m = 1
            · simp [hm1] at h
            · omega
          have hRlt : idx.val / n < m - 1 := Nat.div_lt_of_lt_mul (Nat.mul_comm (m - 1) n ▸ h)
          have hwlt := hWall_lt m n hm hn (idx.val / n + 1) (idx.val % n) (by omega) (Nat.mod_lt _ hn)
          rw [dite_eq_left hwlt]
          have hdiv : (hWall m n hm hn (idx.val / n + 1) (idx.val % n) (by omega) (Nat.mod_lt _ hn)).val / n = idx.val / n + 1 := by
            dsimp only [hWall]; rw [Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt (Nat.mod_lt _ hn), Nat.add_zero]
          have hmod : (hWall m n hm hn (idx.val / n + 1) (idx.val % n) (by omega) (Nat.mod_lt _ hn)).val % n = idx.val % n := by
            dsimp only [hWall]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hn)]
          have hInt : 0 < (hWall m n hm hn (idx.val / n + 1) (idx.val % n) (by omega) (Nat.mod_lt _ hn)).val / n ∧
                      (hWall m n hm hn (idx.val / n + 1) (idx.val % n) (by omega) (Nat.mod_lt _ hn)).val / n < m := by
            rw [hdiv]; exact ⟨Nat.succ_pos _, by omega⟩
          rw [dite_eq_left hInt]
          apply Fin.ext
          change ((hWall m n hm hn (idx.val / n + 1) (idx.val % n) (by omega) (Nat.mod_lt _ hn)).val / n - 1) * n +
                 (hWall m n hm hn (idx.val / n + 1) (idx.val % n) (by omega) (Nat.mod_lt _ hn)).val % n = idx.val
          rw [hdiv, hmod]
          have hsub : (idx.val / n + 1 - 1) * n = idx.val / n * n := by congr 1
          rw [hsub]
          have := Nat.div_add_mod idx.val n; rw [Nat.mul_comm] at this; exact this
        · rw [dite_eq_right h]
          let j := idx.val - (m - 1) * n
          have hj : j < m * (n - 1) := by have := idx.isLt; unfold internalWallCount at this; omega
          have hn2 : 0 < n - 1 := by
            by_cases h1 : n = 1
            · simp [h1] at hj
            · omega
          have hr : j / (n - 1) < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m (n - 1) ▸ hj)
          have hC : j % (n - 1) + 1 ≤ n := by have := Nat.mod_lt j hn2; omega
          have hwge := vWall_ge m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC
          have hnlt : ¬((vWall m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC).val < (m + 1) * n) := by omega
          rw [dite_eq_right hnlt]
          have hne_last : (vWall m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC).val ≠ wallN m n := by
            dsimp only [vWall]
            have hne0 : ¬(j / (n - 1) = 0 ∧ j % (n - 1) + 1 = 0) := by omega
            rw [ite_eq_right hne0]; dsimp only
            have hws := wallN_succ m n hm hn
            have hlt_v : j / (n - 1) * (n + 1) + (j % (n - 1) + 1) < m * (n + 1) := by
              have ha : (j / (n - 1) + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) hr
              have hb : (j / (n - 1) + 1) * (n + 1) = j / (n - 1) * (n + 1) + (n + 1) := Nat.add_one_mul _ _
              omega
            omega
          have ht := vWall_t_val m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC
          rw [ite_eq_right hne_last] at ht
          have hdiv : ((vWall m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC).val - (m + 1) * n + 1) / (n + 1) = j / (n - 1) := by
            rw [ht, Nat.mul_comm (j / (n - 1)) (n + 1), Nat.mul_add_div (by omega : 0 < n + 1),
                Nat.div_eq_of_lt (show j % (n - 1) + 1 < n + 1 by omega), Nat.add_zero]
          have hmod : ((vWall m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC).val - (m + 1) * n + 1) % (n + 1) = j % (n - 1) + 1 := by
            rw [ht, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hInt : 0 < ((vWall m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC).val - (m + 1) * n + 1) % (n + 1) ∧
                      ((vWall m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC).val - (m + 1) * n + 1) % (n + 1) < n := by
            rw [hmod]; exact ⟨Nat.succ_pos _, by have := Nat.mod_lt j hn2; omega⟩
          rw [dite_eq_left hInt]
          apply Fin.ext
          change (m - 1) * n + (((vWall m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC).val - (m + 1) * n + 1) / (n + 1) * (n - 1) +
                 (((vWall m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC).val - (m + 1) * n + 1) % (n + 1) - 1)) = idx.val
          rw [hdiv, hmod]
          have hdm : j / (n - 1) * (n - 1) + j % (n - 1) = j := by
            have := Nat.div_add_mod j (n - 1); rw [Nat.mul_comm] at this; exact this
          omega
  -- Now arithmetic: `wallN m n - internalWallCount m n = 2*m + 2*n - 1`!
  have hwall := wallN_succ m n hm hn
  unfold internalWallCount at hint
  have h1 : (m - 1) * n + n = m * n := by
    have : (m - 1) + 1 = m := by omega
    calc (m - 1) * n + n = ((m - 1) + 1) * n := (Nat.add_one_mul _ _).symm
      _ = m * n := by rw [this]
  have h2 : m * (n - 1) + m = m * n := by
    have : (n - 1) + 1 = n := by omega
    calc m * (n - 1) + m = m * ((n - 1) + 1) := (Nat.mul_add_one _ _).symm
      _ = m * n := by rw [this]
  have h3 : (m + 1) * n = m * n + n := Nat.add_one_mul m n
  have h4 : m * (n + 1) = m * n + m := Nat.mul_add_one m n
  omega

/-- Count of degree-1 non-root corners in `K_{m,n}`: always `m + n + 1`! -/
theorem count_deg1_gridV (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((finList (gridN m n)).filter (fun v => decide (gridOutDeg m n v.castSucc = 1))).length = m + n + 1 := by
  -- Biject the `m + n + 1` degree-1 non-root corners with the union of:
  -- (a) `R ∈ [1..m]` with `C = 0` if `R % 2 = 0` else `C = n` if `(R+n)%2 = 0` ... wait:
  -- EVEN SIMPLER: induction on `m` and `n` via `List.filter` on `prodList (finList (m+1)) (finList (n+1))`!
  let allRC := prodList (finList (m + 1)) (finList (n + 1))
  let predRC : Fin (m + 1) × Fin (n + 1) → Bool := fun p =>
    decide (¬(p.1.val = 0 ∧ p.2.val = 0) ∧
      ((p.1.val + p.2.val) % 2 = 0 ∧ (p.2.val = 0 ∨ p.2.val = n) ∨
       (p.1.val + p.2.val) % 2 = 1 ∧ (p.1.val = 0 ∨ p.1.val = m)))
  have hbij : ((finList (gridN m n)).filter (fun v => decide (gridOutDeg m n v.castSucc = 1))).length =
              (allRC.filter predRC).length := by
    let fwd : Fin (gridN m n) → Fin (m + 1) × Fin (n + 1) := fun v =>
      (⟨gridR m n v.castSucc, by have := (gridRC_bounds m n v.castSucc).1; omega⟩,
       ⟨gridC m n v.castSucc, by have := (gridRC_bounds m n v.castSucc).2; omega⟩)
    let bwd : Fin (m + 1) × Fin (n + 1) → Fin (gridN m n) := fun p =>
      if h : p.1.val = 0 ∧ p.2.val = 0 then ⟨0, by
        have := gridN_succ m n
        have : 2 * 2 ≤ (m + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
        omega⟩
      else ⟨(gridV m n p.1.val p.2.val (by have := p.1.isLt; omega) (by have := p.2.isLt; omega)).val, by
        unfold gridV; rw [ite_eq_right h]; dsimp only
        have h1 : p.1.val * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) (by have := p.1.isLt; omega)
        have h2 : (m + 1) * (n + 1) = m * (n + 1) + (n + 1) := Nat.add_one_mul m (n + 1)
        have h3 := gridN_succ m n
        have hpos : 1 ≤ p.1.val * (n + 1) + p.2.val := by
          by_cases hr0 : p.1.val = 0
          · have : p.2.val ≠ 0 := fun hc => h ⟨hr0, hc⟩; omega
          · have hmul : 1 * (n + 1) ≤ p.1.val * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
            rw [Nat.one_mul] at hmul; omega
        have := p.2.isLt; omega⟩
    apply length_eq_of_bij (nodup_filter (nodup_finList _) _)
      (nodup_filter (nodup_prodList (nodup_finList _) (nodup_finList _)) _) fwd bwd
    · intro v hv
      have hdeg := of_decide_eq_true (List.mem_filter.mp hv).2
      rw [List.mem_filter]
      refine ⟨mem_prodList.mpr ⟨mem_finList _, mem_finList _⟩, decide_eq_true ⟨?_, ?_⟩⟩
      · dsimp only [fwd]
        intro ⟨hR0, hC0⟩
        have h1 := gridV_reconstruct m n v.castSucc
        have h2 : gridV m n (gridR m n v.castSucc) (gridC m n v.castSucc)
            (gridRC_bounds m n v.castSucc).1 (gridRC_bounds m n v.castSucc).2 =
            gridV m n 0 0 (Nat.zero_le m) (Nat.zero_le n) := gridV_eq_of_eq m n hR0 hC0
        rw [h2, gridV_zero] at h1
        have := congrArg Fin.val h1; simp at this; have := v.isLt; omega
      · dsimp only [fwd]
        unfold gridOutDeg at hdeg
        have hRb := (gridRC_bounds m n v.castSucc).1
        have hCb := (gridRC_bounds m n v.castSucc).2
        by_cases hev : (gridR m n v.castSucc + gridC m n v.castSucc) % 2 = 0
        · rw [ite_eq_left hev] at hdeg
          left; refine ⟨hev, ?_⟩
          by_cases hInt : 0 < gridC m n v.castSucc ∧ gridC m n v.castSucc < n
          · rw [ite_eq_left hInt] at hdeg; omega
          · omega
        · rw [ite_eq_right hev] at hdeg
          right; refine ⟨by omega, ?_⟩
          by_cases hInt : 0 < gridR m n v.castSucc ∧ gridR m n v.castSucc < m
          · rw [ite_eq_left hInt] at hdeg; omega
          · omega
    · intro p hp
      have hpr := of_decide_eq_true (List.mem_filter.mp hp).2
      rw [List.mem_filter]
      refine ⟨mem_finList _, decide_eq_true ?_⟩
      have hb_cast : (bwd p).castSucc = gridV m n p.1.val p.2.val (by have := p.1.isLt; omega) (by have := p.2.isLt; omega) := by
        apply Fin.ext; dsimp only [bwd]; rw [dite_eq_right hpr.1]; rfl
      rw [hb_cast]
      unfold gridOutDeg
      have hd := gridV_decode m n p.1.val p.2.val (by have := p.1.isLt; omega) (by have := p.2.isLt; omega)
      rw [hd.1, hd.2]
      rcases hpr.2 with ⟨hev, hCbd⟩ | ⟨hodd, hRbd⟩
      · rw [ite_eq_left hev, ite_eq_right (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · intro v _
      have hne0 : ¬(gridR m n v.castSucc = 0 ∧ gridC m n v.castSucc = 0) := by
        intro ⟨hR0, hC0⟩
        have h1 := gridV_reconstruct m n v.castSucc
        have h2 : gridV m n (gridR m n v.castSucc) (gridC m n v.castSucc)
            (gridRC_bounds m n v.castSucc).1 (gridRC_bounds m n v.castSucc).2 =
            gridV m n 0 0 (Nat.zero_le m) (Nat.zero_le n) := gridV_eq_of_eq m n hR0 hC0
        rw [h2, gridV_zero] at h1
        have := congrArg Fin.val h1; simp at this; have := v.isLt; omega
      apply Fin.ext
      dsimp only [bwd, fwd]; rw [dite_eq_right hne0]; dsimp only
      exact congrArg Fin.val (gridV_reconstruct m n v.castSucc)
    · intro p hp
      have hpr := of_decide_eq_true (List.mem_filter.mp hp).2
      have hb_cast : (bwd p).castSucc = gridV m n p.1.val p.2.val (by have := p.1.isLt; omega) (by have := p.2.isLt; omega) := by
        apply Fin.ext; dsimp only [bwd]; rw [dite_eq_right hpr.1]; rfl
      dsimp only [fwd]
      have hd := gridV_decode m n p.1.val p.2.val (by have := p.1.isLt; omega) (by have := p.2.isLt; omega)
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · change gridR m n (bwd p).castSucc = p.1.val; rw [hb_cast]; exact hd.1
      · change gridC m n (bwd p).castSucc = p.2.val; rw [hb_cast]; exact hd.2
  rw [hbij]
  -- Count `allRC.filter predRC` directly by counting the 4 boundary edges (disjointly!):
  -- Every point of `allRC.filter predRC` is EITHER on `C = 0` (`R > 0`, even), OR on `C = n` (`R + n` even),
  -- OR on `R = 0` (`C` odd), OR on `R = m` (`m + C` odd)!
  -- Notice the first two have `(R+C)%2 = 0` and the last two have `(R+C)%2 = 1`, so Even and Odd are DISJOINT!
  -- And within Even, `C = 0` vs `C = n` are disjoint (since `n ≥ 1`); within Odd, `R = 0` vs `R = m` are disjoint (`m ≥ 1`)!
  have hcount_parity : ∀ (k : Nat) (p : Nat),
      ((finList (k + 1)).filter (fun x => decide ((x.val + p) % 2 = 0))).length =
      if p % 2 = 0 then k / 2 + 1 else (k + 1) / 2 := by
    intro k
    induction k with
    | zero =>
      intro p
      have hfl : finList 1 = [⟨0, by omega⟩] := rfl
      rw [hfl]; simp only [List.filter_cons, List.filter_nil]
      by_cases hp : p % 2 = 0 <;> simp [hp]
    | succ k' ih =>
      intro p
      have hfl : ((finList (k' + 2)).filter (fun x => decide ((x.val + p) % 2 = 0))).length =
                 ((finList (k' + 1)).filter (fun x => decide ((x.val + p) % 2 = 0))).length +
                 (if (k' + 1 + p) % 2 = 0 then 1 else 0) := by
        rw [finList_succ, List.filter_append, List.length_append, List.filter_map, List.length_map]
        simp only [List.filter_cons, List.filter_nil, Fin.val_last]
        have hcongr : (finList (k' + 1)).filter ((fun x : Fin (k' + 2) => decide ((x.val + p) % 2 = 0)) ∘ Fin.castSucc) =
                      (finList (k' + 1)).filter (fun x : Fin (k' + 1) => decide ((x.val + p) % 2 = 0)) := rfl
        rw [hcongr]
        by_cases h : (k' + 1 + p) % 2 = 0 <;> simp [h]
      rw [hfl, ih p]
      by_cases hp : p % 2 = 0 <;> by_cases h1 : (k' + 1 + p) % 2 = 0 <;> simp [hp, h1] <;> omega
  -- Sum over rows `r : Fin (m+1)` using a clean `Nat` sum helper!
  have hprod_len : ∀ {α β : Type} (la : List α) (lb : List β) (p : α × β → Bool),
      ((prodList la lb).filter p).length =
      (la.map (fun a => (lb.filter (fun b => p (a, b))).length)).foldr (· + ·) 0 := by
    intro α β la lb p
    induction la with
    | nil => rfl
    | cons a as ih =>
      unfold prodList
      rw [List.flatMap_cons, List.filter_append, List.length_append, List.filter_map, List.length_map]
      simp only [List.map_cons, List.foldr_cons]
      rw [← ih]
      rfl
  rw [hprod_len]
  -- Evaluate the row-wise count `rowCnt R := ((finList (n+1)).filter (fun C => predRC (R, C))).length`!
  have hrow_mid : ∀ (R : Fin (m + 1)), 0 < R.val → R.val < m →
      ((finList (n + 1)).filter (fun C => predRC (R, C))).length =
      (if R.val % 2 = 0 then 1 else 0) + (if (R.val + n) % 2 = 0 then 1 else 0) := by
    intro R hR0 hRm
    have hpred : ∀ C : Fin (n + 1), predRC (R, C) =
        decide ((R.val % 2 = 0 ∧ C.val = 0) ∨ ((R.val + n) % 2 = 0 ∧ C.val = n)) := by
      intro C; dsimp only [predRC]
      by_cases h1 : (R.val % 2 = 0 ∧ C.val = 0) ∨ ((R.val + n) % 2 = 0 ∧ C.val = n)
      · rw [decide_eq_true h1, decide_eq_true]
        refine ⟨by omega, Or.inl ?_⟩
        rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> exact ⟨by omega, by omega⟩
      · rw [decide_eq_false h1, decide_eq_false]
        intro ⟨_, hor⟩; apply h1
        rcases hor with ⟨hev, hC0 | hCn⟩ | ⟨_, hRbd⟩
        · exact Or.inl ⟨by omega, hC0⟩
        · exact Or.inr ⟨by omega, hCn⟩
        · omega
    have hfilt : (finList (n + 1)).filter (fun C => predRC (R, C)) =
                 (finList (n + 1)).filter (fun C => decide ((R.val % 2 = 0 ∧ C.val = 0) ∨ ((R.val + n) % 2 = 0 ∧ C.val = n))) := by
      apply List.filter_congr; intro C _; exact hpred C
    rw [hfilt]
    -- Split into `C = 0` and `C = n` (disjoint since `n ≥ 1`)!
    have hdisj_len : ∀ (l : List (Fin (n + 1))) (p q : Fin (n + 1) → Bool),
        (∀ x ∈ l, ¬(p x = true ∧ q x = true)) →
        (l.filter (fun x => p x || q x)).length = (l.filter p).length + (l.filter q).length := by
      intro l p q hdj
      induction l with
      | nil => rfl
      | cons x xs ih =>
        have hx := hdj x (by simp)
        have hxs := ih (fun y hy => hdj y (by simp [hy]))
        simp only [List.filter_cons]
        cases hp : p x <;> cases hq : q x
        · simp [hxs]
        · simp [hxs]; omega
        · simp [hxs]; omega
        · exact False.elim (hx ⟨hp, hq⟩)
    have hor_eq : (finList (n + 1)).filter (fun C => decide ((R.val % 2 = 0 ∧ C.val = 0) ∨ ((R.val + n) % 2 = 0 ∧ C.val = n))) =
                  (finList (n + 1)).filter (fun C => decide (R.val % 2 = 0 ∧ C.val = 0) || decide ((R.val + n) % 2 = 0 ∧ C.val = n)) := by
      apply List.filter_congr; intro C _; simp
    rw [hor_eq, hdisj_len]
    · have hsingle : ∀ (k : Nat) (hk : k < n + 1) (P : Prop) [Decidable P],
          ((finList (n + 1)).filter (fun C => decide (P ∧ C.val = k))).length = if P then 1 else 0 := by
        intro k hk P _
        by_cases hP : P
        · rw [ite_eq_left hP]
          have h1 : (finList (n + 1)).filter (fun C => decide (P ∧ C.val = k)) = [⟨k, hk⟩] := by
            have hnod := nodup_filter (nodup_finList (n + 1)) (fun C => decide (P ∧ C.val = k))
            have hmem : (⟨k, hk⟩ : Fin (n + 1)) ∈ (finList (n + 1)).filter (fun C => decide (P ∧ C.val = k)) :=
              List.mem_filter.mpr ⟨mem_finList _, decide_eq_true ⟨hP, rfl⟩⟩
            have hsub : ∀ x ∈ (finList (n + 1)).filter (fun C => decide (P ∧ C.val = k)), x = ⟨k, hk⟩ := by
              intro x hx; exact Fin.ext (of_decide_eq_true (List.mem_filter.mp hx).2).2
            cases hl : (finList (n + 1)).filter (fun C => decide (P ∧ C.val = k)) with
            | nil => rw [hl] at hmem; cases hmem
            | cons a as =>
              rw [hl] at hnod hsub
              have ha : a = ⟨k, hk⟩ := hsub a (by simp)
              cases as with
              | nil => rw [ha]
              | cons b bs =>
                have hb : b = ⟨k, hk⟩ := hsub b (by simp)
                have hnd := (List.nodup_cons.mp hnod).1
                exact False.elim (hnd (by simp [ha, hb]))
          rw [h1]; rfl
        · rw [ite_eq_right hP]
          have hnil : (finList (n + 1)).filter (fun C => decide (P ∧ C.val = k)) = [] := by
            rw [List.filter_eq_nil_iff]; intro C _
            rw [decide_eq_false (fun (h : P ∧ C.val = k) => hP h.1)]; exact Bool.false_ne_true
          rw [hnil]; rfl
      rw [hsingle 0 (Nat.succ_pos n) (R.val % 2 = 0), hsingle n (Nat.lt_succ_self n) ((R.val + n) % 2 = 0)]
    · intro x _ ⟨h1, h2⟩
      have ha := (of_decide_eq_true h1).2
      have hb := (of_decide_eq_true h2).2
      omega
  have hrow_zero : ((finList (n + 1)).filter (fun C => predRC (⟨0, Nat.succ_pos m⟩, C))).length =
      (n + 1) / 2 + (if n % 2 = 0 then 1 else 0) := by
    have hdisj_len : ∀ (l : List (Fin (n + 1))) (p q : Fin (n + 1) → Bool),
        (∀ x ∈ l, ¬(p x = true ∧ q x = true)) →
        (l.filter (fun x => p x || q x)).length = (l.filter p).length + (l.filter q).length := by
      intro l p q hdj
      induction l with
      | nil => rfl
      | cons x xs ih =>
        have hx := hdj x (by simp)
        have hxs := ih (fun y hy => hdj y (by simp [hy]))
        simp only [List.filter_cons]
        cases hp : p x <;> cases hq : q x
        · simp [hxs]
        · simp [hxs]; omega
        · simp [hxs]; omega
        · exact False.elim (hx ⟨hp, hq⟩)
    have hfilt : (finList (n + 1)).filter (fun C => predRC (⟨0, Nat.succ_pos m⟩, C)) =
                 (finList (n + 1)).filter (fun C => decide ((C.val + 1) % 2 = 0) || decide (n % 2 = 0 ∧ C.val = n)) := by
      apply List.filter_congr; intro C _; dsimp only [predRC]
      by_cases h : (C.val + 1) % 2 = 0 ∨ (n % 2 = 0 ∧ C.val = n)
      · have hr : (decide ((C.val + 1) % 2 = 0) || decide (n % 2 = 0 ∧ C.val = n)) = true := by
          rcases h with h1 | h2
          · simp [h1]
          · simp [h2]
        rw [hr, decide_eq_true]
        rcases h with h1 | ⟨h2a, h2b⟩
        · exact ⟨by omega, Or.inr ⟨by omega, Or.inl rfl⟩⟩
        · exact ⟨by omega, Or.inl ⟨by omega, Or.inr h2b⟩⟩
      · have hr : (decide ((C.val + 1) % 2 = 0) || decide (n % 2 = 0 ∧ C.val = n)) = false := by
          have h1 : ¬((C.val + 1) % 2 = 0) := fun x => h (Or.inl x)
          have h2 : ¬(n % 2 = 0 ∧ C.val = n) := fun x => h (Or.inr x)
          simp [h1, h2]
        rw [hr, decide_eq_false]
        intro ⟨hne0, hor⟩; apply h
        rcases hor with ⟨hev, hC0 | hCn⟩ | ⟨hodd, _⟩
        · exact False.elim (hne0 ⟨rfl, hC0⟩)
        · exact Or.inr ⟨by omega, hCn⟩
        · exact Or.inl (by omega)
    rw [hfilt, hdisj_len]
    · rw [hcount_parity n 1]
      have hsingle : ((finList (n + 1)).filter (fun C => decide (n % 2 = 0 ∧ C.val = n))).length =
                     if n % 2 = 0 then 1 else 0 := by
        by_cases hP : n % 2 = 0
        · rw [ite_eq_left hP]
          have h1 : (finList (n + 1)).filter (fun C => decide (n % 2 = 0 ∧ C.val = n)) = [⟨n, Nat.lt_succ_self n⟩] := by
            have hnod := nodup_filter (nodup_finList (n + 1)) (fun C => decide (n % 2 = 0 ∧ C.val = n))
            have hmem : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ∈ (finList (n + 1)).filter (fun C => decide (n % 2 = 0 ∧ C.val = n)) :=
              List.mem_filter.mpr ⟨mem_finList _, decide_eq_true ⟨hP, rfl⟩⟩
            have hsub : ∀ x ∈ (finList (n + 1)).filter (fun C => decide (n % 2 = 0 ∧ C.val = n)), x = ⟨n, Nat.lt_succ_self n⟩ := by
              intro x hx; exact Fin.ext (of_decide_eq_true (List.mem_filter.mp hx).2).2
            cases hl : (finList (n + 1)).filter (fun C => decide (n % 2 = 0 ∧ C.val = n)) with
            | nil => rw [hl] at hmem; cases hmem
            | cons a as =>
              rw [hl] at hnod hsub
              have ha : a = ⟨n, Nat.lt_succ_self n⟩ := hsub a (by simp)
              cases as with
              | nil => rw [ha]
              | cons b bs =>
                have hb : b = ⟨n, Nat.lt_succ_self n⟩ := hsub b (by simp)
                exact False.elim ((List.nodup_cons.mp hnod).1 (by simp [ha, hb]))
          rw [h1]; rfl
        · rw [ite_eq_right hP]
          have hnil : (finList (n + 1)).filter (fun C => decide (n % 2 = 0 ∧ C.val = n)) = [] := by
            rw [List.filter_eq_nil_iff]; intro C _
            rw [decide_eq_false (fun (h : n % 2 = 0 ∧ C.val = n) => hP h.1)]; exact Bool.false_ne_true
          rw [hnil]; rfl
      rw [hsingle]; simp
    · intro x _ ⟨h1, h2⟩
      have ha := of_decide_eq_true h1
      have hb := of_decide_eq_true h2
      omega
  have hrow_last : ((finList (n + 1)).filter (fun C => predRC (Fin.last m, C))).length =
      (if m % 2 = 0 then (n + 1) / 2 else n / 2 + 1) +
      (if m % 2 = 0 then 1 else 0) + (if (m + n) % 2 = 0 then 1 else 0) := by
    have hdisj_len : ∀ (l : List (Fin (n + 1))) (p q : Fin (n + 1) → Bool),
        (∀ x ∈ l, ¬(p x = true ∧ q x = true)) →
        (l.filter (fun x => p x || q x)).length = (l.filter p).length + (l.filter q).length := by
      intro l p q hdj
      induction l with
      | nil => rfl
      | cons x xs ih =>
        have hx := hdj x (by simp)
        have hxs := ih (fun y hy => hdj y (by simp [hy]))
        simp only [List.filter_cons]
        cases hp : p x <;> cases hq : q x
        · simp [hxs]
        · simp [hxs]; omega
        · simp [hxs]; omega
        · exact False.elim (hx ⟨hp, hq⟩)
    have hfilt : (finList (n + 1)).filter (fun C => predRC (Fin.last m, C)) =
                 (finList (n + 1)).filter (fun C =>
                   (decide ((C.val + (m + 1)) % 2 = 0) || decide (m % 2 = 0 ∧ C.val = 0)) ||
                   decide ((m + n) % 2 = 0 ∧ C.val = n)) := by
      apply List.filter_congr; intro C _; dsimp only [predRC, Fin.val_last]
      by_cases h : ((C.val + (m + 1)) % 2 = 0 ∨ (m % 2 = 0 ∧ C.val = 0)) ∨ ((m + n) % 2 = 0 ∧ C.val = n)
      · have hr : ((decide ((C.val + (m + 1)) % 2 = 0) || decide (m % 2 = 0 ∧ C.val = 0)) ||
                   decide ((m + n) % 2 = 0 ∧ C.val = n)) = true := by
          rcases h with (h1 | h2) | h3
          · simp [h1]
          · simp [h2]
          · simp [h3]
        rw [hr, decide_eq_true]
        rcases h with (h1 | ⟨h2a, h2b⟩) | ⟨h3a, h3b⟩
        · exact ⟨by omega, Or.inr ⟨by omega, Or.inr rfl⟩⟩
        · exact ⟨by omega, Or.inl ⟨by omega, Or.inl h2b⟩⟩
        · exact ⟨by omega, Or.inl ⟨by omega, Or.inr h3b⟩⟩
      · have hr : ((decide ((C.val + (m + 1)) % 2 = 0) || decide (m % 2 = 0 ∧ C.val = 0)) ||
                   decide ((m + n) % 2 = 0 ∧ C.val = n)) = false := by
          have h1 : ¬((C.val + (m + 1)) % 2 = 0) := fun x => h (Or.inl (Or.inl x))
          have h2 : ¬(m % 2 = 0 ∧ C.val = 0) := fun x => h (Or.inl (Or.inr x))
          have h3 : ¬((m + n) % 2 = 0 ∧ C.val = n) := fun x => h (Or.inr x)
          rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3]; rfl
        rw [hr, decide_eq_false]
        intro ⟨_, hor⟩; apply h
        rcases hor with ⟨hev, hC0 | hCn⟩ | ⟨hodd, _⟩
        · exact Or.inl (Or.inr ⟨by omega, hC0⟩)
        · exact Or.inr ⟨by omega, hCn⟩
        · exact Or.inl (Or.inl (by omega))
    rw [hfilt, hdisj_len, hdisj_len]
    · rw [hcount_parity n (m + 1)]
      have hsingle : ∀ (k : Nat) (hk : k < n + 1) (P : Prop) [Decidable P],
          ((finList (n + 1)).filter (fun C => decide (P ∧ C.val = k))).length = if P then 1 else 0 := by
        intro k hk P _
        by_cases hP : P
        · rw [ite_eq_left hP]
          have h1 : (finList (n + 1)).filter (fun C => decide (P ∧ C.val = k)) = [⟨k, hk⟩] := by
            have hnod := nodup_filter (nodup_finList (n + 1)) (fun C => decide (P ∧ C.val = k))
            have hmem : (⟨k, hk⟩ : Fin (n + 1)) ∈ (finList (n + 1)).filter (fun C => decide (P ∧ C.val = k)) :=
              List.mem_filter.mpr ⟨mem_finList _, decide_eq_true ⟨hP, rfl⟩⟩
            have hsub : ∀ x ∈ (finList (n + 1)).filter (fun C => decide (P ∧ C.val = k)), x = ⟨k, hk⟩ := by
              intro x hx; exact Fin.ext (of_decide_eq_true (List.mem_filter.mp hx).2).2
            cases hl : (finList (n + 1)).filter (fun C => decide (P ∧ C.val = k)) with
            | nil => rw [hl] at hmem; cases hmem
            | cons a as =>
              rw [hl] at hnod hsub
              have ha : a = ⟨k, hk⟩ := hsub a (by simp)
              cases as with
              | nil => rw [ha]
              | cons b bs =>
                have hb : b = ⟨k, hk⟩ := hsub b (by simp)
                exact False.elim ((List.nodup_cons.mp hnod).1 (by simp [ha, hb]))
          rw [h1]; rfl
        · rw [ite_eq_right hP]
          have hnil : (finList (n + 1)).filter (fun C => decide (P ∧ C.val = k)) = [] := by
            rw [List.filter_eq_nil_iff]; intro C _
            rw [decide_eq_false (fun (h : P ∧ C.val = k) => hP h.1)]; exact Bool.false_ne_true
          rw [hnil]; rfl
      rw [hsingle 0 (Nat.succ_pos n) (m % 2 = 0), hsingle n (Nat.lt_succ_self n) ((m + n) % 2 = 0)]
      by_cases hm2 : m % 2 = 0
      · have hm12 : ¬((m + 1) % 2 = 0) := by omega
        simp [hm2, hm12]
      · have hm12 : (m + 1) % 2 = 0 := by omega
        simp [hm2, hm12]
    · intro x _ ⟨h1, h2⟩
      have ha := of_decide_eq_true h1
      have hb := of_decide_eq_true h2
      omega
    · intro x _ ⟨h1, h2⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
      have hb := of_decide_eq_true h2
      rcases h1 with ha | ha <;> omega
  -- Now evaluate the `foldr (· + ·) 0` over `finList (m + 1)`!
  have hfold_append : ∀ (l1 l2 : List Nat),
      (l1 ++ l2).foldr (· + ·) 0 = l1.foldr (· + ·) 0 + l2.foldr (· + ·) 0 := by
    intro l1 l2
    induction l1 with
    | nil => simp
    | cons a as ih => simp [ih]; omega
  -- Directly prove by induction on `k ≤ m`:
  have hsum_prefix : ∀ (k : Nat) (hk : k ≤ m),
      ((finList (k + 1)).map (fun R : Fin (k + 1) =>
        if R.val = 0 then (n + 1) / 2 + (if n % 2 = 0 then 1 else 0)
        else (if R.val % 2 = 0 then 1 else 0) + (if (R.val + n) % 2 = 0 then 1 else 0))).foldr (· + ·) 0 =
      (n + 1) / 2 + (k / 2) + (if n % 2 = 0 then k / 2 + 1 else (k + 1) / 2) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hfl : finList 1 = [⟨0, by omega⟩] := rfl
      rw [hfl]; simp
    | succ k' ih =>
      intro hk
      rw [finList_succ, List.map_append, hfold_append, List.map_map]
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.add_zero, Fin.val_last]
      have hprev := ih (by omega)
      have hcast_eq : (fun x : Fin (k' + 1) =>
          if x.castSucc.val = 0 then (n + 1) / 2 + (if n % 2 = 0 then 1 else 0)
          else (if x.castSucc.val % 2 = 0 then 1 else 0) + (if (x.castSucc.val + n) % 2 = 0 then 1 else 0)) =
          (fun x : Fin (k' + 1) =>
          if x.val = 0 then (n + 1) / 2 + (if n % 2 = 0 then 1 else 0)
          else (if x.val % 2 = 0 then 1 else 0) + (if (x.val + n) % 2 = 0 then 1 else 0)) := rfl
      change ((finList (k' + 1)).map (fun x : Fin (k' + 1) =>
          if x.castSucc.val = 0 then (n + 1) / 2 + (if n % 2 = 0 then 1 else 0)
          else (if x.castSucc.val % 2 = 0 then 1 else 0) + (if (x.castSucc.val + n) % 2 = 0 then 1 else 0))).foldr (· + ·) 0 +
          (if k' + 1 = 0 then _ else _) = _
      rw [hcast_eq, hprev]
      have hne0 : k' + 1 ≠ 0 := by omega
      rw [ite_eq_right hne0]
      by_cases hn2 : n % 2 = 0 <;> by_cases hk2 : (k' + 1) % 2 = 0 <;> by_cases hkn2 : (k' + 1 + n) % 2 = 0 <;>
        simp [hn2, hk2, hkn2] <;> omega
  -- Split `finList (m + 1)` into `finList m` (mapped by `castSucc`) ++ `[Fin.last m]`!
  have hsplit_m : ((finList (m + 1)).map (fun R => ((finList (n + 1)).filter (fun C => predRC (R, C))).length)).foldr (· + ·) 0 =
      ((finList m).map (fun R : Fin m =>
        if R.val = 0 then (n + 1) / 2 + (if n % 2 = 0 then 1 else 0)
        else (if R.val % 2 = 0 then 1 else 0) + (if (R.val + n) % 2 = 0 then 1 else 0))).foldr (· + ·) 0 +
      ((finList (n + 1)).filter (fun C => predRC (Fin.last m, C))).length := by
    rw [finList_succ m, List.map_append, hfold_append, List.map_map]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.add_zero]
    have hmap : (finList m).map ((fun R => ((finList (n + 1)).filter (fun C => predRC (R, C))).length) ∘ Fin.castSucc) =
                (finList m).map (fun R : Fin m =>
                  if R.val = 0 then (n + 1) / 2 + (if n % 2 = 0 then 1 else 0)
                  else (if R.val % 2 = 0 then 1 else 0) + (if (R.val + n) % 2 = 0 then 1 else 0)) := by
      apply List.map_congr_left
      intro R _
      dsimp only [Function.comp]
      by_cases hR0 : R.val = 0
      · rw [ite_eq_left hR0]
        have hReq : R.castSucc = ⟨0, Nat.succ_pos m⟩ := Fin.ext hR0
        rw [hReq]; exact hrow_zero
      · rw [ite_eq_right hR0]
        exact hrow_mid R.castSucc (by simp; omega) R.isLt
    rw [hmap]
  rw [hsplit_m, hrow_last]
  have hpre' : ((finList m).map (fun R : Fin m =>
        if R.val = 0 then (n + 1) / 2 + (if n % 2 = 0 then 1 else 0)
        else (if R.val % 2 = 0 then 1 else 0) + (if (R.val + n) % 2 = 0 then 1 else 0))).foldr (· + ·) 0 =
      (n + 1) / 2 + ((m - 1) / 2) + (if n % 2 = 0 then (m - 1) / 2 + 1 else (m - 1 + 1) / 2) := by
    cases m with
    | zero => omega
    | succ m' =>
      have hsub : m' + 1 - 1 = m' := by omega
      rw [hsub]
      exact hsum_prefix m' (by omega)
  rw [hpre']
  by_cases hm2 : m % 2 = 0 <;> by_cases hn2 : n % 2 = 0 <;> by_cases hmn2 : (m + n) % 2 = 0 <;>
    simp [hm2, hn2, hmn2] <;> omega

/-- **Link 2 Complete (Knuth Line-Graph Reduction)**:
    `det (outLaplacian (wallDigraph m n hm hn).adjWeight) = 2 ^ ((m - 1) * (n - 1)) * det (gridOutLaplacian m n)`! -/
theorem det_wall_eq_pow2_det_grid (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    det (outLaplacian (wallDigraph m n hm hn).adjWeight) =
    (2 : Int) ^ ((m - 1) * (n - 1)) * det (gridOutLaplacian m n) := by
  let NA := wallN m n
  let NV := gridN m n
  let dA : Fin NA → Int := fun a => if wallIsDeg2 m n a.castSucc then 1 else 2
  let dV : Fin NV → Int := fun v => if gridOutDeg m n v.castSucc = 1 then 2 else 1
  have hdA_eq : ∀ a : Fin NA, dA a = dV (wallHeadV m n hm hn a) := by
    intro a
    have h := wallOutDeg_eq_gridOutDeg m n hm hn a
    dsimp only [dA, dV, wallHeadV]
    have hcast : (⟨(wallHead m n hm hn a.castSucc).val, wallHead_ne_last m n hm hn a⟩ : Fin NV).castSucc =
                 wallHead m n hm hn a.castSucc := Fin.ext rfl
    rw [hcast]
    cases hd : wallIsDeg2 m n a.castSucc
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have h1 : gridOutDeg m n (wallHead m n hm hn a.castSucc) = 1 := by omega
      simp [h1]
    · simp only [hd, ↓reduceIte] at h ⊢
      have h2 : gridOutDeg m n (wallHead m n hm hn a.castSucc) = 2 := by omega
      simp [h2]
  let X : Mat Int NA NV := fun a v => if wallHeadV m n hm hn a = v then dA a else 0
  let Y : Mat Int NV NA := fun v a => if wallTail m n hm hn a.castSucc = v.castSucc then 1 else 0
  -- Identity 1: `2 I_{NA} - X Y = diag(dA) * outLaplacian(wallDigraph)`!
  have hXY : matSub (matSmul (2 : Int) (matId NA)) (matMul X Y) =
             matMul (matDiag dA) (outLaplacian (wallDigraph m n hm hn).adjWeight) := by
    funext a b
    simp only [matSub, matSmul, matId, matMul, matDiag, CRing.sub]
    rw [finSum_single (wallHeadV m n hm hn a), finSum_single a]
    · simp only [X, Y, ↓reduceIte]
      have hhead_cast : (wallHeadV m n hm hn a).castSucc = wallHead m n hm hn a.castSucc := Fin.ext rfl
      rw [hhead_cast]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl, wallDigraph_outLaplacian_diag m n hm hn a]
        have hne_th : wallHead m n hm hn a.castSucc ≠ wallTail m n hm hn a.castSucc := by
          intro heq
          have h1 := wallDigraph_adjWeight_eq_lineGraph m n hm hn a a.castSucc
          rw [ite_eq_left heq] at h1
          have h0 := (wallDigraph m n hm hn).adjWeight_loopless a
          omega
        rw [ite_eq_right hne_th.symm]
        dsimp only [dA]
        cases wallIsDeg2 m n a.castSucc <;> decide
      · rw [ite_eq_right hab]
        unfold outLaplacian
        rw [ite_eq_right hab, wallDigraph_adjWeight_eq_lineGraph m n hm hn a b.castSucc]
        by_cases hht : wallHead m n hm hn a.castSucc = wallTail m n hm hn b.castSucc
        · rw [ite_eq_left hht.symm, ite_eq_left hht]
          change 2 * 0 + -(dA a * 1) = dA a * -(1 : Int)
          rw [Int.mul_zero, Int.zero_add, Int.mul_one, Int.mul_neg, Int.mul_one]
        · rw [ite_eq_right (fun h => hht h.symm), ite_eq_right hht]
          change 2 * 0 + -(dA a * 0) = dA a * -(0 : Int)
          simp
    · intro t ht; rw [ite_eq_right (Ne.symm ht)]; exact Int.zero_mul _
    · intro t ht; dsimp only [X]; rw [ite_eq_right (Ne.symm ht)]; exact Int.zero_mul _
  -- Identity 2: `2 I_{NV} - Y X = gridOutLaplacian * diag(dV)`!
  have hYX : matSub (matSmul (2 : Int) (matId NV)) (matMul Y X) =
             matMul (gridOutLaplacian m n) (matDiag dV) := by
    funext u v
    simp only [matSub, matSmul, matId, matMul, matDiag, CRing.sub]
    rw [finSum_single v]
    · simp only [↓reduceIte]
      have hsum : finSum (R := Int) (fun a : Fin NA => CRing.mul (Y u a) (X a v)) =
                  (if gridAdj m n u v then 1 else 0) * dV v := by
        have hterm : ∀ a : Fin NA, CRing.mul (Y u a) (X a v) =
            CRing.mul (if wallTail m n hm hn a.castSucc = u.castSucc ∧ wallHeadV m n hm hn a = v then (1 : Int) else 0) (dV v) := by
          intro a
          dsimp only [Y, X]
          by_cases h1 : wallTail m n hm hn a.castSucc = u.castSucc
          · by_cases h2 : wallHeadV m n hm hn a = v
            · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, hdA_eq a, h2]
            · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun (h : _ ∧ _) => h2 h.2)]
              exact (Int.mul_zero 1).trans (Int.zero_mul _).symm
          · rw [ite_eq_right h1, ite_eq_right (fun (h : _ ∧ _) => h1 h.1)]
            exact (Int.zero_mul _).trans (Int.zero_mul _).symm
        rw [finSum_congr hterm, ← finSum_mul_right, wall_edge_count_eq_gridAdj m n hm hn u v]
        rfl
      rw [hsum]
      change (2 : Int) * (if u = v then 1 else 0) + -((if gridAdj m n u v = true then 1 else 0) * dV v) =
             gridOutLaplacian m n u v * dV v
      by_cases huv : u = v
      · subst huv
        rw [ite_eq_left rfl]
        have hnot_adj : gridAdj m n u u = false := by
          dsimp only [gridAdj]; split <;> exact decide_eq_false (by omega)
        rw [hnot_adj]
        dsimp only [gridOutLaplacian, dV]
        rw [ite_eq_left rfl]
        have h12 : gridOutDeg m n u.castSucc = 1 ∨ gridOutDeg m n u.castSucc = 2 := by
          dsimp only [gridOutDeg]; split <;> split <;> first | exact Or.inr rfl | exact Or.inl rfl
        rcases h12 with h1 | h2
        · simp [h1]
        · simp [h2]
      · rw [ite_eq_right huv]
        dsimp only [gridOutLaplacian]
        rw [ite_eq_right huv]
        cases gridAdj m n u v
        · simp
        · simp [Int.neg_one_mul]
    · intro t ht; rw [ite_eq_right ht]; exact Int.mul_zero _
  -- Apply `det_scaled_sylvester` with `c = 2`, `X`, `Y`!
  have hsylv := det_scaled_sylvester (R := Int) (2 : Int) X Y
  rw [hXY, hYX, det_mul, det_mul, det_diag, det_diag] at hsylv
  have hdetA : finProd (R := Int) dA = (2 : Int) ^ (2 * m + 2 * n - 1) := by
    have h1 : dA = fun a => if !(wallIsDeg2 m n a.castSucc) then (2 : Int) else 1 := by
      funext a; dsimp only [dA]; cases wallIsDeg2 m n a.castSucc <;> rfl
    rw [h1, finProd_pow_two_bool, count_deg1_walls m n hm hn]
  have hdetV : finProd (R := Int) dV = (2 : Int) ^ (m + n + 1) := by
    have h1 : dV = fun v => if decide (gridOutDeg m n v.castSucc = 1) then (2 : Int) else 1 := by
      funext v; dsimp only [dV]; by_cases h : gridOutDeg m n v.castSucc = 1 <;> simp [h]
    rw [h1, finProd_pow_two_bool, count_deg1_gridV m n hm hn]
  rw [hdetA, hdetV, CRing.pow_int, CRing.pow_int] at hsylv
  change (2 : Int) ^ NA * (det (gridOutLaplacian m n) * (2 : Int) ^ (m + n + 1)) =
         (2 : Int) ^ NV * ((2 : Int) ^ (2 * m + 2 * n - 1) * det (outLaplacian (wallDigraph m n hm hn).adjWeight)) at hsylv
  -- Combine powers of `2` and cancel `2 ^ (NV + (2*m + 2*n - 1))`!
  have hexp : NA + (m + n + 1) = (NV + (2 * m + 2 * n - 1)) + (m - 1) * (n - 1) := by
    have hNA := wallN_succ m n hm hn
    have hNV := gridN_succ m n
    have h1 : (m + 1) * n = m * n + n := Nat.add_one_mul m n
    have h2 : m * (n + 1) = m * n + m := Nat.mul_add_one m n
    have h3 : (m + 1) * (n + 1) = m * n + m + n + 1 := by
      rw [Nat.add_one_mul, Nat.mul_add_one]; omega
    have h4 : (m - 1) * (n - 1) + m + n = m * n + 1 := by
      have hm_eq : (m - 1) + 1 = m := by omega
      have hn_eq : (n - 1) + 1 = n := by omega
      have : ((m - 1) + 1) * ((n - 1) + 1) = (m - 1) * (n - 1) + (m - 1) + (n - 1) + 1 := by
        rw [Nat.add_one_mul, Nat.mul_add_one]; omega
      rw [hm_eq, hn_eq] at this; omega
    omega
  have hlhs : (2 : Int) ^ (NV + (2 * m + 2 * n - 1)) * det (outLaplacian (wallDigraph m n hm hn).adjWeight) =
              (2 : Int) ^ (NV + (2 * m + 2 * n - 1)) * ((2 : Int) ^ ((m - 1) * (n - 1)) * det (gridOutLaplacian m n)) := by
    calc (2 : Int) ^ (NV + (2 * m + 2 * n - 1)) * det (outLaplacian (wallDigraph m n hm hn).adjWeight)
        = (2 : Int) ^ NV * ((2 : Int) ^ (2 * m + 2 * n - 1) * det (outLaplacian (wallDigraph m n hm hn).adjWeight)) := by
          rw [Int.pow_add, Int.mul_assoc]
      _ = (2 : Int) ^ NA * (det (gridOutLaplacian m n) * (2 : Int) ^ (m + n + 1)) := hsylv.symm
      _ = (2 : Int) ^ (NA + (m + n + 1)) * det (gridOutLaplacian m n) := by
          rw [Int.mul_comm (det (gridOutLaplacian m n)), ← Int.mul_assoc, ← Int.pow_add]
      _ = (2 : Int) ^ (NV + (2 * m + 2 * n - 1)) * ((2 : Int) ^ ((m - 1) * (n - 1)) * det (gridOutLaplacian m n)) := by
          rw [hexp, Int.pow_add, Int.mul_assoc]
  exact int_mul_pow_cancel (by omega : (0 : Int) < 2) hlhs

/-! ### Link 3: Bipartite Schur Complement (`gridOutLaplacian` → `evenFullLaplacian`) -/

/-- Parity test for non-root grid corners: `true` iff `(R + C) % 2 = 0`. -/
def isEvenGrid (m n : Nat) (v : Fin (gridN m n)) : Bool :=
  decide ((gridR m n v.castSucc + gridC m n v.castSucc) % 2 = 0)

/-- Non-root even-parity corners `E' = E \ {(0, 0)}` of the `(m+1) × (n+1)` grid. -/
def evenList (m n : Nat) : List (Fin (gridN m n)) :=
  (finList (gridN m n)).filter (isEvenGrid m n)

/-- All odd-parity corners `O_all` of the `(m+1) × (n+1)` grid (none of them is `(0, 0)`). -/
def oddAllList (m n : Nat) : List (Fin (gridN m n)) :=
  (finList (gridN m n)).filter (fun v => !(isEvenGrid m n v))

theorem nodup_evenList (m n : Nat) : (evenList m n).Nodup :=
  nodup_filter (nodup_finList _) _

theorem nodup_oddAllList (m n : Nat) : (oddAllList m n).Nodup :=
  nodup_filter (nodup_finList _) _

theorem mem_evenList (m n : Nat) (v : Fin (gridN m n)) :
    v ∈ evenList m n ↔ isEvenGrid m n v = true := by
  unfold evenList; rw [List.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_finList v, h⟩⟩

theorem mem_oddAllList (m n : Nat) (v : Fin (gridN m n)) :
    v ∈ oddAllList m n ↔ isEvenGrid m n v = false := by
  unfold oddAllList; rw [List.mem_filter]
  constructor
  · intro ⟨_, hb⟩; cases h : isEvenGrid m n v <;> simp_all
  · intro hb; exact ⟨mem_finList v, by simp [hb]⟩

theorem evenList_getElem_even (m n : Nat) (i : Fin (evenList m n).length) :
    (gridR m n ((evenList m n)[i]).castSucc + gridC m n ((evenList m n)[i]).castSucc) % 2 = 0 := by
  have hmem : (evenList m n)[i] ∈ evenList m n := List.getElem_mem i.isLt
  exact of_decide_eq_true ((mem_evenList m n _).mp hmem)

theorem oddAllList_getElem_odd (m n : Nat) (j : Fin (oddAllList m n).length) :
    (gridR m n ((oddAllList m n)[j]).castSucc + gridC m n ((oddAllList m n)[j]).castSucc) % 2 = 1 := by
  have hmem : (oddAllList m n)[j] ∈ oddAllList m n := List.getElem_mem j.isLt
  have hf := (mem_oddAllList m n _).mp hmem
  unfold isEvenGrid at hf
  have hne : ¬((gridR m n ((oddAllList m n)[j]).castSucc + gridC m n ((oddAllList m n)[j]).castSucc) % 2 = 0) :=
    of_decide_eq_false hf
  omega

theorem list_nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hmem : x ∈ xs := heq ▸ List.getElem_mem (by simp at hj; omega)
        exact False.elim (hx hmem)
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hmem : x ∈ xs := heq.symm ▸ List.getElem_mem (by simp at hi; omega)
        exact False.elim (hx hmem)
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hxs (by simp at hi; omega) (by simp at hj; omega) heq)

theorem evenList_getElem_inj (m n : Nat) {i j : Fin (evenList m n).length}
    (h : (evenList m n)[i] = (evenList m n)[j]) : i = j :=
  Fin.ext (list_nodup_getElem_inj (nodup_evenList m n) i.isLt j.isLt h)

theorem oddAllList_getElem_inj (m n : Nat) {i j : Fin (oddAllList m n).length}
    (h : (oddAllList m n)[i] = (oddAllList m n)[j]) : i = j :=
  Fin.ext (list_nodup_getElem_inj (nodup_oddAllList m n) i.isLt j.isLt h)

theorem even_odd_length_add (m n : Nat) :
    (evenList m n).length + (oddAllList m n).length = gridN m n := by
  have hsplit : ∀ {α : Type} (l : List α) (p : α → Bool),
      (l.filter p).length + (l.filter (fun x => !(p x))).length = l.length := by
    intro α l p
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p x <;> simp <;> omega
  unfold evenList oddAllList
  rw [hsplit, length_finList]

/-- Degree of an even corner `(R, C)` in the full diagonal graph `G_even^full`. -/
def evenFullDeg (m n R C : Nat) : Nat :=
  (if 0 < R ∧ R < m then 2 else 1) * (if 0 < C ∧ C < n then 2 else 1)

/-- Grounded Laplacian `L(G_even^full)_{(0,0)}` indexed by `evenList m n`. -/
def evenFullLaplacian (m n : Nat) : Mat Int (evenList m n).length (evenList m n).length :=
  fun i j =>
    let ui := (evenList m n)[i]
    let uj := (evenList m n)[j]
    let Ri := gridR m n ui.castSucc
    let Ci := gridC m n ui.castSucc
    let Rj := gridR m n uj.castSucc
    let Cj := gridC m n uj.castSucc
    if i = j then (evenFullDeg m n Ri Ci : Int)
    else if (Ri + 1 = Rj ∨ Rj + 1 = Ri) ∧ (Ci + 1 = Cj ∨ Cj + 1 = Ci) then -1
    else 0

/-- Count of internal even corners `|E_int(m, n)| = ⌈(m-1)(n-1)/2⌉ = ((m-1)(n-1) + 1) / 2`. -/
def evenIntCount (m n : Nat) : Nat :=
  ((m - 1) * (n - 1) + 1) / 2

theorem evenIntCount_symm (m n : Nat) : evenIntCount m n = evenIntCount n m := by
  unfold evenIntCount; rw [Nat.mul_comm]

/-- Count of even corners with `0 < R < m`. -/
def evenMidCount (m n : Nat) : Nat :=
  ((evenList m n).filter (fun u => decide (0 < gridR m n u.castSucc ∧ gridR m n u.castSucc < m))).length

/-- Count of odd corners with `0 < R < m`. -/
def oddMidCount (m n : Nat) : Nat :=
  ((oddAllList m n).filter (fun w => decide (0 < gridR m n w.castSucc ∧ gridR m n w.castSucc < m))).length

theorem finList_cons (n : Nat) :
    finList (n + 1) = ⟨0, Nat.succ_pos n⟩ :: (finList n).map Fin.succ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    calc finList (k + 2)
        = (finList (k + 1)).map Fin.castSucc ++ [Fin.last (k + 1)] := finList_succ (k + 1)
      _ = (⟨0, Nat.succ_pos k⟩ :: (finList k).map Fin.succ).map Fin.castSucc ++ [Fin.last (k + 1)] := by rw [ih]
      _ = ⟨0, Nat.succ_pos (k + 1)⟩ :: ((finList k).map (Fin.castSucc ∘ Fin.succ) ++ [Fin.last (k + 1)]) := by
          rw [List.map_cons, List.cons_append, List.map_map]; rfl
      _ = ⟨0, Nat.succ_pos (k + 1)⟩ :: ((finList k).map Fin.castSucc ++ [Fin.last k]).map Fin.succ := by
          rw [List.map_append, List.map_map]; simp only [List.map_cons, List.map_nil]; rfl
      _ = ⟨0, Nat.succ_pos (k + 1)⟩ :: (finList (k + 1)).map Fin.succ := by rw [← finList_succ k]

/-- Helper: filtering `finList l.length` by `p l[i]` has the same length as `l.filter p`. -/
theorem filter_finList_getElem_length {α : Type} (l : List α) (p : α → Bool) :
    ((finList l.length).filter (fun i : Fin l.length => p l[i])).length = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change ((finList (xs.length + 1)).filter (fun i : Fin (xs.length + 1) => p (x :: xs)[i])).length =
           ((x :: xs).filter p).length
    rw [finList_cons, List.filter_cons, List.filter_cons, List.filter_map]
    have hcomp : (finList xs.length).filter ((fun i : Fin (xs.length + 1) => p (x :: xs)[i]) ∘ Fin.succ) =
                 (finList xs.length).filter (fun i : Fin xs.length => p xs[i]) := rfl
    rw [hcomp]
    have h0 : (x :: xs)[(⟨0, Nat.succ_pos xs.length⟩ : Fin (xs.length + 1))] = x := rfl
    rw [h0]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_map]; exact ih
    · simp only [↓reduceIte, List.length_cons, List.length_map]; exact congrArg Nat.succ ih

/-- Helper: product of `2` on `p l[i]` and `1` otherwise equals `2 ^ (l.filter p).length`. -/
theorem finProd_pow_two_list {α : Type} (l : List α) (p : α → Bool) :
    finProd (R := Int) (fun i : Fin l.length => if p l[i] then (2 : Int) else 1) =
    (2 : Int) ^ (l.filter p).length := by
  rw [finProd_pow_two_bool, filter_finList_getElem_length]

/-- Helper: count of `x ∈ Fin (k + 1)` with `(x + p) % 2 = 0`. -/
theorem count_fin_parity (k p : Nat) :
    ((finList (k + 1)).filter (fun x => decide ((x.val + p) % 2 = 0))).length =
    if p % 2 = 0 then k / 2 + 1 else (k + 1) / 2 := by
  induction k with
  | zero =>
    have hfl : finList 1 = [⟨0, by omega⟩] := rfl
    rw [hfl]; simp only [List.filter_cons, List.filter_nil]
    by_cases hp : p % 2 = 0 <;> simp [hp]
  | succ k' ih =>
    rw [finList_succ, List.filter_append, List.length_append, List.filter_map, List.length_map]
    simp only [List.filter_cons, List.filter_nil, Fin.val_last]
    have hcongr : (finList (k' + 1)).filter ((fun x : Fin (k' + 2) => decide ((x.val + p) % 2 = 0)) ∘ Fin.castSucc) =
                  (finList (k' + 1)).filter (fun x : Fin (k' + 1) => decide ((x.val + p) % 2 = 0)) := rfl
    rw [hcongr, ih]
    by_cases hp : p % 2 = 0 <;> by_cases h1 : (k' + 1 + p) % 2 = 0 <;> simp [hp, h1] <;> omega

/-- **Parity Counting Identity for Link 3**:
    `(m - 1) * (n - 1) + oddMidCount m n = evenMidCount m n + 2 * evenIntCount m n`. -/
theorem parity_mid_identity (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (m - 1) * (n - 1) + oddMidCount m n = evenMidCount m n + 2 * evenIntCount m n := by
  -- Biject both filtered lists onto `prodList (finList (m - 1)) (finList (n + 1))` filtered by parity!
  let box := prodList (finList (m - 1)) (finList (n + 1))
  have hmid_eq : ∀ (wantEven : Bool),
      (((finList (gridN m n)).filter (fun v => if wantEven then isEvenGrid m n v else !(isEvenGrid m n v))).filter
        (fun v => decide (0 < gridR m n v.castSucc ∧ gridR m n v.castSucc < m))).length =
      (box.filter (fun p => decide (((p.1.val + 1 + p.2.val) % 2 = 0) ↔ wantEven = true))).length := by
    intro wantEven
    let L := ((finList (gridN m n)).filter (fun v => if wantEven then isEvenGrid m n v else !(isEvenGrid m n v))).filter
             (fun v => decide (0 < gridR m n v.castSucc ∧ gridR m n v.castSucc < m))
    let R_list := box.filter (fun p => decide (((p.1.val + 1 + p.2.val) % 2 = 0) ↔ wantEven = true))
    by_cases hm1 : m = 1
    · subst hm1
      have hL : L = [] := by
        rw [List.filter_eq_nil_iff]; intro v _
        rw [decide_eq_false (by omega)]; exact Bool.false_ne_true
      have hR : R_list = [] := rfl
      change L.length = R_list.length
      rw [hL, hR]
      rfl
    · have hm2 : 2 ≤ m := by omega
      let fwd : Fin (gridN m n) → Fin (m - 1) × Fin (n + 1) := fun v =>
        let r := gridR m n v.castSucc
        let c := gridC m n v.castSucc
        (if h : 0 < r ∧ r < m then ⟨r - 1, by omega⟩ else ⟨0, by omega⟩,
         ⟨c, by have := (gridRC_bounds m n v.castSucc).2; omega⟩)
      let bwd : Fin (m - 1) × Fin (n + 1) → Fin (gridN m n) := fun p =>
        ⟨(gridV m n (p.1.val + 1) p.2.val (by have := p.1.isLt; omega) (by have := p.2.isLt; omega)).val, by
          unfold gridV
          have hne0 : ¬(p.1.val + 1 = 0 ∧ p.2.val = 0) := by omega
          rw [ite_eq_right hne0]; dsimp only
          have h1 : (p.1.val + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) (by have := p.1.isLt; omega)
          have h2 : (m + 1) * (n + 1) = m * (n + 1) + (n + 1) := Nat.add_one_mul m (n + 1)
          have h3 := gridN_succ m n
          have h4 : 1 * (n + 1) ≤ (p.1.val + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
          rw [Nat.one_mul] at h4
          have := p.2.isLt; omega⟩
      apply length_eq_of_bij (nodup_filter (nodup_filter (nodup_finList _) _) _)
        (nodup_filter (nodup_prodList (nodup_finList _) (nodup_finList _)) _) fwd bwd
      · intro v hv
        have ⟨hv1, hv2⟩ := List.mem_filter.mp hv
        have hpar := (List.mem_filter.mp hv1).2
        have hInt := of_decide_eq_true hv2
        rw [List.mem_filter]
        refine ⟨mem_prodList.mpr ⟨mem_finList _, mem_finList _⟩, decide_eq_true ?_⟩
        dsimp only [fwd]; rw [dite_eq_left hInt]; dsimp only
        have hadd : gridR m n v.castSucc - 1 + 1 = gridR m n v.castSucc := by omega
        rw [hadd]
        unfold isEvenGrid at hpar
        cases wantEven
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not] at hpar ⊢
          exact ⟨fun h => False.elim (hpar h), False.elim⟩
        · simp only [↓reduceIte, decide_eq_true_eq] at hpar ⊢
          exact ⟨fun _ => trivial, fun _ => hpar⟩
      · intro p hp
        have hpar := of_decide_eq_true (List.mem_filter.mp hp).2
        have hb_cast : (bwd p).castSucc = gridV m n (p.1.val + 1) p.2.val (by have := p.1.isLt; omega) (by have := p.2.isLt; omega) :=
          Fin.ext rfl
        have hd := gridV_decode m n (p.1.val + 1) p.2.val (by have := p.1.isLt; omega) (by have := p.2.isLt; omega)
        rw [List.mem_filter, List.mem_filter]
        refine ⟨⟨mem_finList _, ?_⟩, decide_eq_true ?_⟩
        · unfold isEvenGrid; rw [hb_cast, hd.1, hd.2]
          cases wantEven
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]
            intro h; exact Bool.false_ne_true (hpar.mp h)
          · simp only [↓reduceIte, decide_eq_true_eq]; exact hpar.mpr rfl
        · rw [hb_cast, hd.1]; exact ⟨Nat.succ_pos _, by have := p.1.isLt; omega⟩
      · intro v hv
        have hInt := of_decide_eq_true (List.mem_filter.mp hv).2
        apply Fin.ext; dsimp only [bwd, fwd]; rw [dite_eq_left hInt]; dsimp only
        have hadd : gridR m n v.castSucc - 1 + 1 = gridR m n v.castSucc := by omega
        have heq := gridV_eq_of_eq m n hadd (rfl : gridC m n v.castSucc = gridC m n v.castSucc)
          (hR1 := by omega) (hC1 := (gridRC_bounds m n v.castSucc).2)
          (hR2 := (gridRC_bounds m n v.castSucc).1) (hC2 := (gridRC_bounds m n v.castSucc).2)
        exact (congrArg Fin.val heq).trans (congrArg Fin.val (gridV_reconstruct m n v.castSucc))
      · intro p _
        have hb_cast : (bwd p).castSucc = gridV m n (p.1.val + 1) p.2.val (by have := p.1.isLt; omega) (by have := p.2.isLt; omega) :=
          Fin.ext rfl
        have hd := gridV_decode m n (p.1.val + 1) p.2.val (by have := p.1.isLt; omega) (by have := p.2.isLt; omega)
        have hInt : 0 < gridR m n (bwd p).castSucc ∧ gridR m n (bwd p).castSucc < m := by
          rw [hb_cast, hd.1]; exact ⟨Nat.succ_pos _, by have := p.1.isLt; omega⟩
        dsimp only [fwd]; rw [dite_eq_left hInt]
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · change gridR m n (bwd p).castSucc - 1 = p.1.val; rw [hb_cast, hd.1]; exact Nat.add_sub_cancel p.1.val 1
        · change gridC m n (bwd p).castSucc = p.2.val; rw [hb_cast, hd.2]
  have hev_len : evenMidCount m n =
      (box.filter (fun p => decide ((p.1.val + 1 + p.2.val) % 2 = 0))).length := by
    have h := hmid_eq true
    dsimp only [evenMidCount, evenList]
    have h1 : (box.filter (fun p => decide (((p.1.val + 1 + p.2.val) % 2 = 0) ↔ true = true))) =
              (box.filter (fun p => decide ((p.1.val + 1 + p.2.val) % 2 = 0))) := by
      apply List.filter_congr; intro p _; simp
    rw [← h1]; exact h
  have hodd_len : oddMidCount m n =
      (box.filter (fun p => decide ((p.1.val + 1 + p.2.val) % 2 = 1))).length := by
    have h := hmid_eq false
    dsimp only [oddMidCount, oddAllList]
    have h1 : (box.filter (fun p => decide (((p.1.val + 1 + p.2.val) % 2 = 0) ↔ false = true))) =
              (box.filter (fun p => decide ((p.1.val + 1 + p.2.val) % 2 = 1))) := by
      apply List.filter_congr; intro p _
      by_cases h0 : (p.1.val + 1 + p.2.val) % 2 = 0
      · have h1' : ¬((p.1.val + 1 + p.2.val) % 2 = 1) := by omega
        rw [decide_eq_false h1']; simp [h0]
      · have h1' : (p.1.val + 1 + p.2.val) % 2 = 1 := by omega
        rw [decide_eq_true h1']; simp [h0]
    rw [← h1]; exact h
  -- Induct on `a = m - 1`: `oddSum(a, n) = evenSum(a, n) + (if a % 2 = 1 ∧ n % 2 = 0 then 1 else 0)`!
  have hprod_len : ∀ {α β : Type} (la : List α) (lb : List β) (p : α × β → Bool),
      ((prodList la lb).filter p).length =
      (la.map (fun a => (lb.filter (fun b => p (a, b))).length)).foldr (· + ·) 0 := by
    intro α β la lb p
    induction la with
    | nil => rfl
    | cons a as ih =>
      unfold prodList
      rw [List.flatMap_cons, List.filter_append, List.length_append, List.filter_map, List.length_map]
      simp only [List.map_cons, List.foldr_cons]; rw [← ih]; rfl
  have hfold_append : ∀ (l1 l2 : List Nat),
      (l1 ++ l2).foldr (· + ·) 0 = l1.foldr (· + ·) 0 + l2.foldr (· + ·) 0 := by
    intro l1 l2; induction l1 with
    | nil => simp
    | cons a as ih => simp [ih]; omega
  have hdiff : ∀ a : Nat,
      ((prodList (finList a) (finList (n + 1))).filter (fun p => decide ((p.1.val + 1 + p.2.val) % 2 = 1))).length =
      ((prodList (finList a) (finList (n + 1))).filter (fun p => decide ((p.1.val + 1 + p.2.val) % 2 = 0))).length +
      (if a % 2 = 1 ∧ n % 2 = 0 then 1 else 0) := by
    intro a
    induction a with
    | zero => rfl
    | succ a' ih =>
      rw [hprod_len, hprod_len] at ih ⊢
      rw [finList_succ a', List.map_append, List.map_append, hfold_append, hfold_append, List.map_map, List.map_map]
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.add_zero, Fin.val_last]
      have hcast1 : (finList a').map ((fun r : Fin (a' + 1) => ((finList (n + 1)).filter (fun c => decide ((r.val + 1 + c.val) % 2 = 1))).length) ∘ Fin.castSucc) =
                    (finList a').map (fun r : Fin a' => ((finList (n + 1)).filter (fun c => decide ((r.val + 1 + c.val) % 2 = 1))).length) := rfl
      have hcast0 : (finList a').map ((fun r : Fin (a' + 1) => ((finList (n + 1)).filter (fun c => decide ((r.val + 1 + c.val) % 2 = 0))).length) ∘ Fin.castSucc) =
                    (finList a').map (fun r : Fin a' => ((finList (n + 1)).filter (fun c => decide ((r.val + 1 + c.val) % 2 = 0))).length) := rfl
      rw [hcast1, hcast0, ih]
      have hrow0 : ((finList (n + 1)).filter (fun c => decide ((a' + 1 + c.val) % 2 = 0))).length =
                   if (a' + 1) % 2 = 0 then n / 2 + 1 else (n + 1) / 2 := by
        have h := count_fin_parity n (a' + 1)
        have hc : (finList (n + 1)).filter (fun c => decide ((a' + 1 + c.val) % 2 = 0)) =
                  (finList (n + 1)).filter (fun c => decide ((c.val + (a' + 1)) % 2 = 0)) := by
          apply List.filter_congr; intro c _; rw [Nat.add_comm (a' + 1) c.val]
        rw [hc]; exact h
      have hrow1 : ((finList (n + 1)).filter (fun c => decide ((a' + 1 + c.val) % 2 = 1))).length =
                   if (a' + 2) % 2 = 0 then n / 2 + 1 else (n + 1) / 2 := by
        have h := count_fin_parity n (a' + 2)
        have hc : (finList (n + 1)).filter (fun c => decide ((a' + 1 + c.val) % 2 = 1)) =
                  (finList (n + 1)).filter (fun c => decide ((c.val + (a' + 2)) % 2 = 0)) := by
          apply List.filter_congr; intro c _
          by_cases h0 : (a' + 1 + c.val) % 2 = 1
          · have h2 : (c.val + (a' + 2)) % 2 = 0 := by omega
            simp [h0, h2]
          · have h2 : ¬((c.val + (a' + 2)) % 2 = 0) := by omega
            simp [h0, h2]
        rw [hc]; exact h
      rw [hrow0, hrow1]
      dsimp only
      by_cases ha : a' % 2 = 0 <;> by_cases hn2 : n % 2 = 0
      · have ha1 : ¬((a' + 1) % 2 = 0) := by omega
        have ha2 : (a' + 2) % 2 = 0 := by omega
        have ha01 : ¬(a' % 2 = 1 ∧ n % 2 = 0) := by omega
        have ha11 : (a' + 1) % 2 = 1 ∧ n % 2 = 0 := by omega
        rw [ite_eq_right ha1, ite_eq_left ha2, ite_eq_right ha01, ite_eq_left ha11]; omega
      · have ha1 : ¬((a' + 1) % 2 = 0) := by omega
        have ha2 : (a' + 2) % 2 = 0 := by omega
        have ha01 : ¬(a' % 2 = 1 ∧ n % 2 = 0) := by omega
        have ha11 : ¬((a' + 1) % 2 = 1 ∧ n % 2 = 0) := by omega
        rw [ite_eq_right ha1, ite_eq_left ha2, ite_eq_right ha01, ite_eq_right ha11]; omega
      · have ha1 : (a' + 1) % 2 = 0 := by omega
        have ha2 : ¬((a' + 2) % 2 = 0) := by omega
        have ha01 : a' % 2 = 1 ∧ n % 2 = 0 := by omega
        have ha11 : ¬((a' + 1) % 2 = 1 ∧ n % 2 = 0) := by omega
        rw [ite_eq_left ha1, ite_eq_right ha2, ite_eq_left ha01, ite_eq_right ha11]; omega
      · have ha1 : (a' + 1) % 2 = 0 := by omega
        have ha2 : ¬((a' + 2) % 2 = 0) := by omega
        have ha01 : ¬(a' % 2 = 1 ∧ n % 2 = 0) := by omega
        have ha11 : ¬((a' + 1) % 2 = 1 ∧ n % 2 = 0) := by omega
        rw [ite_eq_left ha1, ite_eq_right ha2, ite_eq_right ha01, ite_eq_right ha11]; omega
  rw [hev_len, hodd_len]; dsimp only [box]; rw [hdiff (m - 1)]
  unfold evenIntCount
  have hmod : ((m - 1) * (n - 1)) % 2 = (((m - 1) % 2) * ((n - 1) % 2)) % 2 := Nat.mul_mod (m - 1) (n - 1) 2
  by_cases ha : (m - 1) % 2 = 1 <;> by_cases hn2 : n % 2 = 0
  · have hnm : (n - 1) % 2 = 1 := by omega
    rw [ha, hnm] at hmod; have h1 : ((m - 1) * (n - 1)) % 2 = 1 := hmod
    rw [ite_eq_left ⟨ha, hn2⟩]; omega
  · have hnm : (n - 1) % 2 = 0 := by omega
    rw [ha, hnm] at hmod; have h0 : ((m - 1) * (n - 1)) % 2 = 0 := hmod
    rw [ite_eq_right (by omega : ¬((m - 1) % 2 = 1 ∧ n % 2 = 0))]; omega
  · have ham : (m - 1) % 2 = 0 := by omega
    rw [ham] at hmod; simp only [Nat.zero_mul, Nat.zero_mod] at hmod
    rw [ite_eq_right (by omega : ¬((m - 1) % 2 = 1 ∧ n % 2 = 0))]; omega
  · have ham : (m - 1) % 2 = 0 := by omega
    rw [ham] at hmod; simp only [Nat.zero_mul, Nat.zero_mod] at hmod
    rw [ite_eq_right (by omega : ¬((m - 1) % 2 = 1 ∧ n % 2 = 0))]; omega

/-- **Link 3 Complete (Bipartite Schur Complement)**:
    `2 ^ evenMidCount m n * det (gridOutLaplacian m n) = 2 ^ oddMidCount m n * det (evenFullLaplacian m n)`. -/
theorem det_grid_schur (m n : Nat) (_hm : 1 ≤ m) (_hn : 1 ≤ n) :
    (2 : Int) ^ evenMidCount m n * det (gridOutLaplacian m n) =
    (2 : Int) ^ oddMidCount m n * det (evenFullLaplacian m n) := by
  let nE := (evenList m n).length
  let nO := (oddAllList m n).length
  have hlen : nE + nO = gridN m n := even_odd_length_add m n
  -- Define the four blocks of `gridOutLaplacian m n` under `(evenList, oddAllList)`!
  let L_EE : Mat Int nE nE := fun i i' => gridOutLaplacian m n (evenList m n)[i] (evenList m n)[i']
  let L_EO : Mat Int nE nO := fun i j => gridOutLaplacian m n (evenList m n)[i] (oddAllList m n)[j]
  let L_OE : Mat Int nO nE := fun j i => gridOutLaplacian m n (oddAllList m n)[j] (evenList m n)[i]
  let L_OO : Mat Int nO nO := fun j j' => gridOutLaplacian m n (oddAllList m n)[j] (oddAllList m n)[j']
  -- Step 1: `det (gridOutLaplacian m n) = det (blockMat L_EE L_EO L_OE L_OO)` via `det_eq_of_bij`!
  let fwd : Fin (nE + nO) → Fin (gridN m n) := fun k =>
    if h : k.val < nE then (evenList m n)[(⟨k.val, h⟩ : Fin nE)]
    else (oddAllList m n)[(⟨k.val - nE, by omega⟩ : Fin nO)]
  have hfwd_inj : ∀ k1 k2 : Fin (nE + nO), fwd k1 = fwd k2 → k1 = k2 := by
    intro k1 k2 heq
    dsimp only [fwd] at heq
    by_cases h1 : k1.val < nE <;> by_cases h2 : k2.val < nE
    · rw [dite_eq_left h1, dite_eq_left h2] at heq
      have hidx := evenList_getElem_inj m n (i := ⟨k1.val, h1⟩) (j := ⟨k2.val, h2⟩) heq
      have hval : k1.val = k2.val := congrArg (Fin.val : Fin nE → Nat) hidx
      exact Fin.ext hval
    · rw [dite_eq_left h1, dite_eq_right h2] at heq
      have he := evenList_getElem_even m n ⟨k1.val, h1⟩
      have ho := oddAllList_getElem_odd m n ⟨k2.val - nE, by omega⟩
      rw [heq] at he; omega
    · rw [dite_eq_right h1, dite_eq_left h2] at heq
      have ho := oddAllList_getElem_odd m n ⟨k1.val - nE, by omega⟩
      have he := evenList_getElem_even m n ⟨k2.val, h2⟩
      rw [heq] at ho; omega
    · rw [dite_eq_right h1, dite_eq_right h2] at heq
      have hidx := congrArg (Fin.val : Fin nO → Nat) (oddAllList_getElem_inj m n (i := ⟨k1.val - nE, by omega⟩) (j := ⟨k2.val - nE, by omega⟩) heq)
      exact Fin.ext (by dsimp only at hidx; omega)
  let f' : Fin (gridN m n) → Fin (gridN m n) := fun x => fwd (Fin.cast hlen.symm x)
  have hf'_inj : ∀ x y, f' x = f' y → x = y := fun x y h => by
    have hcast : Fin.cast hlen.symm x = Fin.cast hlen.symm y := hfwd_inj _ _ h
    have hval : x.val = y.val := congrArg (Fin.val : Fin (nE + nO) → Nat) hcast
    exact Fin.ext hval
  let bwd : Fin (gridN m n) → Fin (nE + nO) := fun v => Fin.cast hlen.symm (invFun f' v)
  have hdet_blk : det (blockMat L_EE L_EO L_OE L_OO) = det (gridOutLaplacian m n) := by
    have hinv := invFun_spec f' hf'_inj
    apply det_eq_of_bij hlen (blockMat L_EE L_EO L_OE L_OO) (gridOutLaplacian m n) fwd bwd
    · intro k
      apply hfwd_inj
      dsimp only [bwd]
      change f' (invFun f' (fwd k)) = fwd k
      exact hinv.2 (fwd k)
    · intro v
      dsimp only [bwd]
      change f' (invFun f' v) = v
      exact hinv.2 v
    · intro i j
      unfold blockMat
      dsimp only [fwd]
      by_cases hi : i.val < nE <;> by_cases hj : j.val < nE
      · rw [dite_eq_left hi, dite_eq_left hj, dite_eq_left hi, dite_eq_left hj]
      · rw [dite_eq_left hi, dite_eq_right hj, dite_eq_left hi, dite_eq_right hj]
      · rw [dite_eq_right hi, dite_eq_left hj, dite_eq_right hi, dite_eq_left hj]
      · rw [dite_eq_right hi, dite_eq_right hj, dite_eq_right hi, dite_eq_right hj]
  -- Step 2: Explicit diagonal structure of `L_EE` and `L_OO`!
  let dE : Fin nE → Int := fun i => (gridOutDeg m n ((evenList m n)[i]).castSucc : Int)
  let dO : Fin nO → Int := fun j => (gridOutDeg m n ((oddAllList m n)[j]).castSucc : Int)
  let dO_tilde : Fin nO → Int := fun j =>
    let w := (oddAllList m n)[j]
    if 0 < gridR m n w.castSucc ∧ gridR m n w.castSucc < m then 1 else 2
  let dE_row : Fin nE → Int := fun i =>
    let u := (evenList m n)[i]
    if 0 < gridR m n u.castSucc ∧ gridR m n u.castSucc < m then 1 else 2
  have hLEE : L_EE = matDiag dE := by
    funext i i'
    dsimp only [L_EE, gridOutLaplacian, matDiag, dE]
    by_cases h : i = i'
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
    · have hne : (evenList m n)[i] ≠ (evenList m n)[i'] := fun heq => h (evenList_getElem_inj m n heq)
      rw [ite_eq_right hne, ite_eq_right h]
      have hnot_adj : gridAdj m n (evenList m n)[i] (evenList m n)[i'] = false := by
        unfold gridAdj
        have he1 := evenList_getElem_even m n i
        have he2 := evenList_getElem_even m n i'
        rw [ite_eq_left he1]; exact decide_eq_false (by omega)
      rw [hnot_adj]; rfl
  have hLOO : L_OO = matDiag dO := by
    funext j j'
    dsimp only [L_OO, gridOutLaplacian, matDiag, dO]
    by_cases h : j = j'
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
    · have hne : (oddAllList m n)[j] ≠ (oddAllList m n)[j'] := fun heq => h (oddAllList_getElem_inj m n heq)
      rw [ite_eq_right hne, ite_eq_right h]
      have hnot_adj : gridAdj m n (oddAllList m n)[j] (oddAllList m n)[j'] = false := by
        unfold gridAdj
        have ho1 := oddAllList_getElem_odd m n j
        have ho2 := oddAllList_getElem_odd m n j'
        rw [ite_eq_right (by omega : ¬((gridR m n ((oddAllList m n)[j]).castSucc + gridC m n ((oddAllList m n)[j]).castSucc) % 2 = 0))]
        exact decide_eq_false (by omega)
      rw [hnot_adj]; rfl
  have hL_OO_prod : matMul (matDiag dO_tilde) L_OO = matSmul (2 : Int) (matId nO) := by
    rw [hLOO]
    funext j j'
    simp only [matMul, matDiag, matSmul, matId]
    rw [finSum_single j]
    · simp only [↓reduceIte]
      by_cases h : j = j'
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
        dsimp only [dO_tilde, dO, gridOutDeg]
        have ho := oddAllList_getElem_odd m n j
        have hne : ¬((gridR m n ((oddAllList m n)[j]).castSucc + gridC m n ((oddAllList m n)[j]).castSucc) % 2 = 0) := by omega
        rw [ite_eq_right hne]
        by_cases hR : 0 < gridR m n ((oddAllList m n)[j]).castSucc ∧ gridR m n ((oddAllList m n)[j]).castSucc < m
        · rw [ite_eq_left hR, ite_eq_left hR]; rfl
        · rw [ite_eq_right hR, ite_eq_right hR]; rfl
      · rw [ite_eq_right h, ite_eq_right h]; exact (Int.mul_zero _).trans (Int.mul_zero 2).symm
    · intro t ht; rw [ite_eq_right (Ne.symm ht)]; exact Int.zero_mul _
  -- Step 3: Multiply `blockMat L_EE L_EO L_OE L_OO` on the left by `P = blockMat (2 I) (-L_EO * diag(dO_tilde)) 0 I`!
  let P : Mat Int (nE + nO) (nE + nO) :=
    blockMat (matSmul (2 : Int) (matId nE)) (matNeg (matMul L_EO (matDiag dO_tilde))) (matZero nO nE) (matId nO)
  let M : Mat Int (nE + nO) (nE + nO) := blockMat L_EE L_EO L_OE L_OO
  -- Prove the Schur complement `2 L_EE - L_EO * diag(dO_tilde) * L_OE = diag(dE_row) * evenFullLaplacian`!
  have hSchur : matAdd (matMul (matSmul (2 : Int) (matId nE)) L_EE)
                       (matMul (matNeg (matMul L_EO (matDiag dO_tilde))) L_OE) =
                matMul (matDiag dE_row) (evenFullLaplacian m n) := by
    funext i i'
    let ui := (evenList m n)[i]
    let ui' := (evenList m n)[i']
    let Ri := gridR m n ui.castSucc; let Ci := gridC m n ui.castSucc
    let Ri' := gridR m n ui'.castSucc; let Ci' := gridC m n ui'.castSucc
    have hevi : (Ri + Ci) % 2 = 0 := evenList_getElem_even m n i
    have hevi' : (Ri' + Ci') % 2 = 0 := evenList_getElem_even m n i'
    -- Evaluate each of the three matrix products at `(i, i')`!
    have hterm1 : matMul (matSmul (2 : Int) (matId nE)) L_EE i i' =
                  if i = i' then 2 * dE i else 0 := by
      rw [hLEE]; simp only [matMul, matSmul, matId, matDiag]
      rw [finSum_single i]
      · simp only [↓reduceIte]
        by_cases h : i = i'
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; change (2 * 1) * dE i = 2 * dE i; rw [Int.mul_one]
        · rw [ite_eq_right h, ite_eq_right h]; exact Int.mul_zero _
      · intro t ht; rw [ite_eq_right (Ne.symm ht)]
        change ((2 : Int) * 0) * _ = 0; rw [Int.mul_zero, Int.zero_mul]
    have hterm2 : matMul (matNeg (matMul L_EO (matDiag dO_tilde))) L_OE i i' =
                  if (Ri + 1 = Ri' ∨ Ri' + 1 = Ri) ∧ (Ci + 1 = Ci' ∨ Ci' + 1 = Ci) then -dE_row i else 0 := by
      -- Simplify `(matNeg (L_EO * diag(dO_tilde)) * L_OE)(i, i')`!
      have hinner : ∀ j : Fin nO,
          CRing.mul (matNeg (matMul L_EO (matDiag dO_tilde)) i j) (L_OE j i') =
          -(L_EO i j * dO_tilde j * L_OE j i') := by
        intro j
        simp only [matNeg, matMul, matDiag]
        rw [finSum_single j]
        · simp only [↓reduceIte]; change -(L_EO i j * dO_tilde j) * L_OE j i' = -(L_EO i j * dO_tilde j * L_OE j i')
          exact Int.neg_mul _ _
        · intro t ht; rw [ite_eq_right ht]; exact Int.mul_zero _
      change finSum (R := Int) (fun j => CRing.mul (matNeg (matMul L_EO (matDiag dO_tilde)) i j) (L_OE j i')) = _
      rw [finSum_congr hinner]
      -- Each term `j` is nonzero iff `w_j = (Ri, Ci')` AND `|Ri - Ri'| = 1 ∧ |Ci - Ci'| = 1`!
      have hterm_j : ∀ j : Fin nO,
          -(L_EO i j * dO_tilde j * L_OE j i') =
          if ((Ri + 1 = Ri' ∨ Ri' + 1 = Ri) ∧ (Ci + 1 = Ci' ∨ Ci' + 1 = Ci)) ∧
             gridR m n ((oddAllList m n)[j]).castSucc = Ri ∧
             gridC m n ((oddAllList m n)[j]).castSucc = Ci'
          then -dE_row i else 0 := by
        intro j
        let wj := (oddAllList m n)[j]
        let Rw := gridR m n wj.castSucc; let Cw := gridC m n wj.castSucc
        have hodd_w : (Rw + Cw) % 2 = 1 := oddAllList_getElem_odd m n j
        have hne1 : ui ≠ wj := fun heq => by have := congrArg (fun v => (gridR m n v.castSucc + gridC m n v.castSucc) % 2) heq; omega
        have hne2 : wj ≠ ui' := fun heq => by have := congrArg (fun v => (gridR m n v.castSucc + gridC m n v.castSucc) % 2) heq; omega
        have hEO : L_EO i j = if Ri = Rw ∧ (Ci + 1 = Cw ∨ Cw + 1 = Ci) then -1 else 0 := by
          dsimp only [L_EO, gridOutLaplacian]; rw [ite_eq_right hne1]
          unfold gridAdj; rw [ite_eq_left hevi]
          by_cases h : Ri = Rw ∧ (Ci + 1 = Cw ∨ Cw + 1 = Ci)
          · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]
          · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, ite_eq_right h]
        have hOE : L_OE j i' = if Cw = Ci' ∧ (Rw + 1 = Ri' ∨ Ri' + 1 = Rw) then -1 else 0 := by
          dsimp only [L_OE, gridOutLaplacian]; rw [ite_eq_right hne2]
          unfold gridAdj; rw [ite_eq_right (by omega : ¬((Rw + Cw) % 2 = 0))]
          by_cases h : Cw = Ci' ∧ (Rw + 1 = Ri' ∨ Ri' + 1 = Rw)
          · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]
          · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, ite_eq_right h]
        rw [hEO, hOE]
        by_cases hcond : ((Ri + 1 = Ri' ∨ Ri' + 1 = Ri) ∧ (Ci + 1 = Ci' ∨ Ci' + 1 = Ci)) ∧ Rw = Ri ∧ Cw = Ci'
        · rw [ite_eq_left hcond]
          have hc1 : Ri = Rw ∧ (Ci + 1 = Cw ∨ Cw + 1 = Ci) := ⟨hcond.2.1.symm, by rw [hcond.2.2]; exact hcond.1.2⟩
          have hc2 : Cw = Ci' ∧ (Rw + 1 = Ri' ∨ Ri' + 1 = Rw) := ⟨hcond.2.2, by rw [hcond.2.1]; exact hcond.1.1⟩
          rw [ite_eq_left hc1, ite_eq_left hc2]
          have hd_eq : dO_tilde j = dE_row i := by
            dsimp only [dO_tilde, dE_row]; change (if 0 < Rw ∧ Rw < m then (1 : Int) else 2) = if 0 < Ri ∧ Ri < m then 1 else 2
            rw [hcond.2.1]
          rw [hd_eq]; omega
        · rw [ite_eq_right hcond]
          by_cases hc1 : Ri = Rw ∧ (Ci + 1 = Cw ∨ Cw + 1 = Ci)
          · by_cases hc2 : Cw = Ci' ∧ (Rw + 1 = Ri' ∨ Ri' + 1 = Rw)
            · exfalso; apply hcond
              exact ⟨⟨by rw [hc1.1]; exact hc2.2, by rw [← hc2.1]; exact hc1.2⟩, hc1.1.symm, hc2.1⟩
            · rw [ite_eq_right hc2]; simp
          · rw [ite_eq_right hc1]; simp
      rw [finSum_congr hterm_j]
      by_cases hdiag : (Ri + 1 = Ri' ∨ Ri' + 1 = Ri) ∧ (Ci + 1 = Ci' ∨ Ci' + 1 = Ci)
      · rw [ite_eq_left hdiag]
        -- Construct the unique `w0 = gridV m n Ri Ci'` in `oddAllList m n`!
        have hRi : Ri ≤ m := (gridRC_bounds m n ui.castSucc).1
        have hCi' : Ci' ≤ n := (gridRC_bounds m n ui'.castSucc).2
        have hodd0 : (Ri + Ci') % 2 = 1 := by omega
        have hne0 : ¬(Ri = 0 ∧ Ci' = 0) := by omega
        have hw0_lt : (gridV m n Ri Ci' hRi hCi').val < gridN m n := by
          unfold gridV; rw [ite_eq_right hne0]; dsimp only
          have h1 : Ri * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) hRi
          have h2 : (m + 1) * (n + 1) = m * (n + 1) + (n + 1) := Nat.add_one_mul m (n + 1)
          have h3 := gridN_succ m n
          have hpos : 1 ≤ Ri * (n + 1) + Ci' := by
            by_cases hR0 : Ri = 0
            · have : Ci' ≠ 0 := fun hc => hne0 ⟨hR0, hc⟩; omega
            · have hmul : 1 * (n + 1) ≤ Ri * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
              rw [Nat.one_mul] at hmul; omega
          omega
        let w0 : Fin (gridN m n) := ⟨(gridV m n Ri Ci' hRi hCi').val, hw0_lt⟩
        have hw0_cast : w0.castSucc = gridV m n Ri Ci' hRi hCi' := Fin.ext rfl
        have hw0_dec := gridV_decode m n Ri Ci' hRi hCi'
        have hw0_mem : w0 ∈ oddAllList m n := by
          rw [mem_oddAllList]; unfold isEvenGrid; rw [hw0_cast, hw0_dec.1, hw0_dec.2]
          exact decide_eq_false (by omega)
        have hex : ∃ j0 : Fin nO, (oddAllList m n)[j0] = w0 := by
          rcases List.getElem_of_mem hw0_mem with ⟨k, hk, heq⟩
          exact ⟨⟨k, hk⟩, heq⟩
        rcases hex with ⟨j0, hj0⟩
        rw [finSum_single j0]
        · rw [ite_eq_left ⟨hdiag, by rw [hj0, hw0_cast]; exact hw0_dec.1, by rw [hj0, hw0_cast]; exact hw0_dec.2⟩]
        · intro j hj
          refine ite_eq_right (fun ⟨_, hR, hC⟩ => hj ?_)
          apply oddAllList_getElem_inj m n
          rw [hj0]
          apply Fin.ext
          change ((oddAllList m n)[j]).castSucc.val = w0.castSucc.val
          rw [hw0_cast, ← gridV_reconstruct m n ((oddAllList m n)[j]).castSucc]
          exact congrArg Fin.val (gridV_eq_of_eq m n hR hC)
      · rw [ite_eq_right hdiag]
        change finSum (R := Int) _ = (CRing.zero : Int)
        rw [← finSum_zero nO]
        apply finSum_congr; intro j
        exact ite_eq_right (fun h => hdiag h.1)
    have hrhs : matMul (matDiag dE_row) (evenFullLaplacian m n) i i' =
                dE_row i * evenFullLaplacian m n i i' := by
      simp only [matMul, matDiag]
      rw [finSum_single i]
      · simp only [↓reduceIte]; rfl
      · intro t ht; rw [ite_eq_right (Ne.symm ht)]; exact Int.zero_mul _
    change matMul (matSmul (2 : Int) (matId nE)) L_EE i i' +
           matMul (matNeg (matMul L_EO (matDiag dO_tilde))) L_OE i i' =
           matMul (matDiag dE_row) (evenFullLaplacian m n) i i'
    rw [hterm1, hterm2, hrhs]
    unfold evenFullLaplacian
    by_cases hii' : i = i'
    · subst hii'
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have hnot_diag : ¬((Ri + 1 = Ri ∨ Ri + 1 = Ri) ∧ (Ci + 1 = Ci ∨ Ci + 1 = Ci)) := by omega
      rw [ite_eq_right hnot_diag, Int.add_zero]
      dsimp only [dE, dE_row, gridOutDeg, evenFullDeg]
      change 2 * ((if (Ri + Ci) % 2 = 0 then if 0 < Ci ∧ Ci < n then 2 else 1 else if 0 < Ri ∧ Ri < m then 2 else 1 : Nat) : Int) =
             (if 0 < Ri ∧ Ri < m then 1 else 2) * (((if 0 < Ri ∧ Ri < m then 2 else 1) * (if 0 < Ci ∧ Ci < n then 2 else 1) : Nat) : Int)
      rw [ite_eq_left hevi]
      by_cases hR : 0 < Ri ∧ Ri < m <;> by_cases hC : 0 < Ci ∧ Ci < n
      · rw [ite_eq_left hR, ite_eq_left hR, ite_eq_left hC]; rfl
      · rw [ite_eq_left hR, ite_eq_left hR, ite_eq_right hC]; rfl
      · rw [ite_eq_right hR, ite_eq_right hR, ite_eq_left hC]
      · rw [ite_eq_right hR, ite_eq_right hR, ite_eq_right hC]
    · rw [ite_eq_right hii', ite_eq_right hii', Int.zero_add]
      change (if (Ri + 1 = Ri' ∨ Ri' + 1 = Ri) ∧ (Ci + 1 = Ci' ∨ Ci' + 1 = Ci) then -dE_row i else 0) =
             dE_row i * (if (Ri + 1 = Ri' ∨ Ri' + 1 = Ri) ∧ (Ci + 1 = Ci' ∨ Ci' + 1 = Ci) then -1 else 0)
      by_cases hdiag : (Ri + 1 = Ri' ∨ Ri' + 1 = Ri) ∧ (Ci + 1 = Ci' ∨ Ci' + 1 = Ci)
      · rw [ite_eq_left hdiag, ite_eq_left hdiag]; omega
      · rw [ite_eq_right hdiag, ite_eq_right hdiag, Int.mul_zero]
  -- Prove upper-right block of `P * M` is `matZero nE nO`!
  have hUR : matAdd (matMul (matSmul (2 : Int) (matId nE)) L_EO)
                    (matMul (matNeg (matMul L_EO (matDiag dO_tilde))) L_OO) = matZero nE nO := by
    have h1 : matMul (matSmul (2 : Int) (matId nE)) L_EO = matSmul (2 : Int) L_EO := by
      funext i j; simp only [matMul, matSmul, matId]
      rw [finSum_single i]
      · simp only [↓reduceIte]; change ((2 : Int) * 1) * L_EO i j = 2 * L_EO i j; rw [Int.mul_one]
      · intro t ht; rw [ite_eq_right (Ne.symm ht)]
        change ((2 : Int) * 0) * L_EO t j = 0; rw [Int.mul_zero, Int.zero_mul]
    have h2 : matMul (matNeg (matMul L_EO (matDiag dO_tilde))) L_OO = matNeg (matSmul (2 : Int) L_EO) := by
      funext i j
      have hneg : matMul (matNeg (matMul L_EO (matDiag dO_tilde))) L_OO i j =
                  -(matMul (matMul L_EO (matDiag dO_tilde)) L_OO i j) := by
        change finSum (R := Int) (fun t => CRing.mul (CRing.neg (matMul L_EO (matDiag dO_tilde) i t)) (L_OO t j)) =
               CRing.neg (finSum (R := Int) (fun t => CRing.mul (matMul L_EO (matDiag dO_tilde) i t) (L_OO t j)))
        have hf : ∀ t : Fin nO, CRing.mul (CRing.neg (matMul L_EO (matDiag dO_tilde) i t)) (L_OO t j) =
                  CRing.neg (CRing.mul (matMul L_EO (matDiag dO_tilde) i t) (L_OO t j)) := fun t => Int.neg_mul _ _
        rw [finSum_congr hf, finSum_neg]
      rw [hneg, matMul_assoc, hL_OO_prod]
      simp only [matMul, matSmul, matId, matNeg]
      rw [finSum_single j]
      · simp only [↓reduceIte]; change -(L_EO i j * (2 * 1)) = -(2 * L_EO i j); rw [Int.mul_one, Int.mul_comm]
      · intro t ht; rw [ite_eq_right ht]; change L_EO i t * (2 * 0) = 0; rw [Int.mul_zero, Int.mul_zero]
    rw [h1, h2]
    funext i j; simp only [matAdd, matNeg, matZero]; exact Int.add_right_neg _
  have hLL : matAdd (matMul (matZero nO nE) L_EE) (matMul (matId nO) L_OE) = L_OE := by
    rw [matMul_id_left]; funext j i; simp only [matAdd, matMul, matZero]
    have hz : finSum (R := Int) (fun t : Fin nE => CRing.mul (CRing.zero : Int) (L_EE t i)) = 0 := by
      have hf : ∀ t : Fin nE, CRing.mul (CRing.zero : Int) (L_EE t i) = CRing.zero := fun t => Int.zero_mul _
      rw [finSum_congr hf]; exact finSum_zero nE
    rw [hz]; exact Int.zero_add _
  have hLR : matAdd (matMul (matZero nO nE) L_EO) (matMul (matId nO) L_OO) = L_OO := by
    rw [matMul_id_left]; funext j j'; simp only [matAdd, matMul, matZero]
    have hz : finSum (R := Int) (fun t : Fin nE => CRing.mul (CRing.zero : Int) (L_EO t j')) = 0 := by
      have hf : ∀ t : Fin nE, CRing.mul (CRing.zero : Int) (L_EO t j') = CRing.zero := fun t => Int.zero_mul _
      rw [finSum_congr hf]; exact finSum_zero nE
    rw [hz]; exact Int.zero_add _
  -- Step 4: Take `det (P * M)`!
  have hPM : matMul P M = blockMat (matMul (matDiag dE_row) (evenFullLaplacian m n)) (matZero nE nO) L_OE L_OO := by
    dsimp only [P, M]; rw [blockMat_mul, hSchur, hUR, hLL, hLR]
  have hdet_PM := congrArg det hPM
  rw [det_mul, det_blockLower, det_mul, det_diag, hLOO, det_diag] at hdet_PM
  have hdet_P : det P = (2 : Int) ^ nE := by
    dsimp only [P]; rw [det_blockUpper, det_smul_id, det_id, CRing.pow_int]
    exact Int.mul_one _
  rw [hdet_P, hdet_blk] at hdet_PM
  -- Step 5: Evaluate `finProd dE_row = 2 ^ evenBdRCount` and `finProd dO = 2 ^ oddMidCount`, then cancel `2 ^ evenBdRCount`!
  let evenBdRCount := ((evenList m n).filter (fun u => !(decide (0 < gridR m n u.castSucc ∧ gridR m n u.castSucc < m)))).length
  have hsplit_E : evenMidCount m n + evenBdRCount = nE := by
    have hsp : ∀ {α : Type} (l : List α) (p : α → Bool),
        (l.filter p).length + (l.filter (fun x => !(p x))).length = l.length := by
      intro α l p; induction l with
      | nil => rfl
      | cons x xs ih => simp only [List.filter_cons, List.length_cons]; cases p x <;> simp <;> omega
    exact hsp (evenList m n) (fun u => decide (0 < gridR m n u.castSucc ∧ gridR m n u.castSucc < m))
  have hdet_dE : finProd (R := Int) dE_row = (2 : Int) ^ evenBdRCount := by
    have hfn : dE_row = fun i : Fin nE =>
        if !(decide (0 < gridR m n ((evenList m n)[i]).castSucc ∧ gridR m n ((evenList m n)[i]).castSucc < m))
        then (2 : Int) else 1 := by
      funext i; dsimp only [dE_row]
      by_cases hR : 0 < gridR m n ((evenList m n)[i]).castSucc ∧ gridR m n ((evenList m n)[i]).castSucc < m
      · rw [ite_eq_left hR, decide_eq_true hR]; rfl
      · rw [ite_eq_right hR, decide_eq_false hR]; rfl
    rw [hfn]
    exact finProd_pow_two_list (evenList m n) (fun u => !(decide (0 < gridR m n u.castSucc ∧ gridR m n u.castSucc < m)))
  have hdet_dO : finProd (R := Int) dO = (2 : Int) ^ oddMidCount m n := by
    have hfn : dO = fun j : Fin nO =>
        if decide (0 < gridR m n ((oddAllList m n)[j]).castSucc ∧ gridR m n ((oddAllList m n)[j]).castSucc < m)
        then (2 : Int) else 1 := by
      funext j; dsimp only [dO, gridOutDeg]
      have ho := oddAllList_getElem_odd m n j
      have hne : ¬((gridR m n ((oddAllList m n)[j]).castSucc + gridC m n ((oddAllList m n)[j]).castSucc) % 2 = 0) := by omega
      rw [ite_eq_right hne]
      by_cases hR : 0 < gridR m n ((oddAllList m n)[j]).castSucc ∧ gridR m n ((oddAllList m n)[j]).castSucc < m
      · rw [ite_eq_left hR, decide_eq_true hR]; rfl
      · rw [ite_eq_right hR, decide_eq_false hR]; rfl
    rw [hfn]
    exact finProd_pow_two_list (oddAllList m n) (fun w => decide (0 < gridR m n w.castSucc ∧ gridR m n w.castSucc < m))
  rw [hdet_dE, hdet_dO] at hdet_PM
  change (2 : Int) ^ nE * det (gridOutLaplacian m n) =
         ((2 : Int) ^ evenBdRCount * det (evenFullLaplacian m n)) * (2 : Int) ^ oddMidCount m n at hdet_PM
  have hcancel : (2 : Int) ^ evenBdRCount * ((2 : Int) ^ evenMidCount m n * det (gridOutLaplacian m n)) =
                 (2 : Int) ^ evenBdRCount * ((2 : Int) ^ oddMidCount m n * det (evenFullLaplacian m n)) := by
    calc (2 : Int) ^ evenBdRCount * ((2 : Int) ^ evenMidCount m n * det (gridOutLaplacian m n))
        = (2 : Int) ^ (evenMidCount m n + evenBdRCount) * det (gridOutLaplacian m n) := by
          rw [← Int.mul_assoc, Int.mul_comm ((2 : Int) ^ evenBdRCount), ← Int.pow_add]
      _ = (2 : Int) ^ nE * det (gridOutLaplacian m n) := by rw [hsplit_E]
      _ = ((2 : Int) ^ evenBdRCount * det (evenFullLaplacian m n)) * (2 : Int) ^ oddMidCount m n := hdet_PM
      _ = (2 : Int) ^ evenBdRCount * ((2 : Int) ^ oddMidCount m n * det (evenFullLaplacian m n)) := by
          rw [Int.mul_assoc, Int.mul_comm (det (evenFullLaplacian m n))]
  exact int_mul_pow_cancel (by omega : (0 : Int) < 2) hcancel

/-- **Links 2 + 3 Combined**:
    `det (outLaplacian (wallDigraph m n hm hn).adjWeight) = 4 ^ evenIntCount m n * det (evenFullLaplacian m n)`! -/
theorem det_wall_eq_pow4_det_evenFull (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    det (outLaplacian (wallDigraph m n hm hn).adjWeight) =
    (4 : Int) ^ evenIntCount m n * det (evenFullLaplacian m n) := by
  have h2 := det_wall_eq_pow2_det_grid m n hm hn
  have h3 := det_grid_schur m n hm hn
  have hpar := parity_mid_identity m n hm hn
  have hpow4 : (2 : Int) ^ (2 * evenIntCount m n) = (4 : Int) ^ evenIntCount m n := by
    induction evenIntCount m n with
    | zero => rfl
    | succ k ih =>
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this, Int.pow_add, ih, Int.pow_succ]; rfl
  have heq : (2 : Int) ^ evenMidCount m n * det (outLaplacian (wallDigraph m n hm hn).adjWeight) =
             (2 : Int) ^ evenMidCount m n * ((4 : Int) ^ evenIntCount m n * det (evenFullLaplacian m n)) := by
    calc (2 : Int) ^ evenMidCount m n * det (outLaplacian (wallDigraph m n hm hn).adjWeight)
        = (2 : Int) ^ ((m - 1) * (n - 1)) * ((2 : Int) ^ evenMidCount m n * det (gridOutLaplacian m n)) := by
          rw [h2, ← Int.mul_assoc, Int.mul_comm ((2 : Int) ^ evenMidCount m n), Int.mul_assoc]
      _ = (2 : Int) ^ ((m - 1) * (n - 1)) * ((2 : Int) ^ oddMidCount m n * det (evenFullLaplacian m n)) := by
          rw [h3]
      _ = (2 : Int) ^ ((m - 1) * (n - 1) + oddMidCount m n) * det (evenFullLaplacian m n) := by
          rw [← Int.mul_assoc, ← Int.pow_add]
      _ = (2 : Int) ^ (evenMidCount m n + 2 * evenIntCount m n) * det (evenFullLaplacian m n) := by
          rw [hpar]
      _ = (2 : Int) ^ evenMidCount m n * ((4 : Int) ^ evenIntCount m n * det (evenFullLaplacian m n)) := by
          rw [Int.pow_add, hpow4, Int.mul_assoc]
  exact int_mul_pow_cancel (by omega : (0 : Int) < 2) heq

end A400778
