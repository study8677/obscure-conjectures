import A400778.BestTheorem

/-!
# OEIS A400778: Single-Loop Mirror Curves (Kolams) on an `m × n` Grid of Dots

This module directly formalizes the geometric definition of **OEIS A400778** (Karan Sharma,
Nov 23, 2026):
- Take an `m × n` grid of unit squares (each containing a dot at its center), with `m ≥ 1, n ≥ 1`.
- There are `(m - 1) * n` internal horizontal wall segments and `m * (n - 1)` internal vertical
  wall segments (total `2*m*n - m - n` internal walls).
- A mirror configuration `cfg : Fin ((m - 1) * n + m * (n - 1)) → Bool` places a two-sided
  mirror (`true`) or leaves an opening (`false`) on each internal wall. All `2*m + 2*n` outer
  boundary walls always act as mirrors (reflecting rays back into the grid).
- A ray travels at 45° along the `4 * m * n` diagonal segments inside the unit squares (4 per
  square, connecting midpoints of adjacent sides). When it hits a wall midpoint, it reflects
  into the same square if a mirror (or boundary) is present, and transmits straight into the
  neighboring square if no mirror is present.
- `T m n` counts the number of mirror configurations (out of `2^(2*m*n - m - n)`) for which
  the `4 * m * n` diagonal segments form a **single closed loop**.

We construct the canonical wall digraph `wallDigraph m n : Deg12Digraph (wallN m n) (4 * m * n)`
(which is the directed line graph `L(K_{m,n})` of the canonically oriented `(m+1) × (n+1)` grid),
establish an explicit bijection between single-loop mirror configurations and canonical
Eulerian circuits of `wallDigraph m n`, and apply `Deg12Digraph.best_det_eq` to obtain:
  `(T m n : Int) = det (outLaplacian (wallDigraph m n hm hn).adjWeight)`.
-/

namespace A400778

/-! ### Elementary Arithmetic Helpers -/

private theorem div_mul_add_right (r c n : Nat) (hn : 0 < n) (hc : c < n) :
    (r * n + c) / n = r := by
  rw [Nat.mul_comm r n, Nat.mul_add_div hn, Nat.div_eq_of_lt hc, Nat.add_zero]

private theorem mod_mul_add_right (r c n : Nat) (hc : c < n) :
    (r * n + c) % n = c := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]

private theorem div_lt_of_lt_mul_right {a b c : Nat} (h : a < b * c) : a / c < b :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm b c ▸ h)

private theorem mul4_pos {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) : 0 < 4 * m * n := by
  rw [Nat.mul_assoc]
  have := Nat.mul_pos hm hn
  omega

private theorem sub1_mul_add {a b : Nat} (ha : 1 ≤ a) : (a - 1) * b + b = a * b := by
  have h : (a - 1) + 1 = a := by omega
  calc (a - 1) * b + b = ((a - 1) + 1) * b := (Nat.add_one_mul (a - 1) b).symm
    _ = a * b := by rw [h]

/-! ### Wall Indexing and Grid Encoding -/

/-- Number of non-root walls in an `m × n` grid: `(m+1)*n + m*(n+1) - 1 = 2*m*n + m + n - 1`. -/
def wallN (m n : Nat) : Nat := 2 * m * n + m + n - 1

/-- Number of internal walls where mirrors may be placed: `(m - 1) * n + m * (n - 1)`. -/
def internalWallCount (m n : Nat) : Nat := (m - 1) * n + m * (n - 1)

theorem wallN_succ (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    wallN m n + 1 = (m + 1) * n + m * (n + 1) := by
  unfold wallN
  have h0 : 2 * m * n = m * n + m * n := by rw [Nat.mul_assoc, Nat.two_mul]
  have h1 : (m + 1) * n = m * n + n := Nat.add_one_mul m n
  have h2 : m * (n + 1) = m * n + m := Nat.mul_add_one m n
  omega

/-- Index of horizontal wall `H(r, c)` (`0 ≤ r ≤ m`, `0 ≤ c < n`) in `Fin (wallN m n + 1)`. -/
def hWall (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (r c : Nat) (hr : r ≤ m) (hc : c < n) :
    Fin (wallN m n + 1) :=
  ⟨r * n + c, by
    rw [wallN_succ m n hm hn]
    have h1 : r * n + c < (m + 1) * n := by
      have : r * n ≤ m * n := Nat.mul_le_mul_right n hr
      have : (m + 1) * n = m * n + n := Nat.add_one_mul m n
      omega
    omega⟩

/-- Index of vertical wall `V(r, c)` (`0 ≤ r < m`, `0 ≤ c ≤ n`) in `Fin (wallN m n + 1)`,
    placing the root wall `V(0, 0)` at `Fin.last (wallN m n)`. -/
def vWall (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (r c : Nat) (hr : r < m) (hc : c ≤ n) :
    Fin (wallN m n + 1) :=
  if r = 0 ∧ c = 0 then
    Fin.last (wallN m n)
  else
    ⟨(m + 1) * n + (r * (n + 1) + c - 1), by
      rw [wallN_succ m n hm hn]
      have hlt : r * (n + 1) + c < m * (n + 1) := by
        have h1 : (r + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) hr
        have h2 : (r + 1) * (n + 1) = r * (n + 1) + (n + 1) := Nat.add_one_mul r (n + 1)
        omega
      omega⟩

theorem hWall_lt (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (r c : Nat) (hr : r ≤ m) (hc : c < n) :
    (hWall m n hm hn r c hr hc).val < (m + 1) * n := by
  dsimp only [hWall]
  have : r * n ≤ m * n := Nat.mul_le_mul_right n hr
  have : (m + 1) * n = m * n + n := Nat.add_one_mul m n
  omega

theorem vWall_ge (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (r c : Nat) (hr : r < m) (hc : c ≤ n) :
    (m + 1) * n ≤ (vWall m n hm hn r c hr hc).val := by
  unfold vWall
  split
  · simp only [Fin.val_last]
    have h := wallN_succ m n hm hn
    have hpos : 1 ≤ m * (n + 1) := Nat.mul_pos hm (by omega)
    omega
  · simp only []
    omega

theorem hWall_ne_vWall (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (r1 c1 : Nat) (hr1 : r1 ≤ m) (hc1 : c1 < n)
    (r2 c2 : Nat) (hr2 : r2 < m) (hc2 : c2 ≤ n) :
    hWall m n hm hn r1 c1 hr1 hc1 ≠ vWall m n hm hn r2 c2 hr2 hc2 := by
  intro heq
  have h1 := hWall_lt m n hm hn r1 c1 hr1 hc1
  have h2 := vWall_ge m n hm hn r2 c2 hr2 hc2
  rw [heq] at h1
  omega

theorem hWall_inj (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {r1 c1 r2 c2 : Nat} {hr1 : r1 ≤ m} {hc1 : c1 < n} {hr2 : r2 ≤ m} {hc2 : c2 < n}
    (h : hWall m n hm hn r1 c1 hr1 hc1 = hWall m n hm hn r2 c2 hr2 hc2) :
    r1 = r2 ∧ c1 = c2 := by
  have hv : r1 * n + c1 = r2 * n + c2 := congrArg Fin.val h
  have hmod : c1 = c2 := by
    have h1 := congrArg (· % n) hv
    rw [mod_mul_add_right r1 c1 n hc1, mod_mul_add_right r2 c2 n hc2] at h1
    exact h1
  subst hmod
  have hmul : r1 * n = r2 * n := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right hn hmul, rfl⟩

theorem vWall_inj (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {r1 c1 r2 c2 : Nat} {hr1 : r1 < m} {hc1 : c1 ≤ n} {hr2 : r2 < m} {hc2 : c2 ≤ n}
    (h : vWall m n hm hn r1 c1 hr1 hc1 = vWall m n hm hn r2 c2 hr2 hc2) :
    r1 = r2 ∧ c1 = c2 := by
  unfold vWall at h
  have hwall_eq := wallN_succ m n hm hn
  by_cases h1 : r1 = 0 ∧ c1 = 0
  · by_cases h2 : r2 = 0 ∧ c2 = 0
    · exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
    · simp only [h1, h2, ↓reduceIte] at h
      have hv : wallN m n = (m + 1) * n + (r2 * (n + 1) + c2 - 1) := by
        simpa [Fin.val_last] using congrArg Fin.val h
      have hlt2 : r2 * (n + 1) + c2 < m * (n + 1) := by
        have ha : (r2 + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) hr2
        have hb : (r2 + 1) * (n + 1) = r2 * (n + 1) + (n + 1) := Nat.add_one_mul r2 (n + 1)
        omega
      have hpos2 : 1 ≤ r2 * (n + 1) + c2 := by
        by_cases hr0 : r2 = 0
        · have hc0 : c2 ≠ 0 := fun hc => h2 ⟨hr0, hc⟩
          omega
        · have : 1 * (n + 1) ≤ r2 * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
          omega
      omega
  · by_cases h2 : r2 = 0 ∧ c2 = 0
    · simp only [h1, h2, ↓reduceIte] at h
      have hv : (m + 1) * n + (r1 * (n + 1) + c1 - 1) = wallN m n := by
        simpa [Fin.val_last] using congrArg Fin.val h
      have hlt1 : r1 * (n + 1) + c1 < m * (n + 1) := by
        have ha : (r1 + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) hr1
        have hb : (r1 + 1) * (n + 1) = r1 * (n + 1) + (n + 1) := Nat.add_one_mul r1 (n + 1)
        omega
      have hpos1 : 1 ≤ r1 * (n + 1) + c1 := by
        by_cases hr0 : r1 = 0
        · have hc0 : c1 ≠ 0 := fun hc => h1 ⟨hr0, hc⟩
          omega
        · have : 1 * (n + 1) ≤ r1 * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
          omega
      omega
    · simp only [h1, h2, ↓reduceIte] at h
      have hv : (m + 1) * n + (r1 * (n + 1) + c1 - 1) = (m + 1) * n + (r2 * (n + 1) + c2 - 1) :=
        congrArg Fin.val h
      have hpos1 : 1 ≤ r1 * (n + 1) + c1 := by
        by_cases hr0 : r1 = 0
        · have hc0 : c1 ≠ 0 := fun hc => h1 ⟨hr0, hc⟩
          omega
        · have : 1 * (n + 1) ≤ r1 * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
          omega
      have hpos2 : 1 ≤ r2 * (n + 1) + c2 := by
        by_cases hr0 : r2 = 0
        · have hc0 : c2 ≠ 0 := fun hc => h2 ⟨hr0, hc⟩
          omega
        · have : 1 * (n + 1) ≤ r2 * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
          omega
      have heq : r1 * (n + 1) + c1 = r2 * (n + 1) + c2 := by omega
      have hmod : c1 = c2 := by
        have hm1 := congrArg (· % (n + 1)) heq
        rw [mod_mul_add_right r1 c1 (n + 1) (by omega),
            mod_mul_add_right r2 c2 (n + 1) (by omega)] at hm1
        exact hm1
      subst hmod
      have hmul : r1 * (n + 1) = r2 * (n + 1) := by omega
      exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) hmul, rfl⟩

theorem vWall_zero (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    vWall m n hm hn 0 0 hm (Nat.zero_le n) = Fin.last (wallN m n) := by
  simp [vWall]

/-! ### Diagonal Segment Encoding (`Fin (4 * m * n)`) -/

/-- Encode a 45° diagonal segment `(r, c, dr, dc)` inside cell `(r, c)` near corner `(r+dr, c+dc)`. -/
def segIdx (m n : Nat) (r c dr dc : Nat) (hr : r < m) (hc : c < n) (hdr : dr < 2) (hdc : dc < 2) :
    Fin (4 * m * n) :=
  ⟨((r * n + c) * 2 + dr) * 2 + dc, by
    have hrc : r * n + c < m * n := by
      have h1 : (r + 1) * n ≤ m * n := Nat.mul_le_mul_right n hr
      have h2 : (r + 1) * n = r * n + n := Nat.add_one_mul r n
      omega
    have h4 : 4 * m * n = m * n * 4 := by
      rw [Nat.mul_assoc, Nat.mul_comm 4 (m * n)]
    omega⟩

def segDC (e : Nat) : Nat := e % 2
def segDR (e : Nat) : Nat := (e / 2) % 2
def segC (n e : Nat) : Nat := (e / 4) % n
def segR (n e : Nat) : Nat := (e / 4) / n

theorem segIdx_decode (m n r c dr dc : Nat) (hr : r < m) (hc : c < n) (hdr : dr < 2) (hdc : dc < 2) :
    let e := (segIdx m n r c dr dc hr hc hdr hdc).val
    segR n e = r ∧ segC n e = c ∧ segDR e = dr ∧ segDC e = dc := by
  have hn : 0 < n := by omega
  dsimp only [segIdx, segR, segC, segDR, segDC]
  have hdc_eq : (((r * n + c) * 2 + dr) * 2 + dc) % 2 = dc := by omega
  have hdiv2 : (((r * n + c) * 2 + dr) * 2 + dc) / 2 = (r * n + c) * 2 + dr := by omega
  have hdr_eq : (((r * n + c) * 2 + dr) * 2 + dc) / 2 % 2 = dr := by rw [hdiv2]; omega
  have hdiv4 : (((r * n + c) * 2 + dr) * 2 + dc) / 4 = r * n + c := by omega
  rw [hdiv4]
  exact ⟨div_mul_add_right r c n hn hc, mod_mul_add_right r c n hc, hdr_eq, hdc_eq⟩

theorem seg_reconstruct {m n : Nat} (hn : 1 ≤ n) (e : Fin (4 * m * n)) :
    segR n e.val < m ∧ segC n e.val < n ∧ segDR e.val < 2 ∧ segDC e.val < 2 ∧
    segIdx m n (segR n e.val) (segC n e.val) (segDR e.val) (segDC e.val)
      (by
        have hlt := e.isLt
        have h4 : 4 * m * n = m * n * 4 := by rw [Nat.mul_assoc, Nat.mul_comm 4 (m * n)]
        have hd4 : e.val / 4 < m * n := by omega
        exact div_lt_of_lt_mul_right hd4)
      (Nat.mod_lt _ hn)
      (Nat.mod_lt _ (by omega))
      (Nat.mod_lt _ (by omega)) = e := by
  have hlt := e.isLt
  have h4 : 4 * m * n = m * n * 4 := by rw [Nat.mul_assoc, Nat.mul_comm 4 (m * n)]
  have hd4 : e.val / 4 < m * n := by omega
  have hr : segR n e.val < m := div_lt_of_lt_mul_right hd4
  refine ⟨hr, Nat.mod_lt _ hn, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), ?_⟩
  apply Fin.ext
  dsimp only [segIdx, segR, segC, segDR, segDC]
  have hdm : e.val / 4 / n * n + e.val / 4 % n = e.val / 4 := by
    have := Nat.div_add_mod (e.val / 4) n
    rw [Nat.mul_comm] at this
    exact this
  rw [hdm]
  omega

theorem segIdx_inj {m n r1 c1 dr1 dc1 r2 c2 dr2 dc2 : Nat}
    {hr1 : r1 < m} {hc1 : c1 < n} {hdr1 : dr1 < 2} {hdc1 : dc1 < 2}
    {hr2 : r2 < m} {hc2 : c2 < n} {hdr2 : dr2 < 2} {hdc2 : dc2 < 2}
    (h : segIdx m n r1 c1 dr1 dc1 hr1 hc1 hdr1 hdc1 = segIdx m n r2 c2 dr2 dc2 hr2 hc2 hdr2 hdc2) :
    r1 = r2 ∧ c1 = c2 ∧ dr1 = dr2 ∧ dc1 = dc2 := by
  have d1 := segIdx_decode m n r1 c1 dr1 dc1 hr1 hc1 hdr1 hdc1
  have d2 := segIdx_decode m n r2 c2 dr2 dc2 hr2 hc2 hdr2 hdc2
  have hv := congrArg Fin.val h
  rw [hv] at d1
  exact ⟨d1.1.symm.trans d2.1, d1.2.1.symm.trans d2.2.1,
         d1.2.2.1.symm.trans d2.2.2.1, d1.2.2.2.symm.trans d2.2.2.2⟩

/-! ### Canonical Wall Digraph `wallDigraph m n` (`L(K_{m,n})`) -/

/-- Source wall of diagonal segment `e`:
    at an Even corner `(r+dr, c+dc)` it goes `V → H`; at an Odd corner it goes `H → V`. -/
def wallSrc (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (e : Fin (4 * m * n)) : Fin (wallN m n + 1) :=
  let r := segR n e.val
  let c := segC n e.val
  let dr := segDR e.val
  let dc := segDC e.val
  have hdec := seg_reconstruct hn e
  if (r + dr + c + dc) % 2 = 0 then
    vWall m n hm hn r (c + dc) hdec.1 (by have := hdec.2.1; have := hdec.2.2.2.1; omega)
  else
    hWall m n hm hn (r + dr) c (by have := hdec.1; have := hdec.2.2.1; omega) hdec.2.1

/-- Target wall of diagonal segment `e`:
    at an Even corner `(r+dr, c+dc)` it goes `V → H`; at an Odd corner it goes `H → V`. -/
def wallDst (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (e : Fin (4 * m * n)) : Fin (wallN m n + 1) :=
  let r := segR n e.val
  let c := segC n e.val
  let dr := segDR e.val
  let dc := segDC e.val
  have hdec := seg_reconstruct hn e
  if (r + dr + c + dc) % 2 = 0 then
    hWall m n hm hn (r + dr) c (by have := hdec.1; have := hdec.2.2.1; omega) hdec.2.1
  else
    vWall m n hm hn r (c + dc) hdec.1 (by have := hdec.2.1; have := hdec.2.2.2.1; omega)

theorem wallSrc_segIdx (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (r c dr dc : Nat) (hr : r < m) (hc : c < n) (hdr : dr < 2) (hdc : dc < 2) :
    wallSrc m n hm hn (segIdx m n r c dr dc hr hc hdr hdc) =
    if (r + dr + c + dc) % 2 = 0 then
      vWall m n hm hn r (c + dc) hr (by omega)
    else
      hWall m n hm hn (r + dr) c (by omega) hc := by
  have hd := segIdx_decode m n r c dr dc hr hc hdr hdc
  dsimp only [wallSrc]
  simp only [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]

theorem wallDst_segIdx (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (r c dr dc : Nat) (hr : r < m) (hc : c < n) (hdr : dr < 2) (hdc : dc < 2) :
    wallDst m n hm hn (segIdx m n r c dr dc hr hc hdr hdc) =
    if (r + dr + c + dc) % 2 = 0 then
      hWall m n hm hn (r + dr) c (by omega) hc
    else
      vWall m n hm hn r (c + dc) hr (by omega) := by
  have hd := segIdx_decode m n r c dr dc hr hc hdr hdc
  dsimp only [wallDst]
  simp only [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]

/-- Whether wall `w` is an internal wall (degree 2) or a boundary wall (degree 1). -/
def wallIsDeg2 (m n : Nat) (w : Fin (wallN m n + 1)) : Bool :=
  if w.val < (m + 1) * n then
    let R := w.val / n
    decide (0 < R ∧ R < m)
  else if w.val = wallN m n then
    false
  else
    let t := w.val - (m + 1) * n + 1
    let C := t % (n + 1)
    decide (0 < C ∧ C < n)

/-- Incoming arc 0 at wall `w` (upper cell for H-wall, left cell for V-wall; unique arc on boundary). -/
def wallIn0 (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (w : Fin (wallN m n + 1)) : Fin (4 * m * n) :=
  if hw : w.val < (m + 1) * n then
    let R := w.val / n
    let c := w.val % n
    let dc := (R + c) % 2
    have hR : R ≤ m := by have := div_lt_of_lt_mul_right hw; omega
    have hc : c < n := Nat.mod_lt _ hn
    if hR0 : R = 0 then
      segIdx m n 0 c 0 dc hm hc (by omega) (Nat.mod_lt _ (by omega))
    else
      segIdx m n (R - 1) c 1 dc (by omega) hc (by omega) (Nat.mod_lt _ (by omega))
  else
    let t := if w.val = wallN m n then 0 else w.val - (m + 1) * n + 1
    let r := t / (n + 1)
    let C := t % (n + 1)
    let dr := 1 - (r + C) % 2
    have ht : t < m * (n + 1) := by
      have hws := wallN_succ m n hm hn
      have hlt := w.isLt
      dsimp only [t]
      split
      · exact Nat.mul_pos hm (by omega)
      · omega
    have hr : r < m := div_lt_of_lt_mul_right ht
    have hC : C ≤ n := by have := Nat.mod_lt t (by omega : 0 < n + 1); omega
    if hC0 : C = 0 then
      segIdx m n r 0 dr 0 hr hn (by omega) (by omega)
    else
      segIdx m n r (C - 1) dr 1 hr (by omega) (by omega) (by omega)

/-- Incoming arc 1 at wall `w` (lower cell for H-wall, right cell for V-wall; equals `wallIn0` on boundary). -/
def wallIn1 (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (w : Fin (wallN m n + 1)) : Fin (4 * m * n) :=
  if hw : w.val < (m + 1) * n then
    let R := w.val / n
    let c := w.val % n
    let dc := (R + c) % 2
    have hR : R ≤ m := by have := div_lt_of_lt_mul_right hw; omega
    have hc : c < n := Nat.mod_lt _ hn
    if hRm : R = m then
      segIdx m n (m - 1) c 1 dc (by omega) hc (by omega) (Nat.mod_lt _ (by omega))
    else
      segIdx m n R c 0 dc (by omega) hc (by omega) (Nat.mod_lt _ (by omega))
  else
    let t := if w.val = wallN m n then 0 else w.val - (m + 1) * n + 1
    let r := t / (n + 1)
    let C := t % (n + 1)
    let dr := 1 - (r + C) % 2
    have ht : t < m * (n + 1) := by
      have hws := wallN_succ m n hm hn
      have hlt := w.isLt
      dsimp only [t]
      split
      · exact Nat.mul_pos hm (by omega)
      · omega
    have hr : r < m := div_lt_of_lt_mul_right ht
    have hC : C ≤ n := by have := Nat.mod_lt t (by omega : 0 < n + 1); omega
    if hCn : C = n then
      segIdx m n r (n - 1) dr 1 hr (by omega) (by omega) (by omega)
    else
      segIdx m n r C dr 0 hr (by omega) (by omega) (by omega)

/-- Outgoing arc 0 at wall `w` (upper cell for H-wall, left cell for V-wall; unique arc on boundary). -/
def wallOut0 (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (w : Fin (wallN m n + 1)) : Fin (4 * m * n) :=
  if hw : w.val < (m + 1) * n then
    let R := w.val / n
    let c := w.val % n
    let dc := 1 - (R + c) % 2
    have hR : R ≤ m := by have := div_lt_of_lt_mul_right hw; omega
    have hc : c < n := Nat.mod_lt _ hn
    if hR0 : R = 0 then
      segIdx m n 0 c 0 dc hm hc (by omega) (by omega)
    else
      segIdx m n (R - 1) c 1 dc (by omega) hc (by omega) (by omega)
  else
    let t := if w.val = wallN m n then 0 else w.val - (m + 1) * n + 1
    let r := t / (n + 1)
    let C := t % (n + 1)
    let dr := (r + C) % 2
    have ht : t < m * (n + 1) := by
      have hws := wallN_succ m n hm hn
      have hlt := w.isLt
      dsimp only [t]
      split
      · exact Nat.mul_pos hm (by omega)
      · omega
    have hr : r < m := div_lt_of_lt_mul_right ht
    have hC : C ≤ n := by have := Nat.mod_lt t (by omega : 0 < n + 1); omega
    if hC0 : C = 0 then
      segIdx m n r 0 dr 0 hr hn (Nat.mod_lt _ (by omega)) (by omega)
    else
      segIdx m n r (C - 1) dr 1 hr (by omega) (Nat.mod_lt _ (by omega)) (by omega)

/-- Outgoing arc 1 at wall `w` (lower cell for H-wall, right cell for V-wall; equals `wallOut0` on boundary). -/
def wallOut1 (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (w : Fin (wallN m n + 1)) : Fin (4 * m * n) :=
  if hw : w.val < (m + 1) * n then
    let R := w.val / n
    let c := w.val % n
    let dc := 1 - (R + c) % 2
    have hR : R ≤ m := by have := div_lt_of_lt_mul_right hw; omega
    have hc : c < n := Nat.mod_lt _ hn
    if hRm : R = m then
      segIdx m n (m - 1) c 1 dc (by omega) hc (by omega) (by omega)
    else
      segIdx m n R c 0 dc (by omega) hc (by omega) (by omega)
  else
    let t := if w.val = wallN m n then 0 else w.val - (m + 1) * n + 1
    let r := t / (n + 1)
    let C := t % (n + 1)
    let dr := (r + C) % 2
    have ht : t < m * (n + 1) := by
      have hws := wallN_succ m n hm hn
      have hlt := w.isLt
      dsimp only [t]
      split
      · exact Nat.mul_pos hm (by omega)
      · omega
    have hr : r < m := div_lt_of_lt_mul_right ht
    have hC : C ≤ n := by have := Nat.mod_lt t (by omega : 0 < n + 1); omega
    if hCn : C = n then
      segIdx m n r (n - 1) dr 1 hr (by omega) (Nat.mod_lt _ (by omega)) (by omega)
    else
      segIdx m n r C dr 0 hr (by omega) (Nat.mod_lt _ (by omega)) (by omega)

/-! ### Decoding Lemmas for `wallDigraph m n` -/

theorem hWall_reconstruct (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (w : Fin (wallN m n + 1)) (hw : w.val < (m + 1) * n) :
    hWall m n hm hn (w.val / n) (w.val % n)
      (by have := div_lt_of_lt_mul_right hw; omega)
      (Nat.mod_lt _ hn) = w := by
  apply Fin.ext
  dsimp only [hWall]
  have := Nat.div_add_mod w.val n
  rw [Nat.mul_comm] at this
  exact this

theorem vWall_reconstruct (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (w : Fin (wallN m n + 1)) (hw : ¬(w.val < (m + 1) * n)) :
    let t := if w.val = wallN m n then 0 else w.val - (m + 1) * n + 1
    have ht : t < m * (n + 1) := by
      have hws := wallN_succ m n hm hn
      have _hlt := w.isLt
      dsimp only [t]
      split
      · exact Nat.mul_pos hm (by omega)
      · omega
    vWall m n hm hn (t / (n + 1)) (t % (n + 1))
      (div_lt_of_lt_mul_right ht)
      (by have := Nat.mod_lt t (by omega : 0 < n + 1); omega) = w := by
  intro t _ht
  apply Fin.ext
  unfold vWall
  by_cases hlast : w.val = wallN m n
  · have ht0 : t = 0 := by simp [t, hlast]
    have hrc : t / (n + 1) = 0 ∧ t % (n + 1) = 0 := by simp [ht0]
    simp [hrc, hlast]
  · have htpos : 1 ≤ t := by dsimp only [t]; simp [hlast]
    have hdm : t / (n + 1) * (n + 1) + t % (n + 1) = t := by
      have := Nat.div_add_mod t (n + 1)
      rw [Nat.mul_comm] at this
      exact this
    have hne0 : ¬(t / (n + 1) = 0 ∧ t % (n + 1) = 0) := by
      intro h; rw [h.1, h.2] at hdm; omega
    simp only [hne0, ↓reduceIte]
    rw [hdm]
    dsimp only [t]
    simp only [hlast, ↓reduceIte]
    omega

private theorem hWall_eq_of_eq (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {r1 c1 r2 c2 : Nat} {hr1 : r1 ≤ m} {hc1 : c1 < n} {hr2 : r2 ≤ m} {hc2 : c2 < n}
    (hr : r1 = r2) (hc : c1 = c2) :
    hWall m n hm hn r1 c1 hr1 hc1 = hWall m n hm hn r2 c2 hr2 hc2 := by
  apply Fin.ext; dsimp only [hWall]; rw [hr, hc]

private theorem vWall_eq_of_eq (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {r1 c1 r2 c2 : Nat} {hr1 : r1 < m} {hc1 : c1 ≤ n} {hr2 : r2 < m} {hc2 : c2 ≤ n}
    (hr : r1 = r2) (hc : c1 = c2) :
    vWall m n hm hn r1 c1 hr1 hc1 = vWall m n hm hn r2 c2 hr2 hc2 := by
  subst hr; subst hc; rfl

private theorem segIdx_eq_of_eq {m n r1 c1 dr1 dc1 r2 c2 dr2 dc2 : Nat}
    {hr1 : r1 < m} {hc1 : c1 < n} {hdr1 : dr1 < 2} {hdc1 : dc1 < 2}
    {hr2 : r2 < m} {hc2 : c2 < n} {hdr2 : dr2 < 2} {hdc2 : dc2 < 2}
    (hr : r1 = r2) (hc : c1 = c2) (hdr : dr1 = dr2) (hdc : dc1 = dc2) :
    segIdx m n r1 c1 dr1 dc1 hr1 hc1 hdr1 hdc1 = segIdx m n r2 c2 dr2 dc2 hr2 hc2 hdr2 hdc2 := by
  apply Fin.ext; dsimp only [segIdx]; rw [hr, hc, hdr, hdc]

private theorem vWall_t_eq (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (r C : Nat) (hr : r < m) (hC : C ≤ n) :
    let w := vWall m n hm hn r C hr hC
    (if w.val = wallN m n then 0 else w.val - (m + 1) * n + 1) = r * (n + 1) + C := by
  dsimp only [vWall]
  by_cases h0 : r = 0 ∧ C = 0
  · simp [h0]
  · have hpos : 1 ≤ r * (n + 1) + C := by
      by_cases hr0 : r = 0
      · have : C ≠ 0 := fun hc => h0 ⟨hr0, hc⟩; omega
      · have : 1 * (n + 1) ≤ r * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega); omega
    have hlt : r * (n + 1) + C < m * (n + 1) := by
      have ha : (r + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) hr
      have hb : (r + 1) * (n + 1) = r * (n + 1) + (n + 1) := Nat.add_one_mul r (n + 1)
      omega
    have hws := wallN_succ m n hm hn
    have hne_last : (m + 1) * n + (r * (n + 1) + C - 1) ≠ wallN m n := by omega
    simp only [h0, ↓reduceIte, hne_last]
    omega

/-- The canonical `(1, 2)`-balanced simple loopless wall digraph `L(K_{m,n})`. -/
def wallDigraph (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Deg12Digraph (wallN m n) (4 * m * n) where
  src := wallSrc m n hm hn
  dst := wallDst m n hm hn
  isDeg2 := wallIsDeg2 m n
  in0 := wallIn0 m n hm hn
  in1 := wallIn1 m n hm hn
  out0 := wallOut0 m n hm hn
  out1 := wallOut1 m n hm hn
  loopless := by
    intro e
    dsimp only [wallSrc, wallDst]
    split
    · exact Ne.symm (hWall_ne_vWall m n hm hn _ _ _ _ _ _ _ _)
    · exact hWall_ne_vWall m n hm hn _ _ _ _ _ _ _ _
  simple := by
    intro e1 e2 hsrc hdst
    have d1 := seg_reconstruct hn e1
    have d2 := seg_reconstruct hn e2
    dsimp only [wallSrc, wallDst] at hsrc hdst
    by_cases p1 : (segR n e1.val + segDR e1.val + segC n e1.val + segDC e1.val) % 2 = 0
    · by_cases p2 : (segR n e2.val + segDR e2.val + segC n e2.val + segDC e2.val) % 2 = 0
      · simp only [p1, p2, ↓reduceIte] at hsrc hdst
        have hv := vWall_inj m n hm hn hsrc
        have hh := hWall_inj m n hm hn hdst
        rw [← d1.2.2.2.2, ← d2.2.2.2.2]
        exact segIdx_eq_of_eq hv.1 hh.2 (by omega) (by omega)
      · simp only [p1, p2, ↓reduceIte] at hsrc
        exact False.elim (hWall_ne_vWall m n hm hn _ _ _ _ _ _ _ _ hsrc.symm)
    · by_cases p2 : (segR n e2.val + segDR e2.val + segC n e2.val + segDC e2.val) % 2 = 0
      · simp only [p1, p2, ↓reduceIte] at hsrc
        exact False.elim (hWall_ne_vWall m n hm hn _ _ _ _ _ _ _ _ hsrc)
      · simp only [p1, p2, ↓reduceIte] at hsrc hdst
        have hh := hWall_inj m n hm hn hsrc
        have hv := vWall_inj m n hm hn hdst
        rw [← d1.2.2.2.2, ← d2.2.2.2.2]
        exact segIdx_eq_of_eq hv.1 hh.2 (by omega) (by omega)
  root_deg1 := by
    unfold wallIsDeg2
    have hlt : ¬(wallN m n < (m + 1) * n) := by
      have hws := wallN_succ m n hm hn
      have hpos : 1 ≤ m * (n + 1) := Nat.mul_pos hm (by omega)
      omega
    simp [Fin.val_last, hlt]
  dst_in0 := by
    intro w
    dsimp only [wallIn0]
    by_cases hw : w.val < (m + 1) * n
    · rw [dite_eq_left hw]
      have h1 := hWall_reconstruct m n hm hn w hw
      by_cases hR0 : w.val / n = 0
      · rw [dite_eq_left hR0, wallDst_segIdx]
        have hev : (0 + 0 + w.val % n + (w.val / n + w.val % n) % 2) % 2 = 0 := by rw [hR0]; omega
        rw [ite_eq_left hev]
        exact (hWall_eq_of_eq m n hm hn (by rw [hR0]) rfl).trans h1
      · rw [dite_eq_right hR0, wallDst_segIdx]
        have hge1 : 1 ≤ w.val / n := Nat.pos_of_ne_zero hR0
        have hev : (w.val / n - 1 + 1 + w.val % n + (w.val / n + w.val % n) % 2) % 2 = 0 := by omega
        rw [ite_eq_left hev]
        exact (hWall_eq_of_eq m n hm hn (by omega) rfl).trans h1
    · rw [dite_eq_right hw]
      have h1 := vWall_reconstruct m n hm hn w hw
      dsimp only at h1
      let t := if w.val = wallN m n then 0 else w.val - (m + 1) * n + 1
      by_cases hC0 : t % (n + 1) = 0
      · change wallDst m n hm hn (if h : t % (n + 1) = 0 then _ else _) = w
        rw [dite_eq_left hC0, wallDst_segIdx]
        have hodd : ¬((t / (n + 1) + (1 - (t / (n + 1) + t % (n + 1)) % 2) + 0 + 0) % 2 = 0) := by
          rw [hC0]; omega
        rw [ite_eq_right hodd]
        exact (vWall_eq_of_eq m n hm hn rfl (by exact hC0.symm)).trans h1
      · change wallDst m n hm hn (if h : t % (n + 1) = 0 then _ else _) = w
        rw [dite_eq_right hC0, wallDst_segIdx]
        have hge1 : 1 ≤ t % (n + 1) := Nat.pos_of_ne_zero hC0
        have hodd : ¬((t / (n + 1) + (1 - (t / (n + 1) + t % (n + 1)) % 2) + (t % (n + 1) - 1) + 1) % 2 = 0) := by omega
        rw [ite_eq_right hodd]
        exact (vWall_eq_of_eq m n hm hn rfl (Nat.sub_add_cancel hge1)).trans h1
  dst_in1 := by
    intro w
    dsimp only [wallIn1]
    by_cases hw : w.val < (m + 1) * n
    · rw [dite_eq_left hw]
      have h1 := hWall_reconstruct m n hm hn w hw
      by_cases hRm : w.val / n = m
      · rw [dite_eq_left hRm, wallDst_segIdx]
        have hev : (m - 1 + 1 + w.val % n + (w.val / n + w.val % n) % 2) % 2 = 0 := by omega
        rw [ite_eq_left hev]
        exact (hWall_eq_of_eq m n hm hn (by omega) rfl).trans h1
      · rw [dite_eq_right hRm, wallDst_segIdx]
        have hev : (w.val / n + 0 + w.val % n + (w.val / n + w.val % n) % 2) % 2 = 0 := by omega
        rw [ite_eq_left hev]
        exact (hWall_eq_of_eq m n hm hn (by omega) rfl).trans h1
    · rw [dite_eq_right hw]
      have h1 := vWall_reconstruct m n hm hn w hw
      dsimp only at h1
      let t := if w.val = wallN m n then 0 else w.val - (m + 1) * n + 1
      by_cases hCn : t % (n + 1) = n
      · change wallDst m n hm hn (if h : t % (n + 1) = n then _ else _) = w
        rw [dite_eq_left hCn, wallDst_segIdx]
        have hodd : ¬((t / (n + 1) + (1 - (t / (n + 1) + t % (n + 1)) % 2) + (n - 1) + 1) % 2 = 0) := by omega
        rw [ite_eq_right hodd]
        exact (vWall_eq_of_eq m n hm hn rfl (by rw [hCn]; omega)).trans h1
      · change wallDst m n hm hn (if h : t % (n + 1) = n then _ else _) = w
        rw [dite_eq_right hCn, wallDst_segIdx]
        have hodd : ¬((t / (n + 1) + (1 - (t / (n + 1) + t % (n + 1)) % 2) + t % (n + 1) + 0) % 2 = 0) := by omega
        rw [ite_eq_right hodd]
        exact (vWall_eq_of_eq m n hm hn rfl (by omega)).trans h1
  src_out0 := by
    intro w
    dsimp only [wallOut0]
    by_cases hw : w.val < (m + 1) * n
    · rw [dite_eq_left hw]
      have h1 := hWall_reconstruct m n hm hn w hw
      by_cases hR0 : w.val / n = 0
      · rw [dite_eq_left hR0, wallSrc_segIdx]
        have hodd : ¬((0 + 0 + w.val % n + (1 - (w.val / n + w.val % n) % 2)) % 2 = 0) := by
          rw [hR0]; omega
        rw [ite_eq_right hodd]
        exact (hWall_eq_of_eq m n hm hn (by rw [hR0]) rfl).trans h1
      · rw [dite_eq_right hR0, wallSrc_segIdx]
        have hge1 : 1 ≤ w.val / n := Nat.pos_of_ne_zero hR0
        have hodd : ¬((w.val / n - 1 + 1 + w.val % n + (1 - (w.val / n + w.val % n) % 2)) % 2 = 0) := by omega
        rw [ite_eq_right hodd]
        exact (hWall_eq_of_eq m n hm hn (by omega) rfl).trans h1
    · rw [dite_eq_right hw]
      have h1 := vWall_reconstruct m n hm hn w hw
      dsimp only at h1
      let t := if w.val = wallN m n then 0 else w.val - (m + 1) * n + 1
      by_cases hC0 : t % (n + 1) = 0
      · change wallSrc m n hm hn (if h : t % (n + 1) = 0 then _ else _) = w
        rw [dite_eq_left hC0, wallSrc_segIdx]
        have hev : (t / (n + 1) + (t / (n + 1) + t % (n + 1)) % 2 + 0 + 0) % 2 = 0 := by
          rw [hC0]; omega
        rw [ite_eq_left hev]
        exact (vWall_eq_of_eq m n hm hn rfl (by exact hC0.symm)).trans h1
      · change wallSrc m n hm hn (if h : t % (n + 1) = 0 then _ else _) = w
        rw [dite_eq_right hC0, wallSrc_segIdx]
        have hge1 : 1 ≤ t % (n + 1) := Nat.pos_of_ne_zero hC0
        have hev : (t / (n + 1) + (t / (n + 1) + t % (n + 1)) % 2 + (t % (n + 1) - 1) + 1) % 2 = 0 := by omega
        rw [ite_eq_left hev]
        exact (vWall_eq_of_eq m n hm hn rfl (Nat.sub_add_cancel hge1)).trans h1
  src_out1 := by
    intro w
    dsimp only [wallOut1]
    by_cases hw : w.val < (m + 1) * n
    · rw [dite_eq_left hw]
      have h1 := hWall_reconstruct m n hm hn w hw
      by_cases hRm : w.val / n = m
      · rw [dite_eq_left hRm, wallSrc_segIdx]
        have hodd : ¬((m - 1 + 1 + w.val % n + (1 - (w.val / n + w.val % n) % 2)) % 2 = 0) := by omega
        rw [ite_eq_right hodd]
        exact (hWall_eq_of_eq m n hm hn (by omega) rfl).trans h1
      · rw [dite_eq_right hRm, wallSrc_segIdx]
        have hodd : ¬((w.val / n + 0 + w.val % n + (1 - (w.val / n + w.val % n) % 2)) % 2 = 0) := by omega
        rw [ite_eq_right hodd]
        exact (hWall_eq_of_eq m n hm hn (by omega) rfl).trans h1
    · rw [dite_eq_right hw]
      have h1 := vWall_reconstruct m n hm hn w hw
      dsimp only at h1
      let t := if w.val = wallN m n then 0 else w.val - (m + 1) * n + 1
      by_cases hCn : t % (n + 1) = n
      · change wallSrc m n hm hn (if h : t % (n + 1) = n then _ else _) = w
        rw [dite_eq_left hCn, wallSrc_segIdx]
        have hev : (t / (n + 1) + (t / (n + 1) + t % (n + 1)) % 2 + (n - 1) + 1) % 2 = 0 := by omega
        rw [ite_eq_left hev]
        exact (vWall_eq_of_eq m n hm hn rfl (by rw [hCn]; omega)).trans h1
      · change wallSrc m n hm hn (if h : t % (n + 1) = n then _ else _) = w
        rw [dite_eq_right hCn, wallSrc_segIdx]
        have hev : (t / (n + 1) + (t / (n + 1) + t % (n + 1)) % 2 + t % (n + 1) + 0) % 2 = 0 := by omega
        rw [ite_eq_left hev]
        exact (vWall_eq_of_eq m n hm hn rfl (by omega)).trans h1
  in_deg1_eq := by
    intro w hdeg1
    dsimp only [wallIsDeg2] at hdeg1
    dsimp only [wallIn0, wallIn1]
    by_cases hw : w.val < (m + 1) * n
    · rw [ite_eq_left hw] at hdeg1
      rw [dite_eq_left hw, dite_eq_left hw]
      have hR : w.val / n ≤ m := by have := div_lt_of_lt_mul_right hw; omega
      have hR0_le : 0 ≤ w.val / n := Nat.zero_le _
      have hnot : ¬(0 < w.val / n ∧ w.val / n < m) := of_decide_eq_false hdeg1
      have hbd : w.val / n = 0 ∨ w.val / n = m := by omega
      rcases hbd with h0 | hm_eq
      · have hnem : w.val / n ≠ m := by omega
        rw [dite_eq_right hnem, dite_eq_left h0]
        exact segIdx_eq_of_eq h0 rfl rfl rfl
      · have hne0 : w.val / n ≠ 0 := by omega
        rw [dite_eq_left hm_eq, dite_eq_right hne0]
        exact segIdx_eq_of_eq (by rw [hm_eq]) rfl rfl rfl
    · rw [ite_eq_right hw] at hdeg1
      rw [dite_eq_right hw, dite_eq_right hw]
      by_cases hlast : w.val = wallN m n
      · simp only [hlast, ↓reduceIte, Nat.zero_div, Nat.zero_mod]
        have h0n : (0 : Nat) ≠ n := by omega
        rw [dite_eq_right h0n, dite_eq_left trivial]
      · rw [ite_eq_right hlast] at hdeg1
        simp only [hlast, ↓reduceIte]
        let t := w.val - (m + 1) * n + 1
        have hC : t % (n + 1) ≤ n := by have := Nat.mod_lt t (by omega : 0 < n + 1); omega
        have hC0_le : 0 ≤ t % (n + 1) := Nat.zero_le _
        have hnot : ¬(0 < t % (n + 1) ∧ t % (n + 1) < n) := of_decide_eq_false hdeg1
        have hbd : t % (n + 1) = 0 ∨ t % (n + 1) = n := by omega
        change (if h : t % (n + 1) = n then _ else _) = (if h : t % (n + 1) = 0 then _ else _)
        rcases hbd with h0 | hn_eq
        · have hnen : t % (n + 1) ≠ n := by omega
          rw [dite_eq_right hnen, dite_eq_left h0]
          exact segIdx_eq_of_eq rfl h0 rfl rfl
        · have hne0 : t % (n + 1) ≠ 0 := by omega
          rw [dite_eq_left hn_eq, dite_eq_right hne0]
          exact segIdx_eq_of_eq rfl (by rw [hn_eq]) rfl rfl
  out_deg1_eq := by
    intro w hdeg1
    dsimp only [wallIsDeg2] at hdeg1
    dsimp only [wallOut0, wallOut1]
    by_cases hw : w.val < (m + 1) * n
    · rw [ite_eq_left hw] at hdeg1
      rw [dite_eq_left hw, dite_eq_left hw]
      have hR : w.val / n ≤ m := by have := div_lt_of_lt_mul_right hw; omega
      have hR0_le : 0 ≤ w.val / n := Nat.zero_le _
      have hnot : ¬(0 < w.val / n ∧ w.val / n < m) := of_decide_eq_false hdeg1
      have hbd : w.val / n = 0 ∨ w.val / n = m := by omega
      rcases hbd with h0 | hm_eq
      · have hnem : w.val / n ≠ m := by omega
        rw [dite_eq_right hnem, dite_eq_left h0]
        exact segIdx_eq_of_eq h0 rfl rfl rfl
      · have hne0 : w.val / n ≠ 0 := by omega
        rw [dite_eq_left hm_eq, dite_eq_right hne0]
        exact segIdx_eq_of_eq (by rw [hm_eq]) rfl rfl rfl
    · rw [ite_eq_right hw] at hdeg1
      rw [dite_eq_right hw, dite_eq_right hw]
      by_cases hlast : w.val = wallN m n
      · simp only [hlast, ↓reduceIte, Nat.zero_div, Nat.zero_mod]
        have h0n : (0 : Nat) ≠ n := by omega
        rw [dite_eq_right h0n, dite_eq_left trivial]
      · rw [ite_eq_right hlast] at hdeg1
        simp only [hlast, ↓reduceIte]
        let t := w.val - (m + 1) * n + 1
        have hC : t % (n + 1) ≤ n := by have := Nat.mod_lt t (by omega : 0 < n + 1); omega
        have hC0_le : 0 ≤ t % (n + 1) := Nat.zero_le _
        have hnot : ¬(0 < t % (n + 1) ∧ t % (n + 1) < n) := of_decide_eq_false hdeg1
        have hbd : t % (n + 1) = 0 ∨ t % (n + 1) = n := by omega
        change (if h : t % (n + 1) = n then _ else _) = (if h : t % (n + 1) = 0 then _ else _)
        rcases hbd with h0 | hn_eq
        · have hnen : t % (n + 1) ≠ n := by omega
          rw [dite_eq_right hnen, dite_eq_left h0]
          exact segIdx_eq_of_eq rfl h0 rfl rfl
        · have hne0 : t % (n + 1) ≠ 0 := by omega
          rw [dite_eq_left hn_eq, dite_eq_right hne0]
          exact segIdx_eq_of_eq rfl (by rw [hn_eq]) rfl rfl
  in_deg2_ne := by
    intro w hdeg2 heq
    dsimp only [wallIsDeg2] at hdeg2
    dsimp only [wallIn0, wallIn1] at heq
    by_cases hw : w.val < (m + 1) * n
    · simp only [hw, ↓reduceIte, ↓reduceDIte] at hdeg2 heq
      have hR := of_decide_eq_true hdeg2
      have hne0 : w.val / n ≠ 0 := by omega
      have hnem : w.val / n ≠ m := by omega
      simp only [hne0, hnem, ↓reduceDIte] at heq
      have hinj := segIdx_inj heq
      omega
    · simp only [hw, ↓reduceIte, ↓reduceDIte] at hdeg2 heq
      by_cases hlast : w.val = wallN m n
      · simp [hlast] at hdeg2
      · simp only [hlast, ↓reduceIte] at hdeg2 heq
        have hC := of_decide_eq_true hdeg2
        have hne0 : (w.val - (m + 1) * n + 1) % (n + 1) ≠ 0 := by omega
        have hnen : (w.val - (m + 1) * n + 1) % (n + 1) ≠ n := by omega
        simp only [hne0, hnen, ↓reduceDIte] at heq
        have hinj := segIdx_inj heq
        omega
  out_deg2_ne := by
    intro w hdeg2 heq
    dsimp only [wallIsDeg2] at hdeg2
    dsimp only [wallOut0, wallOut1] at heq
    by_cases hw : w.val < (m + 1) * n
    · simp only [hw, ↓reduceIte, ↓reduceDIte] at hdeg2 heq
      have hR := of_decide_eq_true hdeg2
      have hne0 : w.val / n ≠ 0 := by omega
      have hnem : w.val / n ≠ m := by omega
      simp only [hne0, hnem, ↓reduceDIte] at heq
      have hinj := segIdx_inj heq
      omega
    · simp only [hw, ↓reduceIte, ↓reduceDIte] at hdeg2 heq
      by_cases hlast : w.val = wallN m n
      · simp [hlast] at hdeg2
      · simp only [hlast, ↓reduceIte] at hdeg2 heq
        have hC := of_decide_eq_true hdeg2
        have hne0 : (w.val - (m + 1) * n + 1) % (n + 1) ≠ 0 := by omega
        have hnen : (w.val - (m + 1) * n + 1) % (n + 1) ≠ n := by omega
        simp only [hne0, hnen, ↓reduceDIte] at heq
        have hinj := segIdx_inj heq
        omega
  dst_cases := by
    intro e
    have hdec := seg_reconstruct hn e
    let r := segR n e.val
    let c := segC n e.val
    let dr := segDR e.val
    let dc := segDC e.val
    have hr : r < m := hdec.1
    have hc : c < n := hdec.2.1
    have hdr : dr < 2 := hdec.2.2.1
    have hdc : dc < 2 := hdec.2.2.2.1
    have hdst : wallDst m n hm hn e =
        if (r + dr + c + dc) % 2 = 0 then hWall m n hm hn (r + dr) c (by omega) hc
        else vWall m n hm hn r (c + dc) hr (by omega) := rfl
    rw [hdst]
    by_cases hp : (r + dr + c + dc) % 2 = 0
    · simp only [hp, ↓reduceIte]
      dsimp only [wallIn0, wallIn1]
      have hwlt := hWall_lt m n hm hn (r + dr) c (by omega) hc
      simp only [hwlt, ↓reduceDIte]
      have hdiv : (hWall m n hm hn (r + dr) c (by omega) hc).val / n = r + dr :=
        div_mul_add_right (r + dr) c n hn hc
      have hmod : (hWall m n hm hn (r + dr) c (by omega) hc).val % n = c :=
        mod_mul_add_right (r + dr) c n hc
      by_cases hdr0 : dr = 0
      · right
        have hnem : r + dr ≠ m := by omega
        simp only [hdiv, hmod, hnem, ↓reduceDIte]
        exact hdec.2.2.2.2.symm.trans (segIdx_eq_of_eq (by omega) rfl (by omega) (by omega))
      · left
        have hne0 : r + dr ≠ 0 := by omega
        simp only [hdiv, hmod, hne0, ↓reduceDIte]
        exact hdec.2.2.2.2.symm.trans (segIdx_eq_of_eq (by omega) rfl (by omega) (by omega))
    · simp only [hp, ↓reduceIte]
      dsimp only [wallIn0, wallIn1]
      have hwge := vWall_ge m n hm hn r (c + dc) hr (by omega)
      have hnlt : ¬((vWall m n hm hn r (c + dc) hr (by omega)).val < (m + 1) * n) := by omega
      simp only [hnlt, ↓reduceDIte]
      have ht_eq := vWall_t_eq m n hm hn r (c + dc) hr (by omega)
      dsimp only at ht_eq
      have hdiv : (if (vWall m n hm hn r (c + dc) hr (by omega)).val = wallN m n then 0
                   else (vWall m n hm hn r (c + dc) hr (by omega)).val - (m + 1) * n + 1) / (n + 1) = r := by
        rw [ht_eq]; exact div_mul_add_right r (c + dc) (n + 1) (by omega) (by omega)
      have hmod : (if (vWall m n hm hn r (c + dc) hr (by omega)).val = wallN m n then 0
                   else (vWall m n hm hn r (c + dc) hr (by omega)).val - (m + 1) * n + 1) % (n + 1) = c + dc := by
        rw [ht_eq]; exact mod_mul_add_right r (c + dc) (n + 1) (by omega)
      by_cases hdc0 : dc = 0
      · right
        have hnen : c + dc ≠ n := by omega
        simp only [hdiv, hmod, hnen, ↓reduceDIte]
        exact hdec.2.2.2.2.symm.trans (segIdx_eq_of_eq rfl (by omega) (by omega) (by omega))
      · left
        have hne0 : c + dc ≠ 0 := by omega
        simp only [hdiv, hmod, hne0, ↓reduceDIte]
        exact hdec.2.2.2.2.symm.trans (segIdx_eq_of_eq rfl (by omega) (by omega) (by omega))
  src_cases := by
    intro e
    have hdec := seg_reconstruct hn e
    let r := segR n e.val
    let c := segC n e.val
    let dr := segDR e.val
    let dc := segDC e.val
    have hr : r < m := hdec.1
    have hc : c < n := hdec.2.1
    have hdr : dr < 2 := hdec.2.2.1
    have hdc : dc < 2 := hdec.2.2.2.1
    have hsrc : wallSrc m n hm hn e =
        if (r + dr + c + dc) % 2 = 0 then vWall m n hm hn r (c + dc) hr (by omega)
        else hWall m n hm hn (r + dr) c (by omega) hc := rfl
    rw [hsrc]
    by_cases hp : (r + dr + c + dc) % 2 = 0
    · simp only [hp, ↓reduceIte]
      dsimp only [wallOut0, wallOut1]
      have hwge := vWall_ge m n hm hn r (c + dc) hr (by omega)
      have hnlt : ¬((vWall m n hm hn r (c + dc) hr (by omega)).val < (m + 1) * n) := by omega
      simp only [hnlt, ↓reduceDIte]
      have ht_eq := vWall_t_eq m n hm hn r (c + dc) hr (by omega)
      dsimp only at ht_eq
      have hdiv : (if (vWall m n hm hn r (c + dc) hr (by omega)).val = wallN m n then 0
                   else (vWall m n hm hn r (c + dc) hr (by omega)).val - (m + 1) * n + 1) / (n + 1) = r := by
        rw [ht_eq]; exact div_mul_add_right r (c + dc) (n + 1) (by omega) (by omega)
      have hmod : (if (vWall m n hm hn r (c + dc) hr (by omega)).val = wallN m n then 0
                   else (vWall m n hm hn r (c + dc) hr (by omega)).val - (m + 1) * n + 1) % (n + 1) = c + dc := by
        rw [ht_eq]; exact mod_mul_add_right r (c + dc) (n + 1) (by omega)
      by_cases hdc0 : dc = 0
      · right
        have hnen : c + dc ≠ n := by omega
        simp only [hdiv, hmod, hnen, ↓reduceDIte]
        exact hdec.2.2.2.2.symm.trans (segIdx_eq_of_eq rfl (by omega) (by omega) (by omega))
      · left
        have hne0 : c + dc ≠ 0 := by omega
        simp only [hdiv, hmod, hne0, ↓reduceDIte]
        exact hdec.2.2.2.2.symm.trans (segIdx_eq_of_eq rfl (by omega) (by omega) (by omega))
    · simp only [hp, ↓reduceIte]
      dsimp only [wallOut0, wallOut1]
      have hwlt := hWall_lt m n hm hn (r + dr) c (by omega) hc
      simp only [hwlt, ↓reduceDIte]
      have hdiv : (hWall m n hm hn (r + dr) c (by omega) hc).val / n = r + dr :=
        div_mul_add_right (r + dr) c n hn hc
      have hmod : (hWall m n hm hn (r + dr) c (by omega) hc).val % n = c :=
        mod_mul_add_right (r + dr) c n hc
      by_cases hdr0 : dr = 0
      · right
        have hnem : r + dr ≠ m := by omega
        simp only [hdiv, hmod, hnem, ↓reduceDIte]
        exact hdec.2.2.2.2.symm.trans (segIdx_eq_of_eq (by omega) rfl (by omega) (by omega))
      · left
        have hne0 : r + dr ≠ 0 := by omega
        simp only [hdiv, hmod, hne0, ↓reduceDIte]
        exact hdec.2.2.2.2.symm.trans (segIdx_eq_of_eq (by omega) rfl (by omega) (by omega))

theorem wallDigraph_rootArc (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (wallDigraph m n hm hn).rootArc = ⟨0, mul4_pos hm hn⟩ := by
  apply Fin.ext
  dsimp only [Deg12Digraph.rootArc, wallDigraph, wallOut0]
  have hlt : ¬(wallN m n < (m + 1) * n) := by
    have hws := wallN_succ m n hm hn
    have hpos : 1 ≤ m * (n + 1) := Nat.mul_pos hm (by omega)
    omega
  simp [Fin.val_last, hlt, segIdx]

/-! ### Direct Geometric Definition of OEIS A400778: `MirrorConfig`, `mirrorNextSeg`, and `T m n` -/

/-- A mirror configuration on an `m × n` grid assigns a mirror (`true` = mirror present,
    `false` = open / no mirror) to each of the `(m - 1) * n + m * (n - 1)` internal walls. -/
abbrev MirrorConfig (m n : Nat) := Fin (internalWallCount m n) → Bool

/-- Query whether internal horizontal wall `H(R, c)` (`1 ≤ R < m`, `0 ≤ c < n`) has a mirror. -/
def hasHMirror {m n : Nat} (mc : MirrorConfig m n) (R c : Nat) (hR : 0 < R ∧ R < m) (hc : c < n) : Bool :=
  mc ⟨(R - 1) * n + c, by
    unfold internalWallCount
    have h1 : (R - 1) * n + c < (m - 1) * n := by
      have ha : R * n ≤ (m - 1) * n := Nat.mul_le_mul_right n (by omega)
      have hb : (R - 1) * n + n = R * n := sub1_mul_add (by omega)
      omega
    omega⟩

/-- Query whether internal vertical wall `V(r, C)` (`0 ≤ r < m`, `1 ≤ C < n`) has a mirror. -/
def hasVMirror {m n : Nat} (mc : MirrorConfig m n) (r C : Nat) (hr : r < m) (hC : 0 < C ∧ C < n) : Bool :=
  mc ⟨(m - 1) * n + (r * (n - 1) + (C - 1)), by
    unfold internalWallCount
    have h1 : r * (n - 1) + (C - 1) < m * (n - 1) := by
      have ha : (r + 1) * (n - 1) ≤ m * (n - 1) := Nat.mul_le_mul_right (n - 1) hr
      have hb : (r + 1) * (n - 1) = r * (n - 1) + (n - 1) := Nat.add_one_mul r (n - 1)
      omega
    omega⟩

/-- Physical 45° mirror-curve transition on the `4 * m * n` diagonal segments. -/
def mirrorNextSeg (m n : Nat) (_hm : 1 ≤ m) (hn : 1 ≤ n) (mc : MirrorConfig m n)
    (e : Fin (4 * m * n)) : Fin (4 * m * n) :=
  let hdec := seg_reconstruct hn e
  let r := segR n e.val
  let c := segC n e.val
  let dr := segDR e.val
  let dc := segDC e.val
  if (r + dr + c + dc) % 2 = 0 then
    let R := r + dr
    let dc' := 1 - dc
    if hInt : 0 < R ∧ R < m then
      if hasHMirror mc R c hInt hdec.2.1 then
        segIdx m n r c dr dc' hdec.1 hdec.2.1 hdec.2.2.1 (by have := hdec.2.2.2.1; omega)
      else
        if hdr0 : dr = 0 then
          segIdx m n (r - 1) c 1 dc' (by have := hdec.1; omega) hdec.2.1 (by omega) (by have := hdec.2.2.2.1; omega)
        else
          segIdx m n (r + 1) c 0 dc' (by have := hdec.2.2.1; omega) hdec.2.1 (by omega) (by have := hdec.2.2.2.1; omega)
    else
      segIdx m n r c dr dc' hdec.1 hdec.2.1 hdec.2.2.1 (by have := hdec.2.2.2.1; omega)
  else
    let C := c + dc
    let dr' := 1 - dr
    if hInt : 0 < C ∧ C < n then
      if hasVMirror mc r C hdec.1 hInt then
        segIdx m n r c dr' dc hdec.1 hdec.2.1 (by have := hdec.2.2.1; omega) hdec.2.2.2.1
      else
        if hdc0 : dc = 0 then
          segIdx m n r (c - 1) dr' 1 hdec.1 (by have := hdec.2.1; omega) (by have := hdec.2.2.1; omega) (by omega)
        else
          segIdx m n r (c + 1) dr' 0 hdec.1 (by have := hdec.2.2.2.1; omega) (by have := hdec.2.2.1; omega) (by omega)
    else
      segIdx m n r c dr' dc hdec.1 hdec.2.1 (by have := hdec.2.2.1; omega) hdec.2.2.2.1

/-- Iterate `mirrorNextSeg` `k` times starting from segment `e`. -/
def iterMirrorSeg (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (mc : MirrorConfig m n) :
    Nat → Fin (4 * m * n) → Fin (4 * m * n)
  | 0, e => e
  | k + 1, e => iterMirrorSeg m n hm hn mc k (mirrorNextSeg m n hm hn mc e)

/-- A mirror configuration forms a **single closed loop** iff iterating `mirrorNextSeg` from
    segment `0` visits all `4 * m * n` diagonal segments. -/
def isSingleLoop (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (mc : MirrorConfig m n) : Bool :=
  let e0 : Fin (4 * m * n) := ⟨0, mul4_pos hm hn⟩
  let visited := (finList (4 * m * n)).map (fun t => iterMirrorSeg m n hm hn mc t.val e0)
  (finList (4 * m * n)).all (fun e => visited.contains e)

/-- **OEIS A400778**: `T m n` is the number of mirror configurations on an `m × n` grid of dots
    yielding a single closed mirror curve (for `m, n ≥ 1`; returns `0` if `m = 0` or `n = 0`). -/
def T (m n : Nat) : Nat :=
  if h : 1 ≤ m ∧ 1 ≤ n then
    ((Deg12Digraph.allBoolFuns (internalWallCount m n)).filter (isSingleLoop m n h.1 h.2)).length
  else
    0

/-! ### Bijection Between `MirrorConfig m n` and Canonical Configurations of `wallDigraph m n` -/

/-- Convert a `MirrorConfig m n` to a canonical transition configuration of `wallDigraph m n`. -/
def cfgOfMirror (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (mc : MirrorConfig m n) :
    Fin (wallN m n + 1) → Bool := fun w =>
  if hw : w.val < (m + 1) * n then
    let R := w.val / n
    let c := w.val % n
    if hInt : 0 < R ∧ R < m then
      !(hasHMirror mc R c hInt (Nat.mod_lt _ hn))
    else
      false
  else if hlast : w.val = wallN m n then
    false
  else
    let t := w.val - (m + 1) * n + 1
    let r := t / (n + 1)
    let C := t % (n + 1)
    have ht : t < m * (n + 1) := by
      have hws := wallN_succ m n hm hn
      have hlt := w.isLt
      omega
    if hInt : 0 < C ∧ C < n then
      !(hasVMirror mc r C (div_lt_of_lt_mul_right ht) hInt)
    else
      false

/-- Inverse map from canonical configurations of `wallDigraph m n` back to `MirrorConfig m n`. -/
def mirrorOfCfg (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (cfg : Fin (wallN m n + 1) → Bool) :
    MirrorConfig m n := fun idx =>
  if h : idx.val < (m - 1) * n then
    let R := idx.val / n + 1
    let c := idx.val % n
    have hR : R ≤ m := by have := div_lt_of_lt_mul_right h; omega
    !(cfg (hWall m n hm hn R c hR (Nat.mod_lt _ hn)))
  else
    let j := idx.val - (m - 1) * n
    have hj : j < m * (n - 1) := by have := idx.isLt; unfold internalWallCount at this; omega
    have hn2 : 0 < n - 1 := by
      by_cases h1 : n = 1
      · simp [h1] at hj
      · omega
    let r := j / (n - 1)
    let C := j % (n - 1) + 1
    have hr : r < m := div_lt_of_lt_mul_right hj
    have hC : C ≤ n := by have := Nat.mod_lt j hn2; omega
    !(cfg (vWall m n hm hn r C hr hC))

theorem cfgOfMirror_canonical (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (mc : MirrorConfig m n) :
    (wallDigraph m n hm hn).isCanonicalCfg (cfgOfMirror m n hm hn mc) = true := by
  simp only [Deg12Digraph.isCanonicalCfg, List.all_eq_true, decide_eq_true_eq]
  intro w _ hdeg1
  dsimp only [wallDigraph, wallIsDeg2] at hdeg1
  dsimp only [cfgOfMirror]
  by_cases hw : w.val < (m + 1) * n
  · simp only [hw, ↓reduceIte, ↓reduceDIte] at hdeg1 ⊢
    have hnot : ¬(0 < w.val / n ∧ w.val / n < m) := of_decide_eq_false hdeg1
    simp only [hnot, ↓reduceDIte]
  · simp only [hw, ↓reduceIte, ↓reduceDIte] at hdeg1 ⊢
    by_cases hlast : w.val = wallN m n
    · simp only [hlast, ↓reduceDIte]
    · simp only [hlast, ↓reduceIte, ↓reduceDIte] at hdeg1 ⊢
      have hnot : ¬(0 < (w.val - (m + 1) * n + 1) % (n + 1) ∧ (w.val - (m + 1) * n + 1) % (n + 1) < n) :=
        of_decide_eq_false hdeg1
      simp only [hnot, ↓reduceDIte]

theorem mirrorOfCfg_cfgOfMirror (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) (mc : MirrorConfig m n) :
    mirrorOfCfg m n hm hn (cfgOfMirror m n hm hn mc) = mc := by
  funext idx
  dsimp only [mirrorOfCfg, cfgOfMirror]
  by_cases h : idx.val < (m - 1) * n
  · simp only [h, ↓reduceDIte]
    have hm2 : 2 ≤ m := by
      by_cases hm1 : m = 1
      · simp [hm1] at h
      · omega
    have hRlt : idx.val / n < m - 1 := div_lt_of_lt_mul_right h
    have hwlt := hWall_lt m n hm hn (idx.val / n + 1) (idx.val % n) (by omega) (Nat.mod_lt _ hn)
    simp only [hwlt, ↓reduceDIte]
    have hdiv : (hWall m n hm hn (idx.val / n + 1) (idx.val % n) (by omega) (Nat.mod_lt _ hn)).val / n = idx.val / n + 1 :=
      div_mul_add_right (idx.val / n + 1) (idx.val % n) n hn (Nat.mod_lt _ hn)
    have hmod : (hWall m n hm hn (idx.val / n + 1) (idx.val % n) (by omega) (Nat.mod_lt _ hn)).val % n = idx.val % n :=
      mod_mul_add_right (idx.val / n + 1) (idx.val % n) n (Nat.mod_lt _ hn)
    have hInt : 0 < idx.val / n + 1 ∧ idx.val / n + 1 < m := ⟨Nat.succ_pos _, by omega⟩
    simp only [hdiv, hmod, hInt, and_self, ↓reduceDIte, Bool.not_not]
    dsimp only [hasHMirror]
    congr 1
    apply Fin.ext
    dsimp only
    have hdm : idx.val / n * n + idx.val % n = idx.val := by
      have := Nat.div_add_mod idx.val n; rw [Nat.mul_comm] at this; exact this
    have hsub : (idx.val / n + 1 - 1) * n = idx.val / n * n := by congr 1
    rw [hsub]; exact hdm
  · simp only [h, ↓reduceDIte]
    let j := idx.val - (m - 1) * n
    have hj : j < m * (n - 1) := by have := idx.isLt; unfold internalWallCount at this; omega
    have hn2 : 0 < n - 1 := by
      by_cases h1 : n = 1
      · simp [h1] at hj
      · omega
    have hr : j / (n - 1) < m := div_lt_of_lt_mul_right hj
    have hC : j % (n - 1) + 1 ≤ n := by have := Nat.mod_lt j hn2; omega
    have hwge := vWall_ge m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC
    have hnlt : ¬((vWall m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC).val < (m + 1) * n) := by omega
    have hne0 : ¬(j / (n - 1) = 0 ∧ j % (n - 1) + 1 = 0) := by omega
    have hws := wallN_succ m n hm hn
    have hlt_v : j / (n - 1) * (n + 1) + (j % (n - 1) + 1) < m * (n + 1) := by
      have ha : (j / (n - 1) + 1) * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) hr
      have hb : (j / (n - 1) + 1) * (n + 1) = j / (n - 1) * (n + 1) + (n + 1) := Nat.add_one_mul _ _
      omega
    have hne_last : (vWall m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC).val ≠ wallN m n := by
      dsimp only [vWall]; simp only [hne0, ↓reduceIte]; omega
    rw [dite_eq_right hnlt, dite_eq_right hne_last]
    have ht_eq : (vWall m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC).val - (m + 1) * n + 1 =
                 j / (n - 1) * (n + 1) + (j % (n - 1) + 1) := by
      dsimp only [vWall]; simp only [hne0, ↓reduceIte]; omega
    have hdiv : ((vWall m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC).val - (m + 1) * n + 1) / (n + 1) =
                j / (n - 1) := by
      rw [ht_eq]; exact div_mul_add_right _ _ (n + 1) (by omega) (by omega)
    have hmod : ((vWall m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC).val - (m + 1) * n + 1) % (n + 1) =
                j % (n - 1) + 1 := by
      rw [ht_eq]; exact mod_mul_add_right _ _ (n + 1) (by omega)
    have hInt : 0 < ((vWall m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC).val - (m + 1) * n + 1) % (n + 1) ∧
                ((vWall m n hm hn (j / (n - 1)) (j % (n - 1) + 1) hr hC).val - (m + 1) * n + 1) % (n + 1) < n := by
      rw [hmod]; have := Nat.mod_lt j hn2; omega
    rw [dite_eq_left hInt, Bool.not_not]
    dsimp only [hasVMirror]
    congr 1
    apply Fin.ext
    dsimp only
    rw [hdiv, hmod]
    have hdm : j / (n - 1) * (n - 1) + j % (n - 1) = j := by
      have := Nat.div_add_mod j (n - 1); rw [Nat.mul_comm] at this; exact this
    omega

theorem cfgOfMirror_mirrorOfCfg (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (cfg : Fin (wallN m n + 1) → Bool)
    (hcan : (wallDigraph m n hm hn).isCanonicalCfg cfg = true) :
    cfgOfMirror m n hm hn (mirrorOfCfg m n hm hn cfg) = cfg := by
  have hdeg1_false : ∀ w, wallIsDeg2 m n w = false → cfg w = false := by
    simp only [Deg12Digraph.isCanonicalCfg, List.all_eq_true, decide_eq_true_eq] at hcan
    intro w hw; exact hcan w (mem_finList w) hw
  funext w
  dsimp only [cfgOfMirror]
  by_cases hw : w.val < (m + 1) * n
  · simp only [hw, ↓reduceDIte]
    by_cases hInt : 0 < w.val / n ∧ w.val / n < m
    · simp only [hInt]
      dsimp only [hasHMirror, mirrorOfCfg]
      have hlt : (w.val / n - 1) * n + w.val % n < (m - 1) * n := by
        have ha : (w.val / n) * n ≤ (m - 1) * n := Nat.mul_le_mul_right n (by omega)
        have hb : (w.val / n - 1) * n + n = (w.val / n) * n := sub1_mul_add (by omega)
        have hc := Nat.mod_lt w.val hn
        omega
      simp only [hlt, ↓reduceDIte, Bool.not_not]
      have hdiv : ((w.val / n - 1) * n + w.val % n) / n = w.val / n - 1 :=
        div_mul_add_right _ _ n hn (Nat.mod_lt _ hn)
      have hmod : ((w.val / n - 1) * n + w.val % n) % n = w.val % n :=
        mod_mul_add_right _ _ n (Nat.mod_lt _ hn)
      have h1 := hWall_reconstruct m n hm hn w hw
      have harg : hWall m n hm hn (((w.val / n - 1) * n + w.val % n) / n + 1)
                    (((w.val / n - 1) * n + w.val % n) % n) (by rw [hdiv]; omega) (Nat.mod_lt _ hn) = w :=
        (hWall_eq_of_eq m n hm hn (by rw [hdiv]; omega) hmod).trans h1
      exact congrArg cfg harg
    · simp only [hInt, ↓reduceDIte]
      symm; apply hdeg1_false
      dsimp only [wallIsDeg2]; simp only [hw, ↓reduceIte]; exact decide_eq_false hInt
  · simp only [hw, ↓reduceDIte]
    by_cases hlast : w.val = wallN m n
    · simp only [hlast, ↓reduceDIte]
      symm; apply hdeg1_false
      dsimp only [wallIsDeg2]; simp only [hw, ↓reduceIte]; simp only [hlast, ↓reduceIte]
    · simp only [hlast, ↓reduceDIte]
      let t := w.val - (m + 1) * n + 1
      have ht : t < m * (n + 1) := by have := wallN_succ m n hm hn; have := w.isLt; omega
      by_cases hInt : 0 < t % (n + 1) ∧ t % (n + 1) < n
      · change (if h : 0 < t % (n + 1) ∧ t % (n + 1) < n then _ else false) = cfg w
        rw [dite_eq_left hInt]
        dsimp only [hasVMirror, mirrorOfCfg]
        have hge : ¬((m - 1) * n + (t / (n + 1) * (n - 1) + (t % (n + 1) - 1)) < (m - 1) * n) := by omega
        rw [dite_eq_right hge, Bool.not_not]
        have hn2 : 0 < n - 1 := by omega
        have hsub : (m - 1) * n + (t / (n + 1) * (n - 1) + (t % (n + 1) - 1)) - (m - 1) * n =
                    t / (n + 1) * (n - 1) + (t % (n + 1) - 1) := by omega
        have hdiv : (t / (n + 1) * (n - 1) + (t % (n + 1) - 1)) / (n - 1) = t / (n + 1) :=
          div_mul_add_right _ _ (n - 1) hn2 (by omega)
        have hmod : (t / (n + 1) * (n - 1) + (t % (n + 1) - 1)) % (n - 1) = t % (n + 1) - 1 :=
          mod_mul_add_right _ _ (n - 1) (by omega)
        have h1 := vWall_reconstruct m n hm hn w hw
        dsimp only at h1
        have ht' : (if w.val = wallN m n then 0 else w.val - (m + 1) * n + 1) = t := by
          rw [ite_eq_right hlast]
        apply congrArg cfg
        refine Eq.trans ?_ h1
        exact vWall_eq_of_eq m n hm hn (by rw [ht', hsub, hdiv]) (by rw [ht', hsub, hmod]; omega)
      · change (if h : 0 < t % (n + 1) ∧ t % (n + 1) < n then _ else false) = cfg w
        simp only [hInt, ↓reduceDIte]
        symm; apply hdeg1_false
        dsimp only [wallIsDeg2]; simp only [hw, ↓reduceIte]; simp only [hlast, ↓reduceIte]
        exact decide_eq_false hInt

/-- **Exact Transition Equivalence**: `wallDigraph.nextArc (cfgOfMirror mc) = mirrorNextSeg mc`! -/
theorem wallDigraph_nextArc_eq_mirrorNextSeg (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (mc : MirrorConfig m n) (e : Fin (4 * m * n)) :
    (wallDigraph m n hm hn).nextArc (cfgOfMirror m n hm hn mc) e = mirrorNextSeg m n hm hn mc e := by
  have hdec := seg_reconstruct hn e
  let r := segR n e.val
  let c := segC n e.val
  let dr := segDR e.val
  let dc := segDC e.val
  have hr : r < m := hdec.1
  have hc : c < n := hdec.2.1
  have hdr : dr < 2 := hdec.2.2.1
  have hdc : dc < 2 := hdec.2.2.2.1
  have he_eq : segIdx m n r c dr dc hr hc hdr hdc = e := hdec.2.2.2.2
  dsimp only [Deg12Digraph.nextArc, wallDigraph, mirrorNextSeg]
  have hdst_eq : wallDst m n hm hn e =
      if (r + dr + c + dc) % 2 = 0 then
        hWall m n hm hn (r + dr) c (by omega) hc
      else
        vWall m n hm hn r (c + dc) hr (by omega) := rfl
  simp only [hdst_eq]
  by_cases hp : (r + dr + c + dc) % 2 = 0
  · rw [ite_eq_left hp, ite_eq_left hp]
    let w := hWall m n hm hn (r + dr) c (by omega) hc
    have hwlt : w.val < (m + 1) * n := hWall_lt m n hm hn _ _ _ _
    have hdiv : w.val / n = r + dr := div_mul_add_right (r + dr) c n hn hc
    have hmod : w.val % n = c := mod_mul_add_right (r + dr) c n hc
    by_cases hInt : 0 < r + dr ∧ r + dr < m
    · have hdeg2 : wallIsDeg2 m n w = true := by dsimp only [wallIsDeg2]; rw [ite_eq_left hwlt, hdiv]; exact decide_eq_true hInt
      have hdeg2f : wallIsDeg2 m n w ≠ false := by rw [hdeg2]; decide
      have hcfg_w : cfgOfMirror m n hm hn mc w = !(hasHMirror mc (r + dr) c hInt hc) := by
        dsimp only [cfgOfMirror]; rw [dite_eq_left hwlt]
        have hInt' : 0 < w.val / n ∧ w.val / n < m := by rw [hdiv]; exact hInt
        rw [dite_eq_left hInt']
        congr 1; dsimp only [hasHMirror]; congr 1; apply Fin.ext; dsimp only; rw [hdiv, hmod]
      have hne0 : r + dr ≠ 0 := by omega
      have hnem : r + dr ≠ m := by omega
      have hin0 : wallIn0 m n hm hn w = segIdx m n (r + dr - 1) c 1 dc (by omega) hc (by omega) hdc := by
        dsimp only [wallIn0]; rw [dite_eq_left hwlt]
        have hne0' : w.val / n ≠ 0 := by rw [hdiv]; exact hne0
        rw [dite_eq_right hne0']
        exact segIdx_eq_of_eq (by rw [hdiv]) hmod rfl (by rw [hdiv, hmod]; omega)
      have hout0 : wallOut0 m n hm hn w = segIdx m n (r + dr - 1) c 1 (1 - dc) (by omega) hc (by omega) (by omega) := by
        dsimp only [wallOut0]; rw [dite_eq_left hwlt]
        have hne0' : w.val / n ≠ 0 := by rw [hdiv]; exact hne0
        rw [dite_eq_right hne0']
        exact segIdx_eq_of_eq (by rw [hdiv]) hmod rfl (by rw [hdiv, hmod]; omega)
      have hout1 : wallOut1 m n hm hn w = segIdx m n (r + dr) c 0 (1 - dc) (by omega) hc (by omega) (by omega) := by
        dsimp only [wallOut1]; rw [dite_eq_left hwlt]
        have hnem' : w.val / n ≠ m := by rw [hdiv]; exact hnem
        rw [dite_eq_right hnem']
        exact segIdx_eq_of_eq hdiv hmod rfl (by rw [hdiv, hmod]; omega)
      rw [ite_eq_right hdeg2f, hcfg_w, dite_eq_left hInt]
      have he_in0 : e = wallIn0 m n hm hn w ↔ dr = 1 := by
        rw [← he_eq, hin0]
        constructor
        · intro h; exact (segIdx_inj h).2.2.1
        · intro hdr1; exact segIdx_eq_of_eq (by omega) rfl hdr1 rfl
      cases hmir : hasHMirror mc (r + dr) c hInt hc
      · simp only [Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hdr0 : dr = 0
        · have hne : e ≠ wallIn0 m n hm hn w := fun h => by have := he_in0.mp h; omega
          rw [ite_eq_right hne, dite_eq_left hdr0, hout0]
          exact segIdx_eq_of_eq (by omega) rfl rfl rfl
        · have hdr1 : dr = 1 := by omega
          have heq : e = wallIn0 m n hm hn w := he_in0.mpr hdr1
          rw [ite_eq_left heq, dite_eq_right hdr0, hout1]
          exact segIdx_eq_of_eq (by omega) rfl rfl rfl
      · simp only [Bool.not_true, ↓reduceIte]
        by_cases hdr1 : dr = 1
        · have heq : e = wallIn0 m n hm hn w := he_in0.mpr hdr1
          rw [ite_eq_left heq, hout0]
          exact segIdx_eq_of_eq (by omega) rfl (by omega) rfl
        · have hdr0 : dr = 0 := by omega
          have hne : e ≠ wallIn0 m n hm hn w := fun h => hdr1 (he_in0.mp h)
          rw [ite_eq_right hne, hout1]
          exact segIdx_eq_of_eq (by omega) rfl (by omega) rfl
    · have hdeg1 : wallIsDeg2 m n w = false := by dsimp only [wallIsDeg2]; rw [ite_eq_left hwlt, hdiv]; exact decide_eq_false hInt
      rw [ite_eq_left hdeg1, dite_eq_right hInt]
      dsimp only [wallOut0]
      rw [dite_eq_left hwlt]
      by_cases hR0 : r + dr = 0
      · have hR0' : w.val / n = 0 := by rw [hdiv]; exact hR0
        rw [dite_eq_left hR0']
        exact segIdx_eq_of_eq (by omega) hmod (by omega) (by rw [hdiv, hmod]; omega)
      · have hR0' : w.val / n ≠ 0 := by rw [hdiv]; exact hR0
        have hRm : r + dr = m := by omega
        have hdr1 : dr = 1 := by omega
        rw [dite_eq_right hR0']
        exact segIdx_eq_of_eq (by rw [hdiv]; omega) hmod (by omega) (by rw [hdiv, hmod]; omega)
  · rw [ite_eq_right hp, ite_eq_right hp]
    let w := vWall m n hm hn r (c + dc) hr (by omega)
    have hwge : (m + 1) * n ≤ w.val := vWall_ge m n hm hn _ _ _ _
    have hnlt : ¬(w.val < (m + 1) * n) := by omega
    have ht_eq := vWall_t_eq m n hm hn r (c + dc) hr (by omega)
    dsimp only at ht_eq
    have hdiv : (if w.val = wallN m n then 0 else w.val - (m + 1) * n + 1) / (n + 1) = r := by
      rw [ht_eq]; exact div_mul_add_right r (c + dc) (n + 1) (by omega) (by omega)
    have hmod : (if w.val = wallN m n then 0 else w.val - (m + 1) * n + 1) % (n + 1) = c + dc := by
      rw [ht_eq]; exact mod_mul_add_right r (c + dc) (n + 1) (by omega)
    by_cases hInt : 0 < c + dc ∧ c + dc < n
    · have hne_last : w.val ≠ wallN m n := by
        intro hEq; rw [hEq] at hmod; simp at hmod; omega
      have hdiv' : (w.val - (m + 1) * n + 1) / (n + 1) = r := by rw [ite_eq_right hne_last] at hdiv; exact hdiv
      have hmod' : (w.val - (m + 1) * n + 1) % (n + 1) = c + dc := by rw [ite_eq_right hne_last] at hmod; exact hmod
      have hdeg2 : wallIsDeg2 m n w = true := by
        dsimp only [wallIsDeg2]; rw [ite_eq_right hnlt, ite_eq_right hne_last, hmod']; exact decide_eq_true hInt
      have hdeg2f : wallIsDeg2 m n w ≠ false := by rw [hdeg2]; decide
      have hcfg_w : cfgOfMirror m n hm hn mc w = !(hasVMirror mc r (c + dc) hr hInt) := by
        dsimp only [cfgOfMirror]; rw [dite_eq_right hnlt, dite_eq_right hne_last]
        have hInt' : 0 < (w.val - (m + 1) * n + 1) % (n + 1) ∧ (w.val - (m + 1) * n + 1) % (n + 1) < n := by
          rw [hmod']; exact hInt
        rw [dite_eq_left hInt']
        congr 1
        dsimp only [hasVMirror]
        congr 1; apply Fin.ext; dsimp only; rw [hdiv', hmod']
      have hne0 : c + dc ≠ 0 := by omega
      have hnen : c + dc ≠ n := by omega
      have hin0 : wallIn0 m n hm hn w = segIdx m n r (c + dc - 1) dr 1 hr (by omega) hdr (by omega) := by
        dsimp only [wallIn0]; rw [dite_eq_right hnlt]
        have hne0' : (if w.val = wallN m n then 0 else w.val - (m + 1) * n + 1) % (n + 1) ≠ 0 := by rw [hmod]; exact hne0
        rw [dite_eq_right hne0']
        exact segIdx_eq_of_eq hdiv (by rw [hmod]) (by rw [hdiv, hmod]; omega) rfl
      have hout0 : wallOut0 m n hm hn w = segIdx m n r (c + dc - 1) (1 - dr) 1 hr (by omega) (by omega) (by omega) := by
        dsimp only [wallOut0]; rw [dite_eq_right hnlt]
        have hne0' : (if w.val = wallN m n then 0 else w.val - (m + 1) * n + 1) % (n + 1) ≠ 0 := by rw [hmod]; exact hne0
        rw [dite_eq_right hne0']
        exact segIdx_eq_of_eq hdiv (by rw [hmod]) (by rw [hdiv, hmod]; omega) rfl
      have hout1 : wallOut1 m n hm hn w = segIdx m n r (c + dc) (1 - dr) 0 hr (by omega) (by omega) (by omega) := by
        dsimp only [wallOut1]; rw [dite_eq_right hnlt]
        have hnen' : (if w.val = wallN m n then 0 else w.val - (m + 1) * n + 1) % (n + 1) ≠ n := by rw [hmod]; exact hnen
        rw [dite_eq_right hnen']
        exact segIdx_eq_of_eq hdiv hmod (by rw [hdiv, hmod]; omega) rfl
      rw [ite_eq_right hdeg2f, hcfg_w, dite_eq_left hInt]
      have he_in0 : e = wallIn0 m n hm hn w ↔ dc = 1 := by
        rw [← he_eq, hin0]
        constructor
        · intro h; exact (segIdx_inj h).2.2.2
        · intro hdc1; exact segIdx_eq_of_eq rfl (by omega) rfl hdc1
      cases hmir : hasVMirror mc r (c + dc) hr hInt
      · simp only [Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hdc0 : dc = 0
        · have hne : e ≠ wallIn0 m n hm hn w := fun h => by have := he_in0.mp h; omega
          rw [ite_eq_right hne, dite_eq_left hdc0, hout0]
          exact segIdx_eq_of_eq rfl (by omega) rfl rfl
        · have hdc1 : dc = 1 := by omega
          have heq : e = wallIn0 m n hm hn w := he_in0.mpr hdc1
          rw [ite_eq_left heq, dite_eq_right hdc0, hout1]
          exact segIdx_eq_of_eq rfl (by omega) rfl rfl
      · simp only [Bool.not_true, ↓reduceIte]
        by_cases hdc1 : dc = 1
        · have heq : e = wallIn0 m n hm hn w := he_in0.mpr hdc1
          rw [ite_eq_left heq, hout0]
          exact segIdx_eq_of_eq rfl (by omega) rfl (by omega)
        · have hdc0 : dc = 0 := by omega
          have hne : e ≠ wallIn0 m n hm hn w := fun h => hdc1 (he_in0.mp h)
          rw [ite_eq_right hne, hout1]
          exact segIdx_eq_of_eq rfl (by omega) rfl (by omega)
    · have hdeg1 : wallIsDeg2 m n w = false := by
        dsimp only [wallIsDeg2]
        by_cases hlast : w.val = wallN m n
        · rw [ite_eq_right hnlt, ite_eq_left hlast]
        · have hmod' : (w.val - (m + 1) * n + 1) % (n + 1) = c + dc := by
            rw [ite_eq_right hlast] at hmod; exact hmod
          rw [ite_eq_right hnlt, ite_eq_right hlast, hmod']
          exact decide_eq_false hInt
      rw [ite_eq_left hdeg1, dite_eq_right hInt]
      dsimp only [wallOut0]
      rw [dite_eq_right hnlt]
      by_cases hC0 : c + dc = 0
      · have hC0' : (if w.val = wallN m n then 0 else w.val - (m + 1) * n + 1) % (n + 1) = 0 := by rw [hmod]; exact hC0
        rw [dite_eq_left hC0']
        exact segIdx_eq_of_eq hdiv (by omega) (by rw [hdiv, hmod]; omega) (by omega)
      · have hC0' : (if w.val = wallN m n then 0 else w.val - (m + 1) * n + 1) % (n + 1) ≠ 0 := by rw [hmod]; exact hC0
        rw [dite_eq_right hC0']
        exact segIdx_eq_of_eq hdiv (by rw [hmod]; omega) (by rw [hdiv, hmod]; omega) (by omega)

theorem isSingleLoop_iff_isSingleCycle (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (mc : MirrorConfig m n) :
    isSingleLoop m n hm hn mc = (wallDigraph m n hm hn).isSingleCycle (cfgOfMirror m n hm hn mc) := by
  have hiter : ∀ (k : Nat) (e : Fin (4 * m * n)),
      iterMirrorSeg m n hm hn mc k e =
      (wallDigraph m n hm hn).iterArc (cfgOfMirror m n hm hn mc) k e := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ t ih =>
      intro e
      simp only [iterMirrorSeg, Deg12Digraph.iterArc]
      rw [wallDigraph_nextArc_eq_mirrorNextSeg]
      exact ih _
  unfold isSingleLoop Deg12Digraph.isSingleCycle Deg12Digraph.cycleList
  dsimp only
  rw [wallDigraph_rootArc]
  have hmap : (finList (4 * m * n)).map (fun t => iterMirrorSeg m n hm hn mc t.val ⟨0, mul4_pos hm hn⟩) =
              (finList (4 * m * n)).map (fun t => (wallDigraph m n hm hn).iterArc (cfgOfMirror m n hm hn mc) t.val ⟨0, mul4_pos hm hn⟩) := by
    apply List.map_congr_left
    intro t _
    exact hiter t.val _
  rw [hmap]

/-- **Link 1 Complete**: `T m n` equals the number of canonical single-cycle configurations of
    `wallDigraph m n`, hence equals `det (outLaplacian (wallDigraph m n hm hn).adjWeight)`! -/
theorem T_eq_singleCycleCfgs (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    T m n = (wallDigraph m n hm hn).singleCycleCfgs.length := by
  unfold T
  simp only [hm, hn, and_self, ↓reduceDIte]
  unfold Deg12Digraph.singleCycleCfgs
  apply length_eq_of_bij
    (nodup_filter (Deg12Digraph.nodup_allBoolFuns (internalWallCount m n)) _)
    (nodup_filter (Deg12Digraph.nodup_allBoolFuns (wallN m n + 1)) _)
    (cfgOfMirror m n hm hn) (mirrorOfCfg m n hm hn)
  · intro mc hmc
    have hsl := (List.mem_filter.mp hmc).2
    rw [List.mem_filter]
    refine ⟨Deg12Digraph.mem_allBoolFuns _, ?_⟩
    simp only [Bool.and_eq_true]
    rw [isSingleLoop_iff_isSingleCycle] at hsl
    exact ⟨cfgOfMirror_canonical m n hm hn mc, hsl⟩
  · intro cfg hcfg
    have hpred := (List.mem_filter.mp hcfg).2
    simp only [Bool.and_eq_true] at hpred
    rw [List.mem_filter]
    refine ⟨Deg12Digraph.mem_allBoolFuns _, ?_⟩
    rw [isSingleLoop_iff_isSingleCycle, cfgOfMirror_mirrorOfCfg m n hm hn cfg hpred.1]
    exact hpred.2
  · intro mc _
    exact mirrorOfCfg_cfgOfMirror m n hm hn mc
  · intro cfg hcfg
    have hpred := (List.mem_filter.mp hcfg).2
    simp only [Bool.and_eq_true] at hpred
    exact cfgOfMirror_mirrorOfCfg m n hm hn cfg hpred.1

theorem T_eq_det_wall (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (T m n : Int) = det (outLaplacian (wallDigraph m n hm hn).adjWeight) := by
  rw [T_eq_singleCycleCfgs m n hm hn]
  exact (wallDigraph m n hm hn).best_det_eq

end A400778
