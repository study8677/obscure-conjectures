import A400778.CommRing
import A400778.FinCount
import A400778.MatrixDet

/-!
# Weighted Directed Matrix-Tree Theorem

Proves that for any loopless weighted digraph on `n + 1` vertices (non-root vertices `Fin n`,
root `Fin.last n`) given by arc multiplicities `W : Fin n → Fin (n + 1) → Nat` with
`W i i.castSucc = 0`, the determinant of the reduced out-Laplacian `L(W)` equals the
weighted sum over all spanning in-arborescences rooted at `Fin.last n`:

  `det (outLaplacian W) = ∑_{f : Fin n → Fin (n+1), isArb f} ∏_{i} W i (f i)`.

Also proves the immediate corollary for graphs with uniform out-degree `d`:
`det (outLaplacian W) ≤ d ^ n`, with equality iff every valid functional map is acyclic.
-/

namespace A400778

section MatrixTree

/-- Reduced out-Laplacian of a weighted digraph on `n + 1` vertices with root `Fin.last n`. -/
def outLaplacian {n : Nat} (W : Fin n → Fin (n + 1) → Nat) : Mat Int n n :=
  fun i j =>
    if i = j then
      finSum (R := Int) (fun t : Fin (n + 1) => (W i t : Int))
    else
      -((W i j.castSucc : Int))

/-- Follow functional map `f : Fin n → Fin (n + 1)` for `steps` steps; return `true` if root reached. -/
def reachesRootAux {n : Nat} (f : Fin n → Fin (n + 1)) : Nat → Fin (n + 1) → Bool
  | 0, x => decide (x = Fin.last n)
  | k + 1, x =>
    if h : x.val < n then reachesRootAux f k (f ⟨x.val, h⟩) else true

/-- Does vertex `i : Fin n` reach root `Fin.last n` within `n` steps under `f`? -/
def reachesRoot {n : Nat} (f : Fin n → Fin (n + 1)) (i : Fin n) : Bool :=
  reachesRootAux f n i.castSucc

/-- Is `f : Fin n → Fin (n + 1)` a spanning in-arborescence rooted at `Fin.last n`? -/
def isArb {n : Nat} (f : Fin n → Fin (n + 1)) : Bool :=
  (finList n).all (reachesRoot f)

/-- Weight of a functional map `f : Fin n → Fin (n + 1)` under multiplicity matrix `W`. -/
def funWeight {n : Nat} (W : Fin n → Fin (n + 1) → Nat) (f : Fin n → Fin (n + 1)) : Int :=
  finProd (R := Int) (fun i : Fin n => (W i (f i) : Int))

/-- Iterate `f` while staying in `Fin n`, returning `Fin (n + 1)`. -/
def iterF {n : Nat} (f : Fin n → Fin (n + 1)) : Nat → Fin (n + 1) → Fin (n + 1)
  | 0, x => x
  | k + 1, x =>
    if h : x.val < n then iterF f k (f ⟨x.val, h⟩) else Fin.last n

theorem iterF_last {n : Nat} (f : Fin n → Fin (n + 1)) (k : Nat) :
    iterF f k (Fin.last n) = Fin.last n := by
  cases k with
  | zero => rfl
  | succ k' =>
    simp only [iterF, Fin.val_last]
    have hnot : ¬ (n < n) := Nat.lt_irrefl n
    simp only [hnot, ↓reduceDIte]

theorem iterF_add {n : Nat} (f : Fin n → Fin (n + 1)) (a b : Nat) (x : Fin (n + 1)) :
    iterF f (a + b) x = iterF f b (iterF f a x) := by
  induction a generalizing x with
  | zero => simp [iterF]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [iterF]
    split
    · exact ih _
    · rw [iterF_last]

theorem reachesRootAux_iff {n : Nat} (f : Fin n → Fin (n + 1)) (k : Nat) (x : Fin (n + 1)) :
    reachesRootAux f k x = true ↔ iterF f k x = Fin.last n := by
  induction k generalizing x with
  | zero => simp [reachesRootAux, iterF]
  | succ m ih =>
    simp only [reachesRootAux, iterF]
    split
    · exact ih _
    · simp

theorem reachesRoot_mono {n : Nat} (f : Fin n → Fin (n + 1)) {a b : Nat} (hab : a ≤ b)
    (x : Fin (n + 1)) (h : iterF f a x = Fin.last n) : iterF f b x = Fin.last n := by
  have hb : b = a + (b - a) := by omega
  rw [hb, iterF_add, h, iterF_last]

/-- If `x` stays in `Fin n` for `n` steps, then `x` reaches a cycle inside `Fin n`! -/
theorem pigeonhole_iterF {n : Nat} (f : Fin n → Fin (n + 1)) (x : Fin (n + 1))
    (h : iterF f n x ≠ Fin.last n) :
    ∃ a b : Nat, a < b ∧ b ≤ n ∧ iterF f a x = iterF f b x ∧ (iterF f a x).val < n := by
  -- The `n + 1` elements `iterF f 0 x, ..., iterF f n x` all lie in `Fin n` (cardinality `n`)!
  have hall_lt : ∀ t : Nat, t ≤ n → (iterF f t x).val < n := by
    intro t ht
    have hne : iterF f t x ≠ Fin.last n := fun heq => h (reachesRoot_mono f ht x heq)
    have hlt := (iterF f t x).isLt
    have hvne : (iterF f t x).val ≠ n := fun hv => hne (Fin.ext (by simpa using hv))
    omega
  -- By pigeonhole on `Fin (n + 1) → Fin n`, two indices `a < b ≤ n` collide!
  have hcol : ∃ i j : Fin (n + 1), i.val < j.val ∧ iterF f i.val x = iterF f j.val x := by
    apply Classical.byContradiction
    intro hno
    let g : Fin (n + 1) → Fin n := fun t => ⟨(iterF f t.val x).val, hall_lt t.val (by omega)⟩
    have hinj : ∀ i j : Fin (n + 1), g i = g j → i = j := by
      intro i j hij
      apply Classical.byContradiction
      intro hne
      have hvne : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
      have heq : iterF f i.val x = iterF f j.val x := Fin.ext (Fin.mk.inj hij)
      by_cases hlt : i.val < j.val
      · exact hno ⟨i, j, hlt, heq⟩
      · exact hno ⟨j, i, by omega, heq.symm⟩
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
    have hnd := nodup_map_inj (nodup_finList (n + 1)) hinj
    have hle := hpigeon ((finList (n + 1)).map g) (finList n) hnd (fun _ _ => mem_finList _)
    simp only [List.length_map, length_finList] at hle
    omega
  rcases hcol with ⟨i, j, hij, heq⟩
  exact ⟨i.val, j.val, hij, by omega, heq, hall_lt i.val (by omega)⟩

/-- A vertex `v : Fin n` lies on a directed cycle of `f` if `iterF f k v.castSucc = v.castSucc`
    for some `1 ≤ k ≤ n`. -/
def onCycle {n : Nat} (f : Fin n → Fin (n + 1)) (v : Fin n) : Bool :=
  (finList n).any (fun t => decide (iterF f (t.val + 1) v.castSucc = v.castSucc))

theorem onCycle_iff {n : Nat} (f : Fin n → Fin (n + 1)) (v : Fin n) :
    onCycle f v = true ↔ ∃ k : Nat, 1 ≤ k ∧ k ≤ n ∧ iterF f k v.castSucc = v.castSucc := by
  simp only [onCycle, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨t, _, ht⟩; exact ⟨t.val + 1, by omega, by omega, ht⟩
  · rintro ⟨k, hk1, hkn, hk⟩
    exact ⟨⟨k - 1, by omega⟩, mem_finList _, by
      have : (k - 1) + 1 = k := by omega
      rwa [this]⟩

theorem exists_onCycle_of_not_isArb {n : Nat} (f : Fin n → Fin (n + 1)) (h : isArb f = false) :
    ∃ v : Fin n, onCycle f v = true := by
  have hnot : ¬ (∀ i : Fin n, reachesRoot f i = true) := by
    intro hall
    have htrue : isArb f = true := List.all_eq_true.mpr (fun i _ => hall i)
    rw [htrue] at h; cases h
  have hex : ∃ i : Fin n, reachesRoot f i ≠ true := by
    apply Classical.byContradiction
    intro hno
    apply hnot; intro i
    apply Classical.byContradiction; intro hne
    exact hno ⟨i, hne⟩
  rcases hex with ⟨i, hi⟩
  have hne : iterF f n i.castSucc ≠ Fin.last n := by
    intro heq
    exact hi ((reachesRootAux_iff f n i.castSucc).mpr heq)
  rcases pigeonhole_iterF f i.castSucc hne with ⟨a, b, hab, hbn, heq, hlt⟩
  let v : Fin n := ⟨(iterF f a i.castSucc).val, hlt⟩
  have hv : v.castSucc = iterF f a i.castSucc := Fin.ext rfl
  refine ⟨v, (onCycle_iff f v).mpr ⟨b - a, by omega, by omega, ?_⟩⟩
  rw [hv, ← iterF_add]
  have hba : a + (b - a) = b := by omega
  rw [hba, heq]

/-- Minimal period `period f v` of a vertex `v` on a cycle of `f` (`1 ≤ period ≤ n`). -/
def cyclePeriod {n : Nat} (f : Fin n → Fin (n + 1)) (v : Fin n) : Nat :=
  match (finList n).find? (fun t => decide (iterF f (t.val + 1) v.castSucc = v.castSucc)) with
  | some t => t.val + 1
  | none => 0

theorem cyclePeriod_spec {n : Nat} (f : Fin n → Fin (n + 1)) (v : Fin n) (hv : onCycle f v = true) :
    let L := cyclePeriod f v
    1 ≤ L ∧ L ≤ n ∧ iterF f L v.castSucc = v.castSucc ∧
    (∀ k : Nat, 1 ≤ k → k < L → iterF f k v.castSucc ≠ v.castSucc) := by
  rcases (onCycle_iff f v).mp hv with ⟨k0, hk01, hk0n, hk0⟩
  unfold cyclePeriod
  cases hfind : (finList n).find? (fun t => decide (iterF f (t.val + 1) v.castSucc = v.castSucc)) with
  | none =>
    have hfalse := List.find?_eq_none.mp hfind ⟨k0 - 1, by omega⟩ (mem_finList _)
    have h1 : (k0 - 1) + 1 = k0 := by omega
    rw [h1] at hfalse
    exact False.elim (hfalse (decide_eq_true hk0))
  | some t =>
    dsimp only
    have ht : iterF f (t.val + 1) v.castSucc = v.castSucc := by
      have hs := List.find?_some hfind
      exact of_decide_eq_true hs
    refine ⟨by omega, by omega, ht, ?_⟩
    intro k hk1 hkt hkeq
    -- Show `t` is the FIRST element of `finList n` satisfying the predicate!
    have hmin : ∀ (m : Nat) (p : Fin m → Bool) (a b : Fin m),
        (finList m).find? p = some a → b.val < a.val → p b = false := by
      intro m p
      induction m with
      | zero => intro a; exact Fin.elim0 a
      | succ m' ihm =>
        intro a b hf hba
        simp only [finList, List.find?_append, List.find?_map] at hf
        cases hf1 : (finList m').find? (p ∘ Fin.castSucc) with
        | some a' =>
          rw [hf1] at hf
          simp only [Option.map_some, Option.some_or] at hf
          have ha : a = a'.castSucc := (Option.some.inj hf).symm
          subst ha
          have hblt : b.val < m' := by have := a'.isLt; simp only [Fin.val_castSucc] at hba; omega
          exact ihm (p ∘ Fin.castSucc) a' ⟨b.val, hblt⟩ hf1 (by simpa using hba)
        | none =>
          rw [hf1] at hf
          simp only [Option.map_none, Option.none_or] at hf
          have hblt : b.val < m' := by
            have ha_le : a.val ≤ m' := by have := a.isLt; omega
            omega
          have hnone := List.find?_eq_none.mp hf1 ⟨b.val, hblt⟩ (mem_finList _)
          have hp_ne : p b ≠ true := hnone
          cases hp : p b with
          | false => rfl
          | true => exact False.elim (hp_ne hp)
    have hfalse := hmin n (fun s => decide (iterF f (s.val + 1) v.castSucc = v.castSucc))
      t ⟨k - 1, by omega⟩ hfind (by dsimp; omega)
    have h1 : (k - 1) + 1 = k := by omega
    rw [h1] at hfalse
    rw [decide_eq_true hkeq] at hfalse
    cases hfalse

/-- Every point on the cycle of `v` stays in `Fin n` and the `L` vertices `v, f v, ..., f^{L-1} v`
    are pairwise distinct! -/
theorem cycle_vertices_distinct {n : Nat} (f : Fin n → Fin (n + 1)) (v : Fin n)
    (hv : onCycle f v = true) :
    let L := cyclePeriod f v
    (∀ k : Nat, (iterF f k v.castSucc).val < n) ∧
    (∀ a b : Nat, a < L → b < L → iterF f a v.castSucc = iterF f b v.castSucc → a = b) := by
  intro L
  have hspec := cyclePeriod_spec f v hv
  have hL1 : 1 ≤ L := hspec.1
  have hper : iterF f L v.castSucc = v.castSucc := hspec.2.2.1
  have hmin : ∀ k, 1 ≤ k → k < L → iterF f k v.castSucc ≠ v.castSucc := hspec.2.2.2
  have hmod : ∀ k : Nat, iterF f k v.castSucc = iterF f (k % L) v.castSucc := by
    intro k
    have hdiv : k = L * (k / L) + k % L := (Nat.div_add_mod k L).symm
    have hmult : ∀ q : Nat, iterF f (L * q) v.castSucc = v.castSucc := by
      intro q
      induction q with
      | zero => rfl
      | succ q' ihq =>
        rw [Nat.mul_succ, iterF_add, ihq, hper]
    calc iterF f k v.castSucc
        = iterF f (L * (k / L) + k % L) v.castSucc := by rw [← hdiv]
      _ = iterF f (k % L) (iterF f (L * (k / L)) v.castSucc) := iterF_add f _ _ _
      _ = iterF f (k % L) v.castSucc := by rw [hmult]
  have hlt : ∀ k : Nat, (iterF f k v.castSucc).val < n := by
    intro k
    have hne : iterF f k v.castSucc ≠ Fin.last n := by
      intro hlast
      have h1 : iterF f (L - (k % L)) (iterF f (k % L) v.castSucc) = v.castSucc := by
        rw [← iterF_add]
        have hkm : k % L < L := Nat.mod_lt k (by omega)
        have hsum : k % L + (L - k % L) = L := by omega
        rw [hsum, hper]
      rw [← hmod k, hlast, iterF_last] at h1
      have := congrArg Fin.val h1
      simp only [Fin.val_last, Fin.val_castSucc] at this
      have := v.isLt; omega
    have h1 := (iterF f k v.castSucc).isLt
    have h2 : (iterF f k v.castSucc).val ≠ n := fun hv => hne (Fin.ext (by simpa using hv))
    omega
  refine ⟨hlt, ?_⟩
  intro a b ha hb hab
  apply Classical.byContradiction
  intro hne
  suffices hlt_contra : ∀ x y : Nat, x < y → y < L → iterF f x v.castSucc = iterF f y v.castSucc → False by
    by_cases h : a < b
    · exact hlt_contra a b h hb hab
    · exact hlt_contra b a (by omega) ha hab.symm
  intro x y hxy hyL hxy_eq
  -- Advance both sides by `L - y`: `iterF f (x + (L - y)) v = iterF f L v = v`!
  have h1 : iterF f (x + (L - y)) v.castSucc = v.castSucc := by
    rw [iterF_add, hxy_eq, ← iterF_add]
    have hsum : y + (L - y) = L := by omega
    rw [hsum, hper]
  exact hmin (x + (L - y)) (by omega) (by omega) h1

/-- Sign flip under composing a bijection `σ` with a transposition `swap a b` (proved in 4 lines
    via `det_swapRows` and `det_rowSelect_bij`!). -/
def swapFin {n : Nat} (a b : Fin n) (i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

theorem funSign_comp_swap {n : Nat} (σ : Fin n → Fin n) (hinj : ∀ i j, σ i = σ j → i = j)
    (a b : Fin n) (hne : a ≠ b) :
    funSign (R := Int) (fun i => σ (swapFin a b i)) = -(funSign (R := Int) σ) := by
  have hsw_inj : ∀ i j, σ (swapFin a b i) = σ (swapFin a b j) → i = j := by
    intro i j hij
    have h1 := hinj _ _ hij
    have hinv : ∀ x, swapFin a b (swapFin a b x) = x := by
      intro x; unfold swapFin
      by_cases hxa : x = a
      · subst hxa; simp
      · by_cases hxb : x = b
        · subst hxb; simp
        · simp [hxa, hxb]
    calc i = swapFin a b (swapFin a b i) := (hinv i).symm
      _ = swapFin a b (swapFin a b j) := congrArg (swapFin a b) h1
      _ = j := hinv j
  have h1 := det_rowSelect_bij (R := Int) σ hinj (matId n)
  have h2 := det_rowSelect_bij (R := Int) (fun i => σ (swapFin a b i)) hsw_inj (matId n)
  rw [det_id, CRing.mul_one] at h1 h2
  have hmat : rowSelect (fun i => σ (swapFin a b i)) (matId (R := Int) n) =
              swapRows (rowSelect σ (matId n)) a b := by
    funext i j; simp only [rowSelect, swapRows, swapFin]
    by_cases hia : i = a
    · subst hia; simp only [↓reduceIte]; rfl
    · by_cases hib : i = b
      · subst hib; simp only [hia, ↓reduceIte]; rfl
      · simp only [hia, hib, ↓reduceIte]; rfl
  rw [hmat, det_swapRows _ a b hne] at h2
  rw [← h2, ← h1]
  rfl

/-- Sign change under multiplying a bijection `σ` by a single `L`-cycle (`L ≥ 1`) on `L` distinct
    points `c 0, c 1, ..., c (L - 1)`: multiplies `funSign` by `(-1)^(L - 1)`! -/
theorem funSign_cycle_shift {n : Nat} (σ : Fin n → Fin n) (hinj : ∀ i j, σ i = σ j → i = j)
    (L : Nat) (hL : 1 ≤ L) (c : Fin L → Fin n) (hcinj : ∀ i j, c i = c j → i = j) :
    let rot : Fin n → Fin n := fun x =>
      match (finList L).find? (fun t => decide (c t = x)) with
      | some t => c ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩
      | none => x
    funSign (R := Int) (fun i => σ (rot i)) =
    CRing.mul (signPow (R := Int) (L - 1)) (funSign (R := Int) σ) := by
  -- Induction on `L ≥ 1`!
  -- Key: a `(k+2)`-cycle `(c 0, c 1, ..., c (k+1))` = `(c 0, c 1, ..., c k) ∘ swap (c k) (c (k+1))`!
  -- Wait: check `(c0 -> c1 -> ... -> ck -> c0)` applied AFTER `swap(ck, c(k+1))`:
  --   `c0 -> c1`, ..., `c(k-1) -> ck`, `ck -> c(k+1)` (swapped to c(k+1), fixed by k+1-cycle!),
  --   `c(k+1) -> ck -> c0`! EXACT!!
  induction L generalizing σ with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      -- `L = 1`: `rot = id`, `signPow 0 = 1`!
      intro rot
      have hrot_id : ∀ x, rot x = x := by
        intro x; dsimp only [rot]
        cases hfind : (finList 1).find? (fun t => decide (c t = x)) with
        | none => rfl
        | some t =>
          dsimp only
          have ht : c t = x := by have hs := List.find?_some hfind; exact of_decide_eq_true hs
          have h0 : (⟨(t.val + 1) % 1, Nat.mod_lt _ (by omega)⟩ : Fin 1) = t :=
            Fin.ext (by have := t.isLt; simp only [Nat.mod_one]; omega)
          rw [h0, ht]
      have hfun : (fun i => σ (rot i)) = σ := by funext i; rw [hrot_id]
      rw [hfun, signPow_zero, CRing.one_mul]
    | succ m' =>
      -- `L = m' + 2`: decompose as `(m' + 1)-cycle` on `c ∘ Fin.castSucc` after `swap (c (last m').castSucc) (c (last (m'+1)))`!
      intro rot
      let c' : Fin (m' + 1) → Fin n := fun t => c t.castSucc
      have hc'inj : ∀ i j, c' i = c' j → i = j := fun i j h => by
        have := hcinj i.castSucc j.castSucc h
        exact Fin.ext (by simpa using congrArg Fin.val this)
      let a : Fin n := c (Fin.last m').castSucc
      let b : Fin n := c (Fin.last (m' + 1))
      have hab : a ≠ b := by
        intro heq
        have := hcinj _ _ heq
        have := congrArg Fin.val this; simp at this
      let rot' : Fin n → Fin n := fun x =>
        match (finList (m' + 1)).find? (fun t => decide (c' t = x)) with
        | some t => c' ⟨(t.val + 1) % (m' + 1), Nat.mod_lt _ (by omega)⟩
        | none => x
      -- Show `∀ x, rot x = rot' (swapFin a b x)`!
      have hrot_spec : ∀ t : Fin (m' + 2), rot (c t) = c ⟨(t.val + 1) % (m' + 2), Nat.mod_lt _ (by omega)⟩ := by
        intro t; dsimp only [rot]
        cases hfind : (finList (m' + 2)).find? (fun s => decide (c s = c t)) with
        | none =>
          have hf := List.find?_eq_none.mp hfind t (mem_finList t)
          exact False.elim (hf (decide_eq_true rfl))
        | some s =>
          have hsf := List.find?_some hfind
          have hs : s = t := hcinj s t (of_decide_eq_true hsf)
          rw [hs]
      have hrot_none : ∀ x : Fin n, (∀ t : Fin (m' + 2), c t ≠ x) → rot x = x := by
        intro x hx; dsimp only [rot]
        cases hfind : (finList (m' + 2)).find? (fun s => decide (c s = x)) with
        | none => rfl
        | some s =>
          have hsf := List.find?_some hfind
          exact False.elim (hx s (of_decide_eq_true hsf))
      have hrot'_spec : ∀ t : Fin (m' + 1), rot' (c' t) = c' ⟨(t.val + 1) % (m' + 1), Nat.mod_lt _ (by omega)⟩ := by
        intro t; dsimp only [rot']
        cases hfind : (finList (m' + 1)).find? (fun s => decide (c' s = c' t)) with
        | none =>
          have hf := List.find?_eq_none.mp hfind t (mem_finList t)
          exact False.elim (hf (decide_eq_true rfl))
        | some s =>
          have hsf := List.find?_some hfind
          have hs : s = t := hc'inj s t (of_decide_eq_true hsf)
          rw [hs]
      have hrot'_none : ∀ x : Fin n, (∀ t : Fin (m' + 1), c' t ≠ x) → rot' x = x := by
        intro x hx; dsimp only [rot']
        cases hfind : (finList (m' + 1)).find? (fun s => decide (c' s = x)) with
        | none => rfl
        | some s =>
          have hsf := List.find?_some hfind
          exact False.elim (hx s (of_decide_eq_true hsf))
      have hcomp : ∀ x : Fin n, rot x = rot' (swapFin a b x) := by
        intro x
        by_cases hxa : x = a
        · subst hxa
          have h1 : rot a = b := by
            dsimp only [a, b]
            rw [hrot_spec]
            congr 1; apply Fin.ext
            simp only [Fin.val_castSucc, Fin.val_last]
            exact Nat.mod_eq_of_lt (by omega)
          have h2 : swapFin a b a = b := by simp [swapFin]
          have h3 : rot' b = b := hrot'_none b (fun t ht => by
            have := hcinj t.castSucc (Fin.last (m' + 1)) ht
            have := congrArg Fin.val this; simp at this; omega)
          rw [h1, h2, h3]
        · by_cases hxb : x = b
          · subst hxb
            have h1 : rot b = c ⟨0, by omega⟩ := by
              dsimp only [b]
              rw [hrot_spec]
              congr 1; apply Fin.ext
              simp only [Fin.val_last, Nat.mod_self]
            have h2 : swapFin a b b = a := by simp [swapFin, Ne.symm hab]
            have h3 : rot' a = c ⟨0, by omega⟩ := by
              change rot' (c' (Fin.last m')) = _
              rw [hrot'_spec]
              dsimp only [c']
              congr 1; apply Fin.ext
              simp only [Fin.val_castSucc, Fin.val_last, Nat.mod_self]
            rw [h1, h2, h3]
          · have hsw : swapFin a b x = x := by simp [swapFin, hxa, hxb]
            rw [hsw]
            by_cases hex : ∃ t : Fin (m' + 1), c' t = x
            · rcases hex with ⟨t, rfl⟩
              have ht_ne : t ≠ Fin.last m' := fun heq => hxa (heq ▸ rfl)
              have ht_lt : t.val < m' := by
                have := t.isLt; have hne : t.val ≠ m' := fun hv => ht_ne (Fin.ext (by simpa using hv)); omega
              have h1 : rot (c' t) = c ⟨t.val + 1, by omega⟩ := by
                change rot (c t.castSucc) = _
                rw [hrot_spec]
                congr 1; apply Fin.ext
                simp only [Fin.val_castSucc]
                exact Nat.mod_eq_of_lt (by omega)
              have h2 : rot' (c' t) = c ⟨t.val + 1, by omega⟩ := by
                rw [hrot'_spec]
                dsimp only [c']
                congr 1; apply Fin.ext
                simp only [Fin.val_castSucc]
                exact Nat.mod_eq_of_lt (by omega)
              rw [h1, h2]
            · have hnone1 : ∀ t : Fin (m' + 2), c t ≠ x := by
                intro t ht
                by_cases htl : t = Fin.last (m' + 1)
                · exact hxb (htl ▸ ht).symm
                · have hlt : t.val < m' + 1 := by
                    have := t.isLt; have hne : t.val ≠ m' + 1 := fun hv => htl (Fin.ext (by simpa using hv)); omega
                  exact hex ⟨⟨t.val, hlt⟩, by change c ⟨t.val, by omega⟩ = x; exact ht⟩
              have hnone2 : ∀ t : Fin (m' + 1), c' t ≠ x := fun t ht => hex ⟨t, ht⟩
              rw [hrot_none x hnone1, hrot'_none x hnone2]
      have hfun_eq : (fun i => σ (rot i)) = (fun i => (fun j => σ (rot' j)) (swapFin a b i)) := by
        funext i; rw [hcomp i]
      have hrot'_inj : ∀ i j, σ (rot' i) = σ (rot' j) → i = j := by
        intro i j h
        have hrr := hinj _ _ h
        -- `rot'` is injective because it's a cyclic shift on `c'` and identity outside!
        by_cases hi : ∃ t : Fin (m' + 1), c' t = i <;> by_cases hj : ∃ s : Fin (m' + 1), c' s = j
        · rcases hi with ⟨t, rfl⟩; rcases hj with ⟨s, rfl⟩
          rw [hrot'_spec, hrot'_spec] at hrr
          have hts := hc'inj _ _ hrr
          have hv := congrArg Fin.val hts
          dsimp at hv
          have ht : t.val < m' + 1 := t.isLt
          have hs : s.val < m' + 1 := s.isLt
          have heqv : t.val = s.val := by
            by_cases h1 : t.val + 1 < m' + 1 <;> by_cases h2 : s.val + 1 < m' + 1
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
            · have hs1 : s.val + 1 = m' + 1 := by omega
              rw [Nat.mod_eq_of_lt h1, hs1, Nat.mod_self] at hv; omega
            · have ht1 : t.val + 1 = m' + 1 := by omega
              rw [ht1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
            · omega
          exact congrArg c' (Fin.ext heqv)
        · rcases hi with ⟨t, rfl⟩
          rw [hrot'_spec, hrot'_none j (fun s hs => hj ⟨s, hs⟩)] at hrr
          exact False.elim (hj ⟨_, hrr⟩)
        · rcases hj with ⟨s, rfl⟩
          rw [hrot'_none i (fun t ht => hi ⟨t, ht⟩), hrot'_spec] at hrr
          exact False.elim (hi ⟨_, hrr.symm⟩)
        · rw [hrot'_none i (fun t ht => hi ⟨t, ht⟩), hrot'_none j (fun s hs => hj ⟨s, hs⟩)] at hrr
          exact hrr
      have hih : funSign (R := Int) (fun j => σ (rot' j)) =
                 CRing.mul (signPow (R := Int) m') (funSign (R := Int) σ) := by
        have h := ih σ hinj (by omega) c' hc'inj
        dsimp only at h
        rw [Nat.add_sub_cancel] at h
        rw [← h]
        congr 1
        funext x
        dsimp only [rot']
        cases (finList (m' + 1)).find? (fun t => decide (c' t = x)) <;> rfl
      rw [hfun_eq, funSign_comp_swap (fun j => σ (rot' j)) hrot'_inj a b hab, hih]
      change -(CRing.mul (signPow (R := Int) m') (funSign (R := Int) σ)) =
             CRing.mul (signPow (R := Int) (m' + 1)) (funSign (R := Int) σ)
      rw [signPow_succ, CRing.neg_mul]
      rfl

/-! ### The Weighted Directed Matrix-Tree Theorem -/

/-- Compatibility of a bijection `σ : Fin n → Fin n` with a functional map `f : Fin n → Fin (n + 1)`:
    for every non-fixed point `σ i ≠ i`, `f i = (σ i).castSucc`. -/
def isCompat {n : Nat} (f : Fin n → Fin (n + 1)) (σ : Fin n → Fin n) : Bool :=
  (finList n).all (fun i => decide (σ i = i ∨ f i = (σ i).castSucc))

theorem isCompat_iff {n : Nat} (f : Fin n → Fin (n + 1)) (σ : Fin n → Fin n) :
    isCompat f σ = true ↔ ∀ i : Fin n, σ i ≠ i → f i = (σ i).castSucc := by
  simp only [isCompat, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h i hne
    rcases h i (mem_finList i) with heq | hfeq
    · exact False.elim (hne heq)
    · exact hfeq
  · intro h i _
    by_cases heq : σ i = i
    · exact Or.inl heq
    · exact Or.inr (h i heq)

/-- Number of non-fixed points of `σ : Fin n → Fin n`. -/
def nonFixedCount {n : Nat} (σ : Fin n → Fin n) : Nat :=
  ((finList n).filter (fun i => decide (σ i ≠ i))).length

/-- Product of `outLaplacian W i (σ i)` expanded over all compatible `f : Fin n → Fin (n + 1)`. -/
theorem finProd_outLaplacian_expand {n : Nat} (W : Fin n → Fin (n + 1) → Nat) (σ : Fin n → Fin n) :
    finProd (R := Int) (fun i : Fin n => outLaplacian W i (σ i)) =
    listSum (R := Int) ((allFuns n (n + 1)).map (fun f =>
      if isCompat f σ then
        CRing.mul (signPow (R := Int) (nonFixedCount σ)) (funWeight W f)
      else 0)) := by
  -- Prove by induction on `k ≤ n` expanding the first `k` coordinates!
  -- Actually, even simpler: define for each `i`, `term i (t : Fin (n+1))`:
  --   if `σ i = i` then `(W i t : Int)` else (if `t = (σ i).castSucc` then `- (W i t : Int)` else `0`)!
  -- Check: `outLaplacian W i (σ i) = finSum (fun t => term i t)`!
  -- Then `finProd (fun i => finSum (term i)) = listSum ((allFuns n (n+1)).map (fun f => finProd (fun i => term i (f i))))`!
  let term : Fin n → Fin (n + 1) → Int := fun i t =>
    if σ i = i then (W i t : Int)
    else if t = (σ i).castSucc then -((W i t : Int))
    else 0
  have hrow : ∀ i : Fin n, outLaplacian W i (σ i) = finSum (R := Int) (term i) := by
    intro i
    unfold outLaplacian
    by_cases hfix : σ i = i
    · rw [hfix]
      simp only [↓reduceIte]
      apply finSum_congr; intro t; simp [term, hfix]
    · have hne : i ≠ σ i := Ne.symm hfix
      simp only [hne, ↓reduceIte]
      rw [finSum_single (σ i).castSucc]
      · simp [term, hfix]
      · intro t ht; simp only [term, hfix, ht, ↓reduceIte]; rfl
  -- General distributivity: `finProd (fun i => finSum (T i)) = listSum ((allFuns m d).map (fun f => finProd (fun i => T i (f i))))`
  have hdist : ∀ (m d : Nat) (T : Fin m → Fin d → Int),
      finProd (R := Int) (fun i : Fin m => finSum (R := Int) (T i)) =
      listSum (R := Int) ((allFuns m d).map (fun f => finProd (R := Int) (fun i : Fin m => T i (f i)))) := by
    intro m d
    induction m with
    | zero =>
      intro T; simp [finProd, allFuns, CRing.add_zero]
    | succ k ih =>
      intro T
      change CRing.mul (finProd (R := Int) (fun i : Fin k => finSum (R := Int) (T i.castSucc)))
                       (finSum (R := Int) (T (Fin.last k))) = _
      rw [ih (fun i => T i.castSucc), ← listSum_finList, listSum_map_mul_right]
      simp only [allFuns, List.map_map, prodList, listSum_flatMap]
      apply listSum_map_congr; intro f _
      rw [listSum_map_mul_left]
      apply listSum_map_congr; intro v _
      dsimp only [Function.comp_apply]
      change CRing.mul _ _ = CRing.mul (finProd (R := Int) (fun i : Fin k =>
        T i.castSucc (if h : i.val < k then f ⟨i.val, h⟩ else v)))
        (T (Fin.last k) (if h : (Fin.last k).val < k then f ⟨(Fin.last k).val, h⟩ else v))
      have hnot : ¬ ((Fin.last k).val < k) := by simp
      simp only [hnot, ↓reduceDIte]
      congr 1
      apply finProd_congr; intro i; simp [i.isLt]
  rw [finProd_congr hrow, hdist n (n + 1) term]
  apply listSum_map_congr; intro f _
  by_cases hc : isCompat f σ = true
  · simp only [hc, ↓reduceIte]
    have hcf := (isCompat_iff f σ).mp hc
    -- Factor out `-1` at each non-fixed `i`!
    have hfactor : ∀ i : Fin n,
        term i (f i) = CRing.mul (if σ i = i then (1 : Int) else -1) (W i (f i) : Int) := by
      intro i
      dsimp only [term]
      by_cases hfix : σ i = i
      · simp only [hfix, ↓reduceIte]; exact (Int.one_mul _).symm
      · have hfeq : f i = (σ i).castSucc := hcf i hfix
        simp only [hfix, hfeq, ↓reduceIte]; exact (Int.neg_one_mul _).symm
    rw [finProd_congr hfactor, finProd_mul]
    congr 1
    have hsp_prod : ∀ (k : Nat) (p : Fin k → Bool),
        finProd (R := Int) (fun i : Fin k => if p i then (-1 : Int) else 1) =
        signPow (R := Int) (((finList k).filter p).length) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ m ihm =>
        intro p
        change CRing.mul (finProd (R := Int) (fun i : Fin m => if p i.castSucc then (-1 : Int) else 1))
                         (if p (Fin.last m) then (-1 : Int) else 1) = _
        rw [ihm (fun i => p i.castSucc)]
        simp only [finList, List.filter_append, List.length_append, List.filter_map, List.length_map]
        have hfilt_last : ([Fin.last m].filter p).length = if p (Fin.last m) then 1 else 0 := by
          simp only [List.filter_cons, List.filter_nil]; split <;> rfl
        rw [hfilt_last]
        cases hp : p (Fin.last m)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact Int.mul_one _
        · simp only [↓reduceIte, signPow_succ]
          have hfl : ((finList m).filter (p ∘ Fin.castSucc)).length = ((finList m).filter (fun i => p i.castSucc)).length := rfl
          rw [hfl]
          show signPow (R := Int) _ * (-1 : Int) = -(signPow (R := Int) _)
          omega
    have heq_p : (fun i : Fin n => if σ i = i then (1 : Int) else -1) =
                 (fun i : Fin n => if decide (σ i ≠ i) then (-1 : Int) else 1) := by
      funext i
      by_cases h : σ i = i <;> simp [h]
    rw [heq_p]
    exact hsp_prod n (fun i => decide (σ i ≠ i))
  · have hcf : isCompat f σ = false := by cases h : isCompat f σ <;> simp_all
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬ (∀ i : Fin n, σ i ≠ i → f i = (σ i).castSucc) :=
      fun h => hc ((isCompat_iff f σ).mpr h)
    have hex : ∃ i : Fin n, σ i ≠ i ∧ f i ≠ (σ i).castSucc := by
      apply Classical.byContradiction
      intro hno
      apply hnot; intro i hne
      apply Classical.byContradiction; intro hfeq
      exact hno ⟨i, hne, hfeq⟩
    rcases hex with ⟨i, hne, hfeq⟩
    exact finProd_zero_of_exists i (by simp only [term, hne, hfeq, ↓reduceIte]; rfl)

/-- **Weighted Directed Matrix-Tree Theorem**:
    For any loopless weighted digraph `W : Fin n → Fin (n + 1) → Nat` (`W i i.castSucc = 0`),
    `det (outLaplacian W)` equals the sum of `funWeight W f` over all spanning in-arborescences `f`. -/
theorem det_outLaplacian_eq_arb_sum {n : Nat} (W : Fin n → Fin (n + 1) → Nat)
    (hloopless : ∀ i : Fin n, W i i.castSucc = 0) :
    det (outLaplacian W) =
    listSum (R := Int) (((allFuns n (n + 1)).filter isArb).map (funWeight W)) := by
  rw [det_eq_leibniz]
  let bijs := (allFuns n n).filter isBij
  have hndBijs : bijs.Nodup := nodup_filter (nodup_allFuns n n) isBij
  -- Substitute `finProd_outLaplacian_expand` and swap sums over `σ ∈ bijs` and `f ∈ allFuns n (n+1)`!
  have hstep1 :
      listSum (R := Int) (bijs.map (fun σ =>
        CRing.mul (funSign σ) (finProd (fun i => outLaplacian W i (σ i))))) =
      listSum (R := Int) ((allFuns n (n + 1)).map (fun f =>
        CRing.mul (funWeight W f)
          (listSum (R := Int) ((bijs.filter (isCompat f)).map (fun σ =>
            CRing.mul (funSign (R := Int) σ) (signPow (R := Int) (nonFixedCount σ))))))) := by
    have h1 : listSum (R := Int) (bijs.map (fun σ =>
                CRing.mul (funSign σ) (finProd (fun i => outLaplacian W i (σ i))))) =
              listSum (R := Int) (bijs.map (fun σ =>
                listSum (R := Int) ((allFuns n (n + 1)).map (fun f =>
                  if isCompat f σ then
                    CRing.mul (funWeight W f) (CRing.mul (funSign (R := Int) σ) (signPow (R := Int) (nonFixedCount σ)))
                  else 0)))) := by
      apply listSum_map_congr; intro σ _
      rw [finProd_outLaplacian_expand W σ, listSum_map_mul_left]
      apply listSum_map_congr; intro f _
      by_cases hc : isCompat f σ = true
      · simp only [hc, ↓reduceIte]
        rw [← CRing.mul_assoc, CRing.mul_comm _ (funWeight W f)]
      · simp only [hc]; exact Int.mul_zero _
    -- Swap `bijs` and `allFuns n (n + 1)`
    have hswap : ∀ {α β : Type} (la : List α) (lb : List β) (F : α → β → Int),
        listSum (R := Int) (la.map (fun a => listSum (R := Int) (lb.map (fun b => F a b)))) =
        listSum (R := Int) (lb.map (fun b => listSum (R := Int) (la.map (fun a => F a b)))) := by
      intro α β la lb F
      induction la with
      | nil => simp [listSum_map_zero]
      | cons x xs ihx => simp only [List.map_cons, listSum_cons, ihx, ← listSum_map_add]
    rw [h1, hswap]
    apply listSum_map_congr; intro f _
    rw [listSum_map_mul_left]
    -- Drop `isCompat f σ = false` terms into `bijs.filter (isCompat f)`
    clear h1 hswap
    induction bijs with
    | nil => rfl
    | cons σ σs ihσ =>
      simp only [List.map_cons, listSum_cons, List.filter_cons]
      by_cases hc : isCompat f σ = true
      · simp only [hc, ↓reduceIte, List.map_cons, listSum_cons, ihσ]
      · have hcf : isCompat f σ = false := by cases h : isCompat f σ <;> simp_all
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, ihσ]
        exact Int.zero_add _
  rw [hstep1]
  -- Now evaluate the inner sum for EVERY `f ∈ allFuns n (n + 1)`!
  -- Case 1: `isArb f = true` ⇒ ONLY `σ = id` is compatible ⇒ inner sum = 1!
  have harb_one : ∀ f : Fin n → Fin (n + 1), isArb f = true →
      listSum (R := Int) ((bijs.filter (isCompat f)).map (fun σ =>
        CRing.mul (funSign (R := Int) σ) (signPow (R := Int) (nonFixedCount σ)))) = 1 := by
    intro f hf
    let idF : Fin n → Fin n := fun i => i
    have hid_mem : idF ∈ bijs.filter (isCompat f) := by
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_allFuns _, (isBij_iff _).mpr (fun _ _ h => h)⟩, ?_⟩
      exact (isCompat_iff f idF).mpr (fun i hne => False.elim (hne rfl))
    have hid_only : ∀ σ ∈ bijs.filter (isCompat f), σ = idF := by
      intro σ hσ
      have hσ_bij := (isBij_iff σ).mp (List.mem_filter.mp (List.mem_filter.mp hσ).1).2
      have hσ_com := (isCompat_iff f σ).mp (List.mem_filter.mp hσ).2
      funext i
      apply Classical.byContradiction
      intro hne
      -- By induction on `t`, `iterF f t i.castSucc = (σ^[t] i).castSucc` and `σ (σ^[t] i) ≠ σ^[t] i`!
      let iterS : Nat → Fin n → Fin n := fun t x =>
        Nat.rec x (fun _ acc => σ acc) t
      have hiter : ∀ t : Nat, iterF f t i.castSucc = (iterS t i).castSucc ∧ σ (iterS t i) ≠ iterS t i := by
        intro t
        induction t with
        | zero => exact ⟨rfl, hne⟩
        | succ m ihm =>
          rcases ihm with ⟨heq, hne_m⟩
          have hstep : iterF f (m + 1) i.castSucc = iterF f 1 (iterF f m i.castSucc) := by
            rw [← iterF_add]
          have hiterS_step : iterS (m + 1) i = σ (iterS m i) := rfl
          rw [hstep, heq, hiterS_step]
          refine ⟨?_, fun heq2 => hne_m (hσ_bij _ _ heq2)⟩
          simp only [iterF, Fin.val_castSucc, (iterS m i).isLt, ↓reduceDIte]
          exact hσ_com (iterS m i) hne_m
      have hreach : iterF f n i.castSucc = Fin.last n :=
        (reachesRootAux_iff f n i.castSucc).mp ((List.all_eq_true.mp hf) i (mem_finList i))
      have hcast := (hiter n).1
      rw [hreach] at hcast
      have hv := congrArg Fin.val hcast
      simp only [Fin.val_last, Fin.val_castSucc] at hv
      have := (iterS n i).isLt
      omega
    rw [listSum_map_single (nodup_filter hndBijs (isCompat f)) hid_mem]
    · have h0 : invCountFn idF = 0 := by
        unfold invCountFn
        have hnil : ((prodList (finList n) (finList n)).filter
            (fun p => decide (p.1.val < p.2.val ∧ (idF p.2).val < (idF p.1).val))) = [] := by
          rw [List.filter_eq_nil_iff]
          intro ⟨a, b⟩ _; simp [idF]; omega
        rw [hnil]; rfl
      have hnf0 : nonFixedCount idF = 0 := by
        unfold nonFixedCount
        have hnil : (finList n).filter (fun i => decide (idF i ≠ i)) = [] := by
          rw [List.filter_eq_nil_iff]; intro i _; simp [idF]
        rw [hnil]; rfl
      simp only [funSign, h0, hnf0, signPow_zero]; exact Int.one_mul 1
    · intro σ hσ hne; exact False.elim (hne (hid_only σ hσ))
  -- Case 2: `isArb f = false` ⇒ `funWeight W f * innerSum = 0`!
  have hnonarb_zero : ∀ f : Fin n → Fin (n + 1), isArb f = false →
      CRing.mul (funWeight W f)
        (listSum (R := Int) ((bijs.filter (isCompat f)).map (fun σ =>
          CRing.mul (funSign (R := Int) σ) (signPow (R := Int) (nonFixedCount σ))))) = 0 := by
    intro f hf
    rcases exists_onCycle_of_not_isArb f hf with ⟨v0, hv0⟩
    let L := cyclePeriod f v0
    have hspec := cyclePeriod_spec f v0 hv0
    have hdist := cycle_vertices_distinct f v0 hv0
    by_cases hL1 : L = 1
    · have hself : f v0 = v0.castSucc := by
        have hper : iterF f L v0.castSucc = v0.castSucc := hspec.2.2.1
        rw [hL1] at hper
        simp only [iterF, Fin.val_castSucc, v0.isLt, ↓reduceDIte] at hper
        exact hper
      have hW0 : funWeight W f = 0 := by
        apply finProd_zero_of_exists v0
        rw [hself, hloopless v0]; rfl
      rw [hW0]; exact Int.zero_mul _
    · have hL2 : 2 ≤ L := by have := hspec.1; omega
      let c : Fin L → Fin n := fun t => ⟨(iterF f t.val v0.castSucc).val, hdist.1 t.val⟩
      have hcinj : ∀ a b : Fin L, c a = c b → a = b := fun a b hab =>
        Fin.ext (hdist.2 a.val b.val a.isLt b.isLt (Fin.ext (Fin.mk.inj hab)))
      have hc_step : ∀ t : Fin L, f (c t) = (c ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩).castSucc := by
        intro t
        have h1 : f (c t) = iterF f (t.val + 1) v0.castSucc := by
          have hadd : iterF f (t.val + 1) v0.castSucc = iterF f 1 (iterF f t.val v0.castSucc) := by
            rw [← iterF_add]
          rw [hadd]
          simp only [iterF, hdist.1 t.val, ↓reduceDIte]
          rfl
        rw [h1]
        by_cases hlast : t.val + 1 < L
        · apply Fin.ext
          change (iterF f (t.val + 1) v0.castSucc).val = (iterF f ((t.val + 1) % L) v0.castSucc).val
          rw [Nat.mod_eq_of_lt hlast]
        · have heq : t.val + 1 = L := by have := t.isLt; omega
          apply Fin.ext
          change (iterF f (t.val + 1) v0.castSucc).val = (iterF f ((t.val + 1) % L) v0.castSucc).val
          rw [heq, Nat.mod_self, hspec.2.2.1]; rfl
      let rot : Fin n → Fin n := fun x =>
        match (finList L).find? (fun t => decide (c t = x)) with
        | some t => c ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩
        | none => x
      have hrot_c : ∀ t : Fin L, rot (c t) = c ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
        intro t; dsimp only [rot]
        cases hfind : (finList L).find? (fun s => decide (c s = c t)) with
        | none =>
          have hfl := List.find?_eq_none.mp hfind t (mem_finList t)
          exact False.elim (hfl (decide_eq_true rfl))
        | some s =>
          have hsf := List.find?_some hfind
          have hs : s = t := hcinj s t (of_decide_eq_true hsf)
          rw [hs]
      have hrot_out : ∀ x : Fin n, (∀ t : Fin L, c t ≠ x) → rot x = x := by
        intro x hx; dsimp only [rot]
        cases hfind : (finList L).find? (fun s => decide (c s = x)) with
        | none => rfl
        | some s =>
          have hsf := List.find?_some hfind
          exact False.elim (hx s (of_decide_eq_true hsf))
      have hrot_ne : ∀ t : Fin L, rot (c t) ≠ c t := by
        intro t heq
        rw [hrot_c] at heq
        have h := congrArg Fin.val (hcinj _ _ heq)
        dsimp at h
        have ht := t.isLt
        by_cases h1 : t.val + 1 < L
        · rw [Nat.mod_eq_of_lt h1] at h; omega
        · have h2 : t.val + 1 = L := by omega
          rw [h2, Nat.mod_self] at h; omega
      have hdich : ∀ σ ∈ bijs.filter (isCompat f),
          (∀ t : Fin L, σ (c t) = c t) ∨ (∀ t : Fin L, σ (c t) = rot (c t)) := by
        intro σ hσ
        have hσ_bij := (isBij_iff σ).mp (List.mem_filter.mp (List.mem_filter.mp hσ).1).2
        have hσ_com := (isCompat_iff f σ).mp (List.mem_filter.mp hσ).2
        by_cases h0 : σ (c ⟨0, by omega⟩) = c ⟨0, by omega⟩
        · left
          have hprop : ∀ t : Fin L, σ (c t) ≠ c t → σ (c ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩) ≠ c ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
            intro t hne hnext
            have h1 : f (c t) = (σ (c t)).castSucc := hσ_com (c t) hne
            rw [hc_step t] at h1
            have h2 : σ (c t) = c ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simpa using congrArg Fin.val h1.symm)
            have h3 := hσ_bij (c t) (c ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩) (h2.trans hnext.symm)
            exact hrot_ne t ((hrot_c t).trans h3.symm)
          have hiter_ne : ∀ d (t : Fin L), σ (c t) ≠ c t →
              σ (c ⟨(t.val + d) % L, Nat.mod_lt _ (by omega)⟩) ≠ c ⟨(t.val + d) % L, Nat.mod_lt _ (by omega)⟩ := by
            intro d
            induction d with
            | zero => intro t ht; simp [Nat.mod_eq_of_lt t.isLt, ht]
            | succ d' ihd =>
              intro t ht
              have hprev := ihd t ht
              have hnext := hprop ⟨(t.val + d') % L, Nat.mod_lt _ (by omega)⟩ hprev
              have hmod : ((t.val + d') % L + 1) % L = (t.val + (d' + 1)) % L := by
                rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              simpa only [hmod] using hnext
          intro t
          apply Classical.byContradiction
          intro htne
          have hcontra := hiter_ne (L - t.val) t htne
          have hmod0 : (t.val + (L - t.val)) % L = 0 := by
            have : t.val + (L - t.val) = L := by have := t.isLt; omega
            rw [this, Nat.mod_self]
          simp only [hmod0] at hcontra
          exact hcontra h0
        · right
          have hprop : ∀ t : Fin L, σ (c t) ≠ c t → σ (c ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩) ≠ c ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
            intro t hne hnext
            have h1 : f (c t) = (σ (c t)).castSucc := hσ_com (c t) hne
            rw [hc_step t] at h1
            have h2 : σ (c t) = c ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simpa using congrArg Fin.val h1.symm)
            have h3 := hσ_bij (c t) (c ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩) (h2.trans hnext.symm)
            exact hrot_ne t ((hrot_c t).trans h3.symm)
          have hall_ne : ∀ (k : Nat) (hk : k < L), σ (c ⟨k, hk⟩) ≠ c ⟨k, hk⟩ := by
            intro k
            induction k with
            | zero => intro _; exact h0
            | succ k' ihk =>
              intro hk
              have h1 := hprop ⟨k', by omega⟩ (ihk (by omega))
              have hmod : (k' + 1) % L = k' + 1 := Nat.mod_eq_of_lt hk
              simpa only [hmod] using h1
          intro t
          have h1 := hσ_com (c t) (hall_ne t.val t.isLt)
          rw [hc_step t] at h1
          rw [hrot_c t]
          exact Fin.ext (by simpa using congrArg Fin.val h1.symm)
      -- Define involution `ι` on `bijs.filter (isCompat f)`:
      -- if `σ (c 0) = c 0` then `σ ∘ rot` (activates cycle `c`!), else replace `σ` by `id` on `c`!
      let ι : (Fin n → Fin n) → (Fin n → Fin n) := fun σ =>
        if σ (c ⟨0, by omega⟩) = c ⟨0, by omega⟩ then
          fun x => σ (rot x)
        else
          fun x =>
            match (finList L).find? (fun t => decide (c t = x)) with
            | some _ => x
            | none => σ x
      let Lcomp := bijs.filter (isCompat f)
      have hndL : Lcomp.Nodup := nodup_filter hndBijs (isCompat f)
      -- Helper: on any `σ ∈ Lcomp`, if `σ` fixes `c`, then `ι σ` activates `c` and preserves outside `c`;
      -- if `σ` activates `c`, then `ι σ` fixes `c` and preserves outside `c`!
      have hι_eval : ∀ σ ∈ Lcomp,
          (σ (c ⟨0, by omega⟩) = c ⟨0, by omega⟩ →
            (∀ t : Fin L, ι σ (c t) = rot (c t)) ∧
            (∀ x : Fin n, (∀ t : Fin L, c t ≠ x) → ι σ x = σ x)) ∧
          (σ (c ⟨0, by omega⟩) ≠ c ⟨0, by omega⟩ →
            (∀ t : Fin L, ι σ (c t) = c t) ∧
            (∀ x : Fin n, (∀ t : Fin L, c t ≠ x) → ι σ x = σ x)) := by
        intro σ hσ
        rcases hdich σ hσ with hfix | hact
        · refine ⟨fun _ => ⟨fun t => ?_, fun x hx => ?_⟩, fun hne => False.elim (hne (hfix _))⟩
          · dsimp only [ι]; simp only [hfix, ↓reduceIte, hrot_c t]
          · dsimp only [ι]; simp only [hfix, ↓reduceIte, hrot_out x hx]
        · have hne0 : σ (c ⟨0, by omega⟩) ≠ c ⟨0, by omega⟩ := by
            rw [hact]; exact hrot_ne _
          refine ⟨fun heq => False.elim (hne0 heq), fun _ => ⟨fun t => ?_, fun x hx => ?_⟩⟩
          · dsimp only [ι]; simp only [hne0, ↓reduceIte]
            cases hfind : (finList L).find? (fun s => decide (c s = c t)) with
            | none =>
              have hf' := List.find?_eq_none.mp hfind t (mem_finList t)
              exact False.elim (hf' (decide_eq_true rfl))
            | some _ => rfl
          · dsimp only [ι]; simp only [hne0, ↓reduceIte]
            cases hfind : (finList L).find? (fun s => decide (c s = x)) with
            | none => rfl
            | some s =>
              have hsf := List.find?_some hfind
              exact False.elim (hx s (of_decide_eq_true hsf))
      have hι_mem : ∀ σ ∈ Lcomp, ι σ ∈ Lcomp := by
        intro σ hσ
        have hσ_bij := (isBij_iff σ).mp (List.mem_filter.mp (List.mem_filter.mp hσ).1).2
        have hσ_com := (isCompat_iff f σ).mp (List.mem_filter.mp hσ).2
        have hσ_out_not_c : ∀ x : Fin n, (∀ t : Fin L, c t ≠ x) → ∀ s : Fin L, σ x ≠ c s := by
          intro x hx s heq
          rcases hdich σ hσ with hfix | hact
          · have := hσ_bij x (c s) (heq.trans (hfix s).symm)
            exact hx s this.symm
          · -- `c s = rot (c prev) = σ (c prev)`!
            let prev : Fin L := ⟨(s.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
            have hprev : rot (c prev) = c s := by
              rw [hrot_c]
              congr 1; apply Fin.ext
              dsimp only [prev]
              have hs := s.isLt
              by_cases hs0 : s.val = 0
              · rw [hs0]; simp [Nat.mod_eq_of_lt (by omega : L - 1 < L), Nat.sub_add_cancel (by omega : 1 ≤ L)]
              · have h1 : s.val + L - 1 = L + (s.val - 1) := by omega
                rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : s.val - 1 < L)]
                have h2 : s.val - 1 + 1 = s.val := by omega
                rw [h2, Nat.mod_eq_of_lt hs]
            have := hσ_bij x (c prev) (heq.trans (hprev.symm.trans (hact prev).symm))
            exact hx prev this.symm
        refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_allFuns _, (isBij_iff _).mpr ?_⟩, (isCompat_iff f _).mpr ?_⟩
        · -- `ι σ` is injective!
          intro x y hxy
          by_cases h0 : σ (c ⟨0, by omega⟩) = c ⟨0, by omega⟩
          · have hev := (hι_eval σ hσ).1 h0
            by_cases hx : ∃ t, c t = x <;> by_cases hy : ∃ s, c s = y
            · rcases hx with ⟨t, rfl⟩; rcases hy with ⟨s, rfl⟩
              rw [hev.1 t, hev.1 s, hrot_c t, hrot_c s] at hxy
              have hts := congrArg Fin.val (hcinj _ _ hxy)
              dsimp at hts
              have ht := t.isLt; have hs := s.isLt
              have heqv : t.val = s.val := by
                by_cases h1 : t.val + 1 < L <;> by_cases h2 : s.val + 1 < L
                · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hts; omega
                · have hs1 : s.val + 1 = L := by omega
                  rw [Nat.mod_eq_of_lt h1, hs1, Nat.mod_self] at hts; omega
                · have ht1 : t.val + 1 = L := by omega
                  rw [ht1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hts; omega
                · omega
              exact congrArg c (Fin.ext heqv)
            · rcases hx with ⟨t, rfl⟩
              rw [hev.1 t, hev.2 y (fun s hs => hy ⟨s, hs⟩), hrot_c t] at hxy
              exact False.elim (hσ_out_not_c y (fun s hs => hy ⟨s, hs⟩) _ hxy.symm)
            · rcases hy with ⟨s, rfl⟩
              rw [hev.2 x (fun t ht => hx ⟨t, ht⟩), hev.1 s, hrot_c s] at hxy
              exact False.elim (hσ_out_not_c x (fun t ht => hx ⟨t, ht⟩) _ hxy)
            · rw [hev.2 x (fun t ht => hx ⟨t, ht⟩), hev.2 y (fun s hs => hy ⟨s, hs⟩)] at hxy
              exact hσ_bij x y hxy
          · have hev := (hι_eval σ hσ).2 h0
            by_cases hx : ∃ t, c t = x <;> by_cases hy : ∃ s, c s = y
            · rcases hx with ⟨t, rfl⟩; rcases hy with ⟨s, rfl⟩
              rw [hev.1 t, hev.1 s] at hxy; exact hxy
            · rcases hx with ⟨t, rfl⟩
              rw [hev.1 t, hev.2 y (fun s hs => hy ⟨s, hs⟩)] at hxy
              exact False.elim (hσ_out_not_c y (fun s hs => hy ⟨s, hs⟩) t hxy.symm)
            · rcases hy with ⟨s, rfl⟩
              rw [hev.2 x (fun t ht => hx ⟨t, ht⟩), hev.1 s] at hxy
              exact False.elim (hσ_out_not_c x (fun t ht => hx ⟨t, ht⟩) s hxy)
            · rw [hev.2 x (fun t ht => hx ⟨t, ht⟩), hev.2 y (fun s hs => hy ⟨s, hs⟩)] at hxy
              exact hσ_bij x y hxy
        · -- `ι σ` is compatible with `f`!
          intro x hne
          by_cases h0 : σ (c ⟨0, by omega⟩) = c ⟨0, by omega⟩
          · have hev := (hι_eval σ hσ).1 h0
            by_cases hx : ∃ t, c t = x
            · rcases hx with ⟨t, rfl⟩
              rw [hev.1 t, hrot_c t, hc_step t]
            · rw [hev.2 x (fun t ht => hx ⟨t, ht⟩)] at hne ⊢
              exact hσ_com x hne
          · have hev := (hι_eval σ hσ).2 h0
            by_cases hx : ∃ t, c t = x
            · rcases hx with ⟨t, rfl⟩
              exact False.elim (hne (hev.1 t))
            · rw [hev.2 x (fun t ht => hx ⟨t, ht⟩)] at hne ⊢
              exact hσ_com x hne
      have hι_inv : ∀ σ ∈ Lcomp, ι (ι σ) = σ := by
        intro σ hσ
        have hmem' := hι_mem σ hσ
        funext x
        rcases hdich σ hσ with hfix | hact
        · have hev1 := (hι_eval σ hσ).1 (hfix _)
          have hne' : ι σ (c ⟨0, by omega⟩) ≠ c ⟨0, by omega⟩ := by rw [hev1.1]; exact hrot_ne _
          have hev2 := (hι_eval (ι σ) hmem').2 hne'
          by_cases hx : ∃ t, c t = x
          · rcases hx with ⟨t, rfl⟩; rw [hev2.1 t, hfix t]
          · rw [hev2.2 x (fun t ht => hx ⟨t, ht⟩), hev1.2 x (fun t ht => hx ⟨t, ht⟩)]
        · have hne0 : σ (c ⟨0, by omega⟩) ≠ c ⟨0, by omega⟩ := by rw [hact]; exact hrot_ne _
          have hev1 := (hι_eval σ hσ).2 hne0
          have hev2 := (hι_eval (ι σ) hmem').1 (hev1.1 _)
          by_cases hx : ∃ t, c t = x
          · rcases hx with ⟨t, rfl⟩; rw [hev2.1 t, hact t]
          · rw [hev2.2 x (fun t ht => hx ⟨t, ht⟩), hev1.2 x (fun t ht => hx ⟨t, ht⟩)]
      have hι_ne : ∀ σ ∈ Lcomp, ι σ ≠ σ := by
        intro σ hσ heq
        rcases hdich σ hσ with hfix | hact
        · have h1 := (hι_eval σ hσ).1 (hfix _) |>.1 ⟨0, by omega⟩
          rw [heq, hfix] at h1
          exact hrot_ne ⟨0, by omega⟩ h1.symm
        · have hne0 : σ (c ⟨0, by omega⟩) ≠ c ⟨0, by omega⟩ := by rw [hact]; exact hrot_ne _
          have h1 := (hι_eval σ hσ).2 hne0 |>.1 ⟨0, by omega⟩
          rw [heq] at h1
          exact hne0 h1
      -- Sign reversal! Compare `(funSign, nonFixedCount)` of `σ` and `ι σ`!
      have hι_neg : ∀ σ ∈ Lcomp, ι σ ≠ σ →
          CRing.mul (funSign (R := Int) (ι σ)) (signPow (R := Int) (nonFixedCount (ι σ))) =
          CRing.neg (CRing.mul (funSign (R := Int) σ) (signPow (R := Int) (nonFixedCount σ))) := by
        -- Helper: for any `τ ∈ Lcomp` fixing `c`, `ι τ = τ ∘ rot`, so:
        --   `funSign (ι τ) = (-1)^(L-1) * funSign τ` and `nonFixedCount (ι τ) = nonFixedCount τ + L`!
        have hfix_case : ∀ τ ∈ Lcomp, τ (c ⟨0, by omega⟩) = c ⟨0, by omega⟩ →
            CRing.mul (funSign (R := Int) (ι τ)) (signPow (R := Int) (nonFixedCount (ι τ))) =
            CRing.neg (CRing.mul (funSign (R := Int) τ) (signPow (R := Int) (nonFixedCount τ))) := by
          intro τ hτ hτ0
          have hτ_bij := (isBij_iff τ).mp (List.mem_filter.mp (List.mem_filter.mp hτ).1).2
          have hιτ_eq : ι τ = fun x => τ (rot x) := by
            funext x; dsimp only [ι]; simp only [hτ0, ↓reduceIte]
          have hfs : funSign (R := Int) (ι τ) = CRing.mul (signPow (R := Int) (L - 1)) (funSign (R := Int) τ) := by
            rw [hιτ_eq]
            exact funSign_cycle_shift τ hτ_bij L (by omega) c hcinj
          -- Count non-fixed points: `ι τ` agrees with `τ` outside `c`, and has `L` new non-fixed points on `c`!
          have hnf : nonFixedCount (ι τ) = nonFixedCount τ + L := by
            have hev := (hι_eval τ hτ).1 hτ0
            have hτfix : ∀ t : Fin L, τ (c t) = c t := by
              rcases hdich τ hτ with h1 | h2
              · exact h1
              · exact False.elim (hrot_ne ⟨0, by omega⟩ ((h2 ⟨0, by omega⟩).symm.trans hτ0))
            let A := (finList n).filter (fun x => decide (ι τ x ≠ x))
            let B1 := (finList n).filter (fun x => decide (τ x ≠ x))
            let B2 := (finList L).map c
            have hndA : A.Nodup := nodup_filter (nodup_finList n) _
            have hndB : (B1 ++ B2).Nodup := by
              rw [List.nodup_append]
              refine ⟨nodup_filter (nodup_finList n) _, nodup_map_inj (nodup_finList L) hcinj, ?_⟩
              intro x hx y hy heq
              subst heq
              rcases List.mem_map.mp hy with ⟨t, _, rfl⟩
              have hne := of_decide_eq_true (List.mem_filter.mp hx).2
              exact hne (hτfix t)
            have hlen : A.length = (B1 ++ B2).length := by
              apply length_eq_of_bij hndA hndB id id
              · intro x hx
                have hne := of_decide_eq_true (List.mem_filter.mp hx).2
                rw [List.mem_append]
                by_cases hxc : ∃ t : Fin L, c t = x
                · rcases hxc with ⟨t, rfl⟩
                  exact Or.inr (List.mem_map.mpr ⟨t, mem_finList t, rfl⟩)
                · left
                  refine List.mem_filter.mpr ⟨mem_finList x, decide_eq_true ?_⟩
                  rwa [hev.2 x (fun t ht => hxc ⟨t, ht⟩)] at hne
              · intro x hx
                rw [List.mem_append] at hx
                refine List.mem_filter.mpr ⟨mem_finList x, decide_eq_true ?_⟩
                rcases hx with hx1 | hx2
                · have hne := of_decide_eq_true (List.mem_filter.mp hx1).2
                  have hnotc : ∀ t : Fin L, c t ≠ x := fun t ht => hne (ht ▸ hτfix t)
                  change ι τ x ≠ x
                  rw [hev.2 x hnotc]; exact hne
                · rcases List.mem_map.mp hx2 with ⟨t, _, rfl⟩
                  change ι τ (c t) ≠ c t
                  rw [hev.1 t]; exact hrot_ne t
              · intro _ _; rfl
              · intro _ _; rfl
            change A.length = B1.length + L
            rw [hlen, List.length_append, List.length_map, length_finList]
          rw [hfs, hnf, signPow_add (nonFixedCount τ) L]
          have hsign_odd : CRing.mul (signPow (R := Int) (L - 1)) (signPow (R := Int) L) = -1 := by
            rw [← signPow_add]
            exact signPow_odd (by omega)
          calc CRing.mul (CRing.mul (signPow (R := Int) (L - 1)) (funSign (R := Int) τ))
                         (CRing.mul (signPow (R := Int) (nonFixedCount τ)) (signPow (R := Int) L))
              = CRing.mul (CRing.mul (signPow (R := Int) (L - 1)) (signPow (R := Int) L))
                          (CRing.mul (funSign (R := Int) τ) (signPow (R := Int) (nonFixedCount τ))) := by
                show ((signPow (L - 1) * funSign τ) * (signPow (nonFixedCount τ) * signPow L) : Int) =
                     (signPow (L - 1) * signPow L) * (funSign τ * signPow (nonFixedCount τ))
                rw [Int.mul_assoc, Int.mul_comm (signPow (nonFixedCount τ)) (signPow L),
                    ← Int.mul_assoc (funSign τ), Int.mul_comm (funSign τ) (signPow L),
                    Int.mul_assoc (signPow L), ← Int.mul_assoc]
            _ = CRing.neg (CRing.mul (funSign (R := Int) τ) (signPow (R := Int) (nonFixedCount τ))) := by
                rw [hsign_odd]; exact Int.neg_one_mul _
        intro σ hσ _
        by_cases h0 : σ (c ⟨0, by omega⟩) = c ⟨0, by omega⟩
        · exact hfix_case σ hσ h0
        · have h1 := hfix_case (ι σ) (hι_mem σ hσ) ((hι_eval σ hσ).2 h0 |>.1 ⟨0, by omega⟩)
          rw [hι_inv σ hσ] at h1
          have := congrArg CRing.neg h1
          rw [CRing.neg_neg] at this
          exact this.symm
      have hinner0 : listSum (R := Int) (Lcomp.map (fun σ =>
          CRing.mul (funSign (R := Int) σ) (signPow (R := Int) (nonFixedCount σ)))) = 0 := by
        rw [listSum_involution hndL ι hι_mem hι_inv _ hι_neg]
        have hnil : Lcomp.filter (fun σ => decide (ι σ = σ)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro σ hσ; simp [hι_ne σ hσ]
        rw [hnil]; rfl
      rw [hinner0]; exact Int.mul_zero _
  have hcombine : ∀ (l : List (Fin n → Fin (n + 1))),
      listSum (R := Int) (l.map (fun f =>
        CRing.mul (funWeight W f)
          (listSum (R := Int) ((bijs.filter (isCompat f)).map (fun σ =>
            CRing.mul (funSign (R := Int) σ) (signPow (R := Int) (nonFixedCount σ))))))) =
      listSum (R := Int) ((l.filter isArb).map (funWeight W)) := by
    intro l
    induction l with
    | nil => rfl
    | cons f fs ihf =>
      simp only [List.map_cons, listSum_cons, List.filter_cons]
      by_cases hf : isArb f = true
      · simp only [hf, ↓reduceIte, List.map_cons, listSum_cons, harb_one f hf, ihf]
        congr 1; exact Int.mul_one _
      · have hff : isArb f = false := by cases h : isArb f <;> simp_all
        simp only [hff, Bool.false_eq_true, ↓reduceIte, hnonarb_zero f hff, ihf]
        exact Int.zero_add _
  exact hcombine (allFuns n (n + 1))

/-! ### Immediate Corollaries: Simple Digraph Arborescence Count & Uniform Out-Degree Upper Bound -/

/-- Sum of `funWeight W f` over ALL `f ∈ allFuns n (n + 1)` equals the product of out-degrees! -/
theorem sum_all_funWeight {n : Nat} (W : Fin n → Fin (n + 1) → Nat) :
    listSum (R := Int) ((allFuns n (n + 1)).map (funWeight W)) =
    finProd (R := Int) (fun i : Fin n => finSum (R := Int) (fun t : Fin (n + 1) => (W i t : Int))) := by
  have hdist : ∀ (m d : Nat) (T : Fin m → Fin d → Int),
      finProd (R := Int) (fun i : Fin m => finSum (R := Int) (T i)) =
      listSum (R := Int) ((allFuns m d).map (fun f => finProd (R := Int) (fun i : Fin m => T i (f i)))) := by
    intro m d
    induction m with
    | zero => intro T; simp [finProd, allFuns, CRing.add_zero]
    | succ k ih =>
      intro T
      change CRing.mul (finProd (R := Int) (fun i : Fin k => finSum (R := Int) (T i.castSucc)))
                       (finSum (R := Int) (T (Fin.last k))) = _
      rw [ih (fun i => T i.castSucc), ← listSum_finList, listSum_map_mul_right]
      simp only [allFuns, List.map_map, prodList, listSum_flatMap]
      apply listSum_map_congr; intro f _
      rw [listSum_map_mul_left]
      apply listSum_map_congr; intro v _
      dsimp only [Function.comp_apply]
      change CRing.mul _ _ = CRing.mul (finProd (R := Int) (fun i : Fin k =>
        T i.castSucc (if h : i.val < k then f ⟨i.val, h⟩ else v)))
        (T (Fin.last k) (if h : (Fin.last k).val < k then f ⟨(Fin.last k).val, h⟩ else v))
      have hnot : ¬ ((Fin.last k).val < k) := by simp
      simp only [hnot, ↓reduceDIte]
      congr 1
      apply finProd_congr; intro i; simp [i.isLt]
  exact (hdist n (n + 1) (fun i t => (W i t : Int))).symm

theorem funWeight_nonneg {n : Nat} (W : Fin n → Fin (n + 1) → Nat) (f : Fin n → Fin (n + 1)) :
    0 ≤ funWeight W f := by
  have h : ∀ (k : Nat) (g : Fin k → Nat), (0 : Int) ≤ finProd (R := Int) (fun i => (g i : Int)) := by
    intro k
    induction k with
    | zero => intro _; exact Int.le_of_lt (by omega : (0 : Int) < 1)
    | succ m ihm =>
      intro g
      have h1 := ihm (fun i => g i.castSucc)
      have h2 : (0 : Int) ≤ (g (Fin.last m) : Int) := Int.natCast_nonneg _
      exact Int.mul_nonneg h1 h2
  exact h n (fun i => W i (f i))

theorem funWeight_pos_of_all_pos {n : Nat} (W : Fin n → Fin (n + 1) → Nat) (f : Fin n → Fin (n + 1))
    (hpos : ∀ i : Fin n, 0 < W i (f i)) : 0 < funWeight W f := by
  have h : ∀ (k : Nat) (g : Fin k → Nat), (∀ i, 0 < g i) → (0 : Int) < finProd (R := Int) (fun i => (g i : Int)) := by
    intro k
    induction k with
    | zero => intro _ _; exact (by omega : (0 : Int) < 1)
    | succ m ihm =>
      intro g hg
      have h1 := ihm (fun i => g i.castSucc) (fun i => hg i.castSucc)
      have h2 : (0 : Int) < (g (Fin.last m) : Int) := Int.natCast_pos.mpr (hg (Fin.last m))
      exact Int.mul_pos h1 h2
  exact h n (fun i => W i (f i)) hpos

/-- **Universal Upper Bound + Equality Characterization** for the Weighted Matrix-Tree Theorem:
    If every non-root vertex has total out-degree `d`, then:
    1. `0 ≤ det (outLaplacian W) ≤ d ^ n`,
    2. If every `f` with `funWeight W f > 0` is acyclic, then `det (outLaplacian W) = d ^ n`,
    3. If there exists `f` with `funWeight W f > 0` and `isArb f = false`, then `det (outLaplacian W) < d ^ n`. -/
theorem det_outLaplacian_le_pow {n : Nat} (d : Nat) (W : Fin n → Fin (n + 1) → Nat)
    (hloopless : ∀ i : Fin n, W i i.castSucc = 0)
    (hdeg : ∀ i : Fin n, finSum (R := Int) (fun t : Fin (n + 1) => (W i t : Int)) = (d : Int)) :
    0 ≤ det (outLaplacian W) ∧ det (outLaplacian W) ≤ (d : Int) ^ n := by
  rw [det_outLaplacian_eq_arb_sum W hloopless]
  have htot : listSum (R := Int) ((allFuns n (n + 1)).map (funWeight W)) = (d : Int) ^ n := by
    rw [sum_all_funWeight, finProd_congr hdeg, finProd_const, CRing.pow_int]
  rw [← htot]
  have hsplit : ∀ (l : List (Fin n → Fin (n + 1))),
      0 ≤ listSum (R := Int) ((l.filter isArb).map (funWeight W)) ∧
      listSum (R := Int) ((l.filter isArb).map (funWeight W)) ≤ listSum (R := Int) (l.map (funWeight W)) := by
    intro l
    induction l with
    | nil => exact ⟨Int.le_refl 0, Int.le_refl 0⟩
    | cons x xs ih =>
      have hw : 0 ≤ funWeight W x := funWeight_nonneg W x
      simp only [List.filter_cons, List.map_cons, listSum_cons]
      split
      · simp only [List.map_cons, listSum_cons]
        exact ⟨Int.add_nonneg hw ih.1, Int.add_le_add_left ih.2 _⟩
      · exact ⟨ih.1, Int.le_trans ih.2 (Int.le_add_of_nonneg_left hw)⟩
  exact hsplit (allFuns n (n + 1))

theorem det_outLaplacian_eq_pow_of_all_arb {n : Nat} (d : Nat) (W : Fin n → Fin (n + 1) → Nat)
    (hloopless : ∀ i : Fin n, W i i.castSucc = 0)
    (hdeg : ∀ i : Fin n, finSum (R := Int) (fun t : Fin (n + 1) => (W i t : Int)) = (d : Int))
    (hall : ∀ f : Fin n → Fin (n + 1), isArb f = false → funWeight W f = 0) :
    det (outLaplacian W) = (d : Int) ^ n := by
  rw [det_outLaplacian_eq_arb_sum W hloopless]
  have htot : listSum (R := Int) ((allFuns n (n + 1)).map (funWeight W)) = (d : Int) ^ n := by
    rw [sum_all_funWeight, finProd_congr hdeg, finProd_const, CRing.pow_int]
  rw [← htot]
  have hEq : ∀ (l : List (Fin n → Fin (n + 1))),
      listSum (R := Int) ((l.filter isArb).map (funWeight W)) = listSum (R := Int) (l.map (funWeight W)) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, List.map_cons, listSum_cons]
      cases hx : isArb x
      · simp only [Bool.false_eq_true, ↓reduceIte, hall x hx, ih]
        exact (Int.zero_add _).symm
      · simp only [↓reduceIte, List.map_cons, listSum_cons, ih]
  exact hEq (allFuns n (n + 1))

theorem det_outLaplacian_lt_pow_of_cycle {n : Nat} (d : Nat) (W : Fin n → Fin (n + 1) → Nat)
    (hloopless : ∀ i : Fin n, W i i.castSucc = 0)
    (hdeg : ∀ i : Fin n, finSum (R := Int) (fun t : Fin (n + 1) => (W i t : Int)) = (d : Int))
    (f0 : Fin n → Fin (n + 1)) (hcyc : isArb f0 = false) (hpos : 0 < funWeight W f0) :
    det (outLaplacian W) < (d : Int) ^ n := by
  rw [det_outLaplacian_eq_arb_sum W hloopless]
  have htot : listSum (R := Int) ((allFuns n (n + 1)).map (funWeight W)) = (d : Int) ^ n := by
    rw [sum_all_funWeight, finProd_congr hdeg, finProd_const, CRing.pow_int]
  rw [← htot]
  have hlt : ∀ (l : List (Fin n → Fin (n + 1))),
      f0 ∈ l →
      listSum (R := Int) ((l.filter isArb).map (funWeight W)) < listSum (R := Int) (l.map (funWeight W)) := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro hmem
      have hle_xs : listSum (R := Int) ((xs.filter isArb).map (funWeight W)) ≤
                    listSum (R := Int) (xs.map (funWeight W)) := by
        clear hmem ih
        induction xs with
        | nil => exact Int.le_refl 0
        | cons y ys ihy =>
          have hw := funWeight_nonneg W y
          simp only [List.filter_cons, List.map_cons, listSum_cons]
          split
          · simp only [List.map_cons, listSum_cons]; exact Int.add_le_add_left ihy _
          · exact Int.le_trans ihy (Int.le_add_of_nonneg_left hw)
      simp only [List.filter_cons, List.map_cons, listSum_cons]
      rcases List.mem_cons.mp hmem with rfl | hm'
      · simp only [hcyc, Bool.false_eq_true, ↓reduceIte]
        show listSum (R := Int) ((xs.filter isArb).map (funWeight W)) <
             funWeight W f0 + listSum (R := Int) (xs.map (funWeight W))
        omega
      · have ih' := ih hm'
        have hw := funWeight_nonneg W x
        split
        · simp only [List.map_cons, listSum_cons]
          show funWeight W x + listSum (R := Int) ((xs.filter isArb).map (funWeight W)) <
               funWeight W x + listSum (R := Int) (xs.map (funWeight W))
          omega
        · show listSum (R := Int) ((xs.filter isArb).map (funWeight W)) <
               funWeight W x + listSum (R := Int) (xs.map (funWeight W))
          omega
  exact hlt (allFuns n (n + 1)) (mem_allFuns f0)

end MatrixTree

end A400778

