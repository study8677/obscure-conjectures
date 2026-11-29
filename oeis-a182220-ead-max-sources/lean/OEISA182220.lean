/-
  Complete Lean 4 Formalization of OEIS A182220:
  Maximum Number of Sources in Extensional Acyclic Digraphs (EADs)
  and Complete Characterization of the Row Support of OEIS A182162.

  Standalone pure Lean 4 (zero external dependencies, zero `sorry`, zero custom axioms;
  uses only the standard Lean 4 core axioms `propext`, `Classical.choice`, `Quot.sound`).
-/

namespace OEISA182220

/-! ## 1. Basic Definitions: Simple Digraphs, Acyclicity, Extensionality, Sources -/

/-- A simple directed graph on `n` labeled vertices `Fin n` (no self-loops, no parallel edges). -/
structure Digraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ u : Fin n, adj u u = false

/-- Non-empty directed path from `u` to `v` in `G` (length ≥ 1). -/
inductive ReachPlus {n : Nat} (G : Digraph n) : Fin n → Fin n → Prop where
  | single {u v : Fin n} : G.adj u v = true → ReachPlus G u v
  | step {u v w : Fin n} : G.adj u v = true → ReachPlus G v w → ReachPlus G u w

theorem ReachPlus.trans {n : Nat} {G : Digraph n} {u v w : Fin n}
    (h1 : ReachPlus G u v) (h2 : ReachPlus G v w) : ReachPlus G u w := by
  induction h1 with
  | single h => exact ReachPlus.step h h2
  | step h _ ih => exact ReachPlus.step h (ih h2)

/-- `G` is acyclic (a DAG) iff no vertex has a non-empty directed path to itself. -/
def IsAcyclic {n : Nat} (G : Digraph n) : Prop :=
  ∀ u : Fin n, ¬ ReachPlus G u u

/-- `G` is extensional iff distinct vertices have distinct out-neighborhoods. -/
def IsExtensional {n : Nat} (G : Digraph n) : Prop :=
  ∀ u v : Fin n, (∀ w : Fin n, G.adj u w = G.adj v w) → u = v

/-- An extensional acyclic digraph (EAD). -/
def IsEAD {n : Nat} (G : Digraph n) : Prop :=
  IsAcyclic G ∧ IsExtensional G

/-- `v` is a source in `G` iff its in-degree is 0 (no vertex `u` has an edge `u → v`). -/
def isSource {n : Nat} (G : Digraph n) (v : Fin n) : Bool :=
  (List.finRange n).all (fun u => !G.adj u v)

theorem isSource_eq_true_iff {n : Nat} (G : Digraph n) (v : Fin n) :
    isSource G v = true ↔ ∀ u : Fin n, G.adj u v = false := by
  unfold isSource
  rw [List.all_eq_true]
  constructor
  · intro h u
    have hu := h u (List.mem_finRange u)
    cases hval : G.adj u v <;> simp_all
  · intro h u _
    simp [h u]

theorem isSource_eq_false_iff {n : Nat} (G : Digraph n) (v : Fin n) :
    isSource G v = false ↔ ∃ u : Fin n, G.adj u v = true := by
  unfold isSource
  rw [List.all_eq_false]
  constructor
  · rintro ⟨u, _, hu⟩
    cases hval : G.adj u v
    · simp [hval] at hu
    · exact ⟨u, hval⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, List.mem_finRange u, by simp [hu]⟩

/-- The number of sources in `G`. -/
def sourceCount {n : Nat} (G : Digraph n) : Nat :=
  ((List.finRange n).filter (isSource G)).length

/-- The closed-form formula for OEIS A182220: `a(1) = 1`, `a(n) = n - 1 - ⌊log₂(n - 1)⌋` for `n ≥ 2`. -/
def a182220Formula (n : Nat) : Nat :=
  if n ≤ 1 then n else n - 1 - Nat.log2 (n - 1)

/-! ## 2. Elementary List and Arithmetic Lemmas -/

private theorem nodup_length_le_of_subset [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
    have hnd_pair := List.nodup_cons.mp hnd
    have ha_mem : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x, x ∈ t → x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd_pair.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_length_le_of_subset hnd_pair.2 hsub'
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      have := List.length_erase_of_mem ha_mem
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha_mem
      omega
    simp only [List.length_cons]
    omega

private theorem nodup_map_of_inj_on {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x, x ∈ l → ∀ y, y ∈ l → f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: t, hnd, hinj => by
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨x, hxt, hfx⟩
      have heq := hinj x (List.mem_cons_of_mem a hxt) a (List.mem_cons_self ..) hfx
      exact ha (heq ▸ hxt)
    · exact nodup_map_of_inj_on ht (fun x hx y hy hxy =>
        hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)

private theorem nodup_getElem_inj :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = l[j]'hj → i = j
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | a :: t, hnd, 0, 0, _, _, _ => rfl
  | a :: t, hnd, 0, j + 1, _, hj, heq => by
    have ⟨ha, _⟩ := List.nodup_cons.mp hnd
    have hmem : a ∈ t := by
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      rw [heq]
      exact List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
    exact absurd hmem ha
  | a :: t, hnd, i + 1, 0, hi, _, heq => by
    have ⟨ha, _⟩ := List.nodup_cons.mp hnd
    have hmem : a ∈ t := by
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      rw [← heq]
      exact List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
    exact absurd hmem ha
  | a :: t, hnd, i + 1, j + 1, hi, hj, heq => by
    have ⟨_, ht⟩ := List.nodup_cons.mp hnd
    simp only [List.getElem_cons_succ] at heq
    exact congrArg Nat.succ (nodup_getElem_inj ht _ _ heq)

private theorem nodup_reverse_of : ∀ {l : List α}, l.Nodup → l.reverse.Nodup
  | [], _ => by simp
  | a :: t, hnd => by
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    rw [List.reverse_cons, List.nodup_append]
    refine ⟨nodup_reverse_of ht, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy; subst hxy
    exact ha (List.mem_reverse.mp hx)

private theorem filter_length_add_not (p : α → Bool) :
    ∀ (l : List α), (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | a :: t => by
    have ih := filter_length_add_not p t
    cases hp : p a <;> simp [List.filter, hp] <;> omega

private theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => simp [Nat.pow_succ]; omega

private theorem pow2_strictMono {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hb : 0 < 2 ^ b := pow2_pos b
    by_cases hab : a = b
    · subst hab; simp [Nat.pow_succ]; omega
    · have := ih (by omega)
      simp [Nat.pow_succ]; omega

private theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  by_cases hab : a = b
  · subst hab; exact Nat.le_refl _
  · exact Nat.le_of_lt (pow2_strictMono (by omega))

private theorem lt_of_pow2_lt {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge =>
    have := pow2_mono hge
    omega

private theorem succ_le_pow2 (k : Nat) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => simp [Nat.pow_succ]; omega

private theorem nat_log2_spec {m : Nat} (hm : 1 ≤ m) :
    2 ^ Nat.log2 m ≤ m ∧ m < 2 ^ (Nat.log2 m + 1) := by
  constructor
  · exact Nat.log2_self_le (by omega)
  · exact (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)

private theorem nat_log2_eq_of_bounds {m k : Nat} (hlo : 2 ^ k ≤ m) (hhi : m < 2 ^ (k + 1)) :
    Nat.log2 m = k := by
  have hm : 1 ≤ m := by
    have := pow2_pos k
    omega
  have ⟨h1, h2⟩ := nat_log2_spec hm
  have hle1 : k ≤ Nat.log2 m := by
    have : 2 ^ k < 2 ^ (Nat.log2 m + 1) := Nat.lt_of_le_of_lt hlo h2
    have := lt_of_pow2_lt this
    omega
  have hle2 : Nat.log2 m ≤ k := by
    have : 2 ^ Nat.log2 m < 2 ^ (k + 1) := Nat.lt_of_le_of_lt h1 hhi
    have := lt_of_pow2_lt this
    omega
  omega

private theorem pow2_sub_one_bit_lt {u v : Nat} (h : v < u) :
    (2 ^ u - 1) / 2 ^ v % 2 = 1 := by
  have hpos_v : 0 < 2 ^ v := pow2_pos v
  have hpos_uv : 0 < 2 ^ (u - v) := pow2_pos (u - v)
  have hsplit : 2 ^ u = 2 ^ (u - v) * 2 ^ v := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt h)]
  have hdiv : (2 ^ u - 1) / 2 ^ v = 2 ^ (u - v) - 1 := by
    have hmul : 2 ^ u - 1 = (2 ^ v - 1) + (2 ^ (u - v) - 1) * 2 ^ v := by
      have : (2 ^ (u - v) - 1) * 2 ^ v + 2 ^ v = 2 ^ (u - v) * 2 ^ v := by
        cases hq : 2 ^ (u - v) with
        | zero => omega
        | succ q => simp [Nat.succ_mul]
      omega
    rw [hmul, Nat.add_mul_div_right _ _ hpos_v]
    have hsmall : (2 ^ v - 1) / 2 ^ v = 0 := Nat.div_eq_of_lt (by omega)
    omega
  rw [hdiv]
  have huv : 1 ≤ u - v := by omega
  have h2dvd : 2 ∣ 2 ^ (u - v) := by
    cases hd : u - v with
    | zero => omega
    | succ d =>
      rw [Nat.pow_succ]
      exact ⟨2 ^ d, by omega⟩
  rcases h2dvd with ⟨q, hq⟩
  omega

private theorem pow2_sub_one_bit_ge {u v : Nat} (h : u ≤ v) :
    (2 ^ u - 1) / 2 ^ v % 2 = 0 := by
  have hle : 2 ^ u ≤ 2 ^ v := pow2_mono h
  have hpos : 0 < 2 ^ u := pow2_pos u
  have hdiv : (2 ^ u - 1) / 2 ^ v = 0 := Nat.div_eq_of_lt (by omega)
  rw [hdiv]

private theorem eq_of_bits_eq :
    ∀ {r a b : Nat}, a < 2 ^ r → b < 2 ^ r →
      (∀ j, j < r → a / 2 ^ j % 2 = b / 2 ^ j % 2) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | r + 1, a, b, ha, hb, hbits => by
    have h0 : a % 2 = b % 2 := by
      have := hbits 0 (Nat.zero_lt_succ r)
      simpa using this
    have ha' : a / 2 < 2 ^ r := by
      rw [Nat.pow_succ] at ha
      omega
    have hb' : b / 2 < 2 ^ r := by
      rw [Nat.pow_succ] at hb
      omega
    have hbits' : ∀ j, j < r → (a / 2) / 2 ^ j % 2 = (b / 2) / 2 ^ j % 2 := by
      intro j hj
      have hstep := hbits (j + 1) (Nat.succ_lt_succ hj)
      rw [Nat.pow_succ'] at hstep
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      exact hstep
    have hdiv : a / 2 = b / 2 := eq_of_bits_eq ha' hb' hbits'
    omega

/-! ## 3. Lower Bound on Sources in Any Nonempty DAG (`1 ≤ sourceCount G`) -/

/-- Constructively extract a predecessor of `v` when `isSource G v = false`. -/
private def findPred {n : Nat} (G : Digraph n) (v : Fin n) (v₀ : Fin n) : Fin n :=
  match (List.finRange n).find? (fun u => G.adj u v) with
  | some u => u
  | none => v₀

private theorem findPred_adj {n : Nat} (G : Digraph n) (v v₀ : Fin n)
    (hf : isSource G v = false) : G.adj (findPred G v v₀) v = true := by
  unfold findPred
  cases hfind : (List.finRange n).find? (fun u => G.adj u v) with
  | some u =>
    simpa using List.find?_some hfind
  | none =>
    exfalso
    rcases (isSource_eq_false_iff G v).mp hf with ⟨u, hu⟩
    have hfalse := List.find?_eq_none.mp hfind u (List.mem_finRange u)
    simp [hu] at hfalse

/-- Constructively find a duplicate pair `i < j` in a non-`Nodup` list. -/
private theorem exists_lt_getElem_eq_of_not_nodup [DecidableEq α] :
    ∀ {l : List α}, ¬ l.Nodup →
      ∃ (i j : Nat) (hi : i < l.length) (hj : j < l.length), i < j ∧ l[i]'hi = l[j]'hj
  | [], h => absurd List.nodup_nil h
  | a :: t, h => by
    by_cases hmem : a ∈ t
    · rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, heq⟩
      refine ⟨0, k + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hk, Nat.zero_lt_succ k, ?_⟩
      simp [heq]
    · have ht_not : ¬ t.Nodup := fun ht => h (List.nodup_cons.mpr ⟨hmem, ht⟩)
      rcases exists_lt_getElem_eq_of_not_nodup ht_not with ⟨i, j, hi, hj, hij, heq⟩
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj, Nat.succ_lt_succ hij, by simpa using heq⟩

private theorem exists_cycle_of_no_sources {n : Nat} (G : Digraph n)
    (hnosrc : ∀ v : Fin n, isSource G v = false) (v₀ : Fin n) :
    ∃ v : Fin n, ReachPlus G v v := by
  let step : Fin n → Fin n := fun v => findPred G v v₀
  have hstep : ∀ v : Fin n, G.adj (step v) v = true := fun v => findPred_adj G v v₀ (hnosrc v)
  let walk : Nat → Fin n := fun k => Nat.rec v₀ (fun _ prev => step prev) k
  have hwalk_edge : ∀ k : Nat, G.adj (walk (k + 1)) (walk k) = true := fun k => hstep (walk k)
  have hwalk_reach : ∀ {i j : Nat}, i < j → ReachPlus G (walk j) (walk i) := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases heq : i = j
      · subst heq
        exact ReachPlus.single (hwalk_edge i)
      · exact ReachPlus.step (hwalk_edge j) (ih (by omega))
  -- Pigeonhole on `walk 0, walk 1, ..., walk n` (length `n + 1` in `Fin n`).
  let seq : List (Fin n) := (List.range (n + 1)).map walk
  have hdup : ¬ seq.Nodup := by
    intro hnd
    have hlen := nodup_length_le_of_subset hnd (l₂ := List.finRange n) (fun x _ => List.mem_finRange x)
    simp [seq] at hlen
    omega
  rcases exists_lt_getElem_eq_of_not_nodup hdup with ⟨i, j, hi, hj, hij, heq⟩
  have hwalk_eq : walk i = walk j := by
    simpa [seq] using heq
  refine ⟨walk i, ?_⟩
  have hreach := hwalk_reach hij
  rw [← hwalk_eq] at hreach
  exact hreach

/-- Every acyclic digraph on `n ≥ 1` vertices has at least one source. -/
theorem sourceCount_pos_of_acyclic {n : Nat} (hn : 1 ≤ n) (G : Digraph n) (hA : IsAcyclic G) :
    1 ≤ sourceCount G := by
  cases hsc : sourceCount G with
  | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  | zero =>
    exfalso
    have hnosrc : ∀ v : Fin n, isSource G v = false := by
      intro v
      cases hv : isSource G v
      · rfl
      · exfalso
        have hmem : v ∈ (List.finRange n).filter (isSource G) := by
          rw [List.mem_filter]
          exact ⟨List.mem_finRange v, hv⟩
        have hpos : 0 < ((List.finRange n).filter (isSource G)).length :=
          List.length_pos_of_mem hmem
        unfold sourceCount at hsc
        omega
    rcases exists_cycle_of_no_sources G hnosrc ⟨0, by omega⟩ with ⟨v, hv⟩
    exact hA v hv

/-! ## 4. Upper Bound on Sources in Any Extensional Digraph (`sourceCount G ≤ a(n)`) -/

/-- Bitmask encoding of the restriction of `u`'s out-neighborhood to a list `L` of vertices. -/
private def maskOn {n : Nat} (G : Digraph n) (u : Fin n) : List (Fin n) → Nat
  | [] => 0
  | w :: ws => (if G.adj u w then 1 else 0) + 2 * maskOn G u ws

private theorem maskOn_lt {n : Nat} (G : Digraph n) (u : Fin n) :
    ∀ L : List (Fin n), maskOn G u L < 2 ^ L.length
  | [] => by simp [maskOn]
  | w :: ws => by
    have ih := maskOn_lt G u ws
    simp only [maskOn, List.length_cons, Nat.pow_succ]
    cases G.adj u w <;> simp <;> omega

private theorem adj_eq_of_maskOn_eq {n : Nat} (G : Digraph n) (u v : Fin n) :
    ∀ {L : List (Fin n)}, maskOn G u L = maskOn G v L → ∀ w, w ∈ L → G.adj u w = G.adj v w
  | [], _, _, hw => nomatch hw
  | a :: ws, heq, w, hw => by
    simp only [maskOn] at heq
    have ha_eq : G.adj u a = G.adj v a := by
      cases hu : G.adj u a <;> cases hv : G.adj v a <;> simp [hu, hv] at heq ⊢ <;> omega
    have htail : maskOn G u ws = maskOn G v ws := by
      rw [ha_eq] at heq
      omega
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact ha_eq
    · exact adj_eq_of_maskOn_eq G u v htail w hmem

/-- Fundamental extensionality bound: `n ≤ 2 ^ (n - sourceCount G)`. -/
theorem vertices_le_pow2_nonSources {n : Nat} (G : Digraph n) (hE : IsExtensional G) :
    n ≤ 2 ^ (n - sourceCount G) := by
  let R : List (Fin n) := (List.finRange n).filter (fun v => !isSource G v)
  have hsum : sourceCount G + R.length = n := by
    have := filter_length_add_not (isSource G) (List.finRange n)
    simpa [sourceCount, R] using this
  have hRlen : R.length = n - sourceCount G := by omega
  have hinj : ∀ u v : Fin n, maskOn G u R = maskOn G v R → u = v := by
    intro u v hmask
    apply hE u v
    intro w
    cases hs : isSource G w
    · have hwR : w ∈ R := by
        rw [List.mem_filter]
        exact ⟨List.mem_finRange w, by simp [hs]⟩
      exact adj_eq_of_maskOn_eq G u v hmask w hwR
    · have hall := (isSource_eq_true_iff G w).mp hs
      rw [hall u, hall v]
  have hnd : ((List.finRange n).map (fun u => maskOn G u R)).Nodup :=
    nodup_map_of_inj_on (List.nodup_finRange n) (fun u _ v _ heq => hinj u v heq)
  have hsub : ∀ x, x ∈ (List.finRange n).map (fun u => maskOn G u R) → x ∈ List.range (2 ^ R.length) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
    exact List.mem_range.mpr (maskOn_lt G u R)
  have hle := nodup_length_le_of_subset hnd hsub
  simp only [List.length_map, List.length_finRange, List.length_range] at hle
  rw [← hRlen]
  exact hle

/-- Upper bound theorem: every extensional digraph on `n ≥ 1` vertices has at most `a(n)` sources. -/
theorem sourceCount_le_of_extensional {n : Nat} (hn : 1 ≤ n) (G : Digraph n) (hE : IsExtensional G) :
    sourceCount G ≤ a182220Formula n := by
  by_cases hn1 : n = 1
  · subst hn1
    have hle : sourceCount G ≤ (List.finRange 1).length := List.length_filter_le _ _
    simpa [a182220Formula] using hle
  · have hn2 : 2 ≤ n := by omega
    have hbound := vertices_le_pow2_nonSources G hE
    have hlog := (nat_log2_spec (m := n - 1) (by omega)).1
    have hlt_pow : 2 ^ Nat.log2 (n - 1) < 2 ^ (n - sourceCount G) := by omega
    have hlt_exp : Nat.log2 (n - 1) < n - sourceCount G := lt_of_pow2_lt hlt_pow
    unfold a182220Formula
    have hnotle : ¬ (n ≤ 1) := by omega
    simp only [hnotle, ↓reduceIte]
    omega

/-! ## 5. Explicit Construction of an EAD with Any `k` Sources (`1 ≤ k ≤ a(n)`) -/

private def prefixMasks (r : Nat) : List Nat :=
  (List.range r).map (fun i => 2 ^ i - 1)

private def availMasks (r : Nat) : List Nat :=
  (List.range (2 ^ r)).reverse.filter (fun x => !(prefixMasks r).contains x)

private def allMasks (r : Nat) : List Nat :=
  prefixMasks r ++ availMasks r

private theorem mem_prefixMasks_iff {r x : Nat} :
    x ∈ prefixMasks r ↔ ∃ i, i < r ∧ x = 2 ^ i - 1 := by
  unfold prefixMasks
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, List.mem_range.mp hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, List.mem_range.mpr hi, rfl⟩

private theorem prefixMasks_nodup (r : Nat) : (prefixMasks r).Nodup := by
  unfold prefixMasks
  refine nodup_map_of_inj_on List.nodup_range ?_
  intro i _ j _ heq
  have hi : 0 < 2 ^ i := pow2_pos i
  have hj : 0 < 2 ^ j := pow2_pos j
  have hpow : 2 ^ i = 2 ^ j := by omega
  by_cases hlt : i < j
  · have := pow2_strictMono hlt; omega
  · by_cases hgt : j < i
    · have := pow2_strictMono hgt; omega
    · omega

private theorem prefixMasks_lt {r x : Nat} (hx : x ∈ prefixMasks r) : x < 2 ^ r := by
  rcases mem_prefixMasks_iff.mp hx with ⟨i, hi, rfl⟩
  have := pow2_strictMono hi
  have := pow2_pos i
  omega

private theorem availMasks_nodup (r : Nat) : (availMasks r).Nodup := by
  unfold availMasks
  exact (nodup_reverse_of List.nodup_range).filter _

private theorem mem_availMasks_iff {r x : Nat} :
    x ∈ availMasks r ↔ x < 2 ^ r ∧ x ∉ prefixMasks r := by
  unfold availMasks
  rw [List.mem_filter, List.mem_reverse, List.mem_range]
  simp

private theorem allMasks_nodup (r : Nat) : (allMasks r).Nodup := by
  unfold allMasks
  rw [List.nodup_append]
  refine ⟨prefixMasks_nodup r, availMasks_nodup r, ?_⟩
  intro a ha b hb hab
  subst hab
  exact (mem_availMasks_iff.mp hb).2 ha

private theorem allMasks_mem_iff {r x : Nat} :
    x ∈ allMasks r ↔ x < 2 ^ r := by
  unfold allMasks
  rw [List.mem_append]
  constructor
  · rintro (h | h)
    · exact prefixMasks_lt h
    · exact (mem_availMasks_iff.mp h).1
  · intro hx
    by_cases hp : x ∈ prefixMasks r
    · exact Or.inl hp
    · exact Or.inr (mem_availMasks_iff.mpr ⟨hx, hp⟩)

private theorem allMasks_length (r : Nat) : (allMasks r).length = 2 ^ r := by
  have hle1 : (allMasks r).length ≤ (List.range (2 ^ r)).length :=
    nodup_length_le_of_subset (allMasks_nodup r) (fun x hx => List.mem_range.mpr (allMasks_mem_iff.mp hx))
  have hle2 : (List.range (2 ^ r)).length ≤ (allMasks r).length :=
    nodup_length_le_of_subset List.nodup_range (fun x hx => allMasks_mem_iff.mpr (List.mem_range.mp hx))
  simp only [List.length_range] at hle1 hle2
  omega

private theorem allMasks_get_lt {r i : Nat} (hi : i < r) (hlt : i < (allMasks r).length) :
    (allMasks r)[i]'hlt = 2 ^ i - 1 := by
  have hplen : i < (prefixMasks r).length := by simp [prefixMasks, hi]
  simp only [allMasks] at hlt ⊢
  rw [List.getElem_append_left hplen]
  simp [prefixMasks]

private theorem full_mask_not_mem_prefixMasks (r : Nat) : 2 ^ r - 1 ∉ prefixMasks r := by
  intro hmem
  rcases mem_prefixMasks_iff.mp hmem with ⟨i, hi, heq⟩
  have hlt := pow2_strictMono hi
  have hpi := pow2_pos i
  omega

private theorem availMasks_head {r : Nat} (_hr : 1 ≤ r) :
    ∃ tail, availMasks r = (2 ^ r - 1) :: tail := by
  have hpos : 0 < 2 ^ r := pow2_pos r
  have hsplit : 2 ^ r = (2 ^ r - 1) + 1 := by omega
  have hrev : (List.range (2 ^ r)).reverse = (2 ^ r - 1) :: (List.range (2 ^ r - 1)).reverse := by
    conv => lhs; rw [hsplit, List.range_succ, List.reverse_append]
    rfl
  unfold availMasks
  rw [hrev, List.filter_cons]
  have hnot : 2 ^ r - 1 ∉ prefixMasks r := full_mask_not_mem_prefixMasks r
  simp [hnot]

private theorem allMasks_get_r {r : Nat} (hr : 1 ≤ r) (hlt : r < (allMasks r).length) :
    (allMasks r)[r]'hlt = 2 ^ r - 1 := by
  rcases availMasks_head hr with ⟨tail, htail⟩
  have hplen : (prefixMasks r).length = r := by simp [prefixMasks]
  have hge : (prefixMasks r).length ≤ r := by omega
  simp only [allMasks] at hlt ⊢
  rw [List.getElem_append_right hge]
  have hidx : r - (prefixMasks r).length = 0 := by omega
  simp [hidx, htail]

/-- Explicit EAD construction on `n` vertices with `r` non-sources and `n - r` sources,
    valid whenever `1 ≤ r < n ≤ 2 ^ r`. -/
private def constructedDigraph (n r : Nat) (_hr1 : 1 ≤ r) (_hrn : r < n) (hn2r : n ≤ 2 ^ r) :
    Digraph n where
  adj u v :=
    decide (v.val < r) &&
    (((allMasks r)[u.val]'(by rw [allMasks_length]; omega)) / (2 ^ v.val) % 2 == 1)
  loopless u := by
    by_cases hur : u.val < r
    · have hmask : (allMasks r)[u.val]'(by rw [allMasks_length]; omega) = 2 ^ u.val - 1 :=
        allMasks_get_lt hur _
      have hbit : (2 ^ u.val - 1) / (2 ^ u.val) % 2 = 0 := pow2_sub_one_bit_ge (Nat.le_refl _)
      simp [hur, hmask, hbit]
    · simp [hur]

private theorem constructedDigraph_edge_lt {n r : Nat} (hr1 : 1 ≤ r) (hrn : r < n) (hn2r : n ≤ 2 ^ r)
    {u v : Fin n} (h : (constructedDigraph n r hr1 hrn hn2r).adj u v = true) :
    v.val < u.val := by
  simp only [constructedDigraph, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨hvr, hbit⟩
  by_cases hur : u.val < r
  · have hmask : (allMasks r)[u.val]'(by rw [allMasks_length]; omega) = 2 ^ u.val - 1 :=
      allMasks_get_lt hur _
    rw [hmask] at hbit
    cases Nat.lt_or_ge v.val u.val with
    | inl hlt => exact hlt
    | inr hle =>
      have h0 := pow2_sub_one_bit_ge hle
      omega
  · omega

private theorem constructedDigraph_acyclic {n r : Nat} (hr1 : 1 ≤ r) (hrn : r < n) (hn2r : n ≤ 2 ^ r) :
    IsAcyclic (constructedDigraph n r hr1 hrn hn2r) := by
  have hreach_lt : ∀ {u v : Fin n},
      ReachPlus (constructedDigraph n r hr1 hrn hn2r) u v → v.val < u.val := by
    intro u v hp
    induction hp with
    | single h => exact constructedDigraph_edge_lt hr1 hrn hn2r h
    | step h _ ih =>
      have h1 := constructedDigraph_edge_lt hr1 hrn hn2r h
      omega
  intro u hcyc
  have := hreach_lt hcyc
  omega

private theorem constructedDigraph_extensional {n r : Nat} (hr1 : 1 ≤ r) (hrn : r < n) (hn2r : n ≤ 2 ^ r) :
    IsExtensional (constructedDigraph n r hr1 hrn hn2r) := by
  intro u v hadj
  have hu_len : u.val < (allMasks r).length := by rw [allMasks_length]; omega
  have hv_len : v.val < (allMasks r).length := by rw [allMasks_length]; omega
  have hu_lt : (allMasks r)[u.val]'hu_len < 2 ^ r :=
    allMasks_mem_iff.mp (List.getElem_mem hu_len)
  have hv_lt : (allMasks r)[v.val]'hv_len < 2 ^ r :=
    allMasks_mem_iff.mp (List.getElem_mem hv_len)
  have hbits : ∀ j, j < r →
      ((allMasks r)[u.val]'hu_len) / 2 ^ j % 2 = ((allMasks r)[v.val]'hv_len) / 2 ^ j % 2 := by
    intro j hj
    have hw := hadj ⟨j, by omega⟩
    simp only [constructedDigraph, hj, decide_true, Bool.true_and] at hw
    have ha2 : ((allMasks r)[u.val]'hu_len) / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by decide)
    have hb2 : ((allMasks r)[v.val]'hv_len) / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by decide)
    cases hbeq : (((allMasks r)[u.val]'hu_len) / 2 ^ j % 2 == 1)
    · rw [hbeq] at hw
      have ha0 : ((allMasks r)[u.val]'hu_len) / 2 ^ j % 2 ≠ 1 := by simpa using hbeq
      have hb0 : ((allMasks r)[v.val]'hv_len) / 2 ^ j % 2 ≠ 1 := by simpa using hw.symm
      omega
    · rw [hbeq] at hw
      have ha1 : ((allMasks r)[u.val]'hu_len) / 2 ^ j % 2 = 1 := by simpa using hbeq
      have hb1 : ((allMasks r)[v.val]'hv_len) / 2 ^ j % 2 = 1 := by simpa using hw.symm
      omega
  have hmask_eq : (allMasks r)[u.val]'hu_len = (allMasks r)[v.val]'hv_len :=
    eq_of_bits_eq hu_lt hv_lt hbits
  have hval_eq : u.val = v.val :=
    nodup_getElem_inj (allMasks_nodup r) hu_len hv_len hmask_eq
  exact Fin.ext hval_eq

private theorem constructedDigraph_isSource {n r : Nat} (hr1 : 1 ≤ r) (hrn : r < n) (hn2r : n ≤ 2 ^ r)
    (v : Fin n) :
    isSource (constructedDigraph n r hr1 hrn hn2r) v = decide (r ≤ v.val) := by
  by_cases hvr : v.val < r
  · have hge : ¬ (r ≤ v.val) := by omega
    simp only [hge, decide_false]
    rw [isSource_eq_false_iff]
    refine ⟨⟨r, hrn⟩, ?_⟩
    have hr_len : r < (allMasks r).length := by rw [allMasks_length]; omega
    have hmask : (allMasks r)[r]'hr_len = 2 ^ r - 1 := allMasks_get_r hr1 hr_len
    have hbit : (2 ^ r - 1) / 2 ^ v.val % 2 = 1 := pow2_sub_one_bit_lt hvr
    simp [constructedDigraph, hvr, hmask, hbit]
  · have hge : r ≤ v.val := by omega
    simp only [hge, decide_true]
    rw [isSource_eq_true_iff]
    intro u
    simp [constructedDigraph, hvr]

private theorem map_finRange_val (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private theorem range_filter_ge_length (n r : Nat) (hrn : r ≤ n) :
    ((List.range n).filter (fun x => decide (r ≤ x))).length = n - r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hle : r ≤ n
    · have := ih hle
      simp [List.filter, hle]
      omega
    · have heq : r = n + 1 := by omega
      subst heq
      have hzero : ((List.range n).filter (fun x => decide (n + 1 ≤ x))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx
        have hxn := List.mem_range.mp hx
        simp; omega
      have hnot : ¬ (n + 1 ≤ n) := by omega
      simp [List.filter, hzero, hnot]

private theorem finRange_filter_ge_length (n r : Nat) (hrn : r ≤ n) :
    ((List.finRange n).filter (fun v : Fin n => decide (r ≤ v.val))).length = n - r := by
  have hmap : ((List.finRange n).filter (fun v : Fin n => decide (r ≤ v.val))).map Fin.val =
      (List.range n).filter (fun x => decide (r ≤ x)) := by
    have hcomp : (fun v : Fin n => decide (r ≤ v.val)) = (fun x => decide (r ≤ x)) ∘ Fin.val := rfl
    rw [hcomp, ← List.filter_map, map_finRange_val]
  have hlen1 : ((List.finRange n).filter (fun v : Fin n => decide (r ≤ v.val))).length =
      ((List.range n).filter (fun x => decide (r ≤ x))).length := by
    rw [← List.length_map (f := Fin.val), hmap]
  rw [hlen1]
  exact range_filter_ge_length n r hrn

private theorem constructedDigraph_sourceCount {n r : Nat} (hr1 : 1 ≤ r) (hrn : r < n) (hn2r : n ≤ 2 ^ r) :
    sourceCount (constructedDigraph n r hr1 hrn hn2r) = n - r := by
  unfold sourceCount
  have hfn : isSource (constructedDigraph n r hr1 hrn hn2r) = fun v : Fin n => decide (r ≤ v.val) := by
    funext v
    exact constructedDigraph_isSource hr1 hrn hn2r v
  rw [hfn]
  exact finRange_filter_ge_length n r (Nat.le_of_lt hrn)

/-- Existence theorem: for every `n ≥ 1` and every `k` with `1 ≤ k ≤ a(n)`,
    there exists an EAD on `Fin n` with exactly `k` sources. -/
theorem exists_ead_with_sources {n k : Nat} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hka : k ≤ a182220Formula n) :
    ∃ G : Digraph n, IsEAD G ∧ sourceCount G = k := by
  by_cases hn1 : n = 1
  · subst hn1
    have hk : k = 1 := by simp [a182220Formula] at hka; omega
    subst hk
    let G0 : Digraph 1 := { adj := fun _ _ => false, loopless := fun _ => rfl }
    refine ⟨G0, ⟨?_, ?_⟩, ?_⟩
    · intro u hp
      cases hp with
      | single h => exact Bool.noConfusion h
      | step h _ => exact Bool.noConfusion h
    · intro u v _
      exact Fin.ext (by omega)
    · decide
  · have hn2 : 2 ≤ n := by omega
    unfold a182220Formula at hka
    have hnotle : ¬ (n ≤ 1) := by omega
    simp only [hnotle, ↓reduceIte] at hka
    let r := n - k
    have hr_ge : Nat.log2 (n - 1) + 1 ≤ r := by
      have h1 : Nat.log2 (n - 1) + 1 ≤ n - 1 := by
        have hspec := (nat_log2_spec (m := n - 1) (by omega)).1
        have hlin := succ_le_pow2 (Nat.log2 (n - 1))
        omega
      omega
    have hr1 : 1 ≤ r := by omega
    have hrn : r < n := by omega
    have hn2r : n ≤ 2 ^ r := by
      have hhi := (nat_log2_spec (m := n - 1) (by omega)).2
      have hmono := pow2_mono hr_ge
      omega
    refine ⟨constructedDigraph n r hr1 hrn hn2r,
      ⟨constructedDigraph_acyclic hr1 hrn hn2r, constructedDigraph_extensional hr1 hrn hn2r⟩, ?_⟩
    rw [constructedDigraph_sourceCount hr1 hrn hn2r]
    omega

/-! ## 6. Main Theorems: OEIS A182220 and Row Support of OEIS A182162 -/

/-- **Complete Characterization of Realizable Source Counts (Row Support of OEIS A182162)**:
    For every `n ≥ 1` and `k : Nat`, there exists an extensional acyclic digraph on `n` vertices
    with exactly `k` sources if and only if `1 ≤ k ≤ a(n)`. -/
theorem realizable_sourceCount_iff {n k : Nat} (hn : 1 ≤ n) :
    (∃ G : Digraph n, IsEAD G ∧ sourceCount G = k) ↔
    (1 ≤ k ∧ k ≤ a182220Formula n) := by
  constructor
  · rintro ⟨G, ⟨hA, hE⟩, rfl⟩
    exact ⟨sourceCount_pos_of_acyclic hn G hA, sourceCount_le_of_extensional hn G hE⟩
  · rintro ⟨hk1, hka⟩
    exact exists_ead_with_sources hn hk1 hka

/-- `a182220Formula n ≥ 1` for all `n ≥ 1`. -/
theorem a182220Formula_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ a182220Formula n := by
  by_cases hn1 : n = 1
  · subst hn1; decide
  · unfold a182220Formula
    have hnotle : ¬ (n ≤ 1) := by omega
    simp only [hnotle, ↓reduceIte]
    have hspec := (nat_log2_spec (m := n - 1) (by omega)).1
    have hlin := succ_le_pow2 (Nat.log2 (n - 1))
    omega

/-- **Main Theorem (OEIS A182220)**:
    For every `n ≥ 1`, `a(n) = a182220Formula n` is the exact maximum number of sources
    in an extensional acyclic digraph on `n` labeled vertices:
    (1) There exists an EAD on `Fin n` with `a(n)` sources, and
    (2) Every EAD on `Fin n` has at most `a(n)` sources. -/
theorem a182220_max_sources {n : Nat} (hn : 1 ≤ n) :
    (∃ G : Digraph n, IsEAD G ∧ sourceCount G = a182220Formula n) ∧
    (∀ G : Digraph n, IsEAD G → sourceCount G ≤ a182220Formula n) := by
  constructor
  · exact exists_ead_with_sources hn (a182220Formula_pos hn) (Nat.le_refl _)
  · intro G ⟨_, hE⟩
    exact sourceCount_le_of_extensional hn G hE

/-- Explicit formula at `n = 1`: `a(1) = 1`. -/
theorem a182220_at_one : a182220Formula 1 = 1 := rfl

/-- **Antti Karttunen's Conjecture (Aug 17, 2013)** (holds for all `n ≥ 2`, hence all `n ≥ 3`):
    `a(n) = n - 1 - ⌊log₂(n - 1)⌋`. -/
theorem a182220_karttunen {n : Nat} (hn : 2 ≤ n) :
    a182220Formula n = n - 1 - Nat.log2 (n - 1) := by
  unfold a182220Formula
  have hnotle : ¬ (n ≤ 1) := by omega
  simp [hnotle]

/-! ## 7. Formal Verification of All Other OEIS A182220 Conjectured Formulas -/

/-- Decidable predicate: `k` is a power of 2 (`∃ j, k = 2 ^ j`). -/
def isPow2Bool (k : Nat) : Bool :=
  if k == 0 then false else decide (2 ^ Nat.log2 k = k)

theorem isPow2Bool_eq_true_iff {k : Nat} : isPow2Bool k = true ↔ ∃ j : Nat, k = 2 ^ j := by
  unfold isPow2Bool
  by_cases hk : k = 0
  · subst hk
    simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
    intro j hj
    have := pow2_pos j
    omega
  · have hbeq : (k == 0) = false := beq_false_of_ne hk
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨Nat.log2 k, h.symm⟩
    · rintro ⟨j, rfl⟩
      have hlog : Nat.log2 (2 ^ j) = j :=
        nat_log2_eq_of_bounds (Nat.le_refl _) (pow2_strictMono (Nat.lt_succ_self j))
      rw [hlog]

/-- Helper: count of powers of 2 in `{0, 1, ..., m}` (for `m ≥ 1`) equals `Nat.log2 m + 1`. -/
private theorem count_pow2_upto :
    ∀ m : Nat, 1 ≤ m → ((List.range (m + 1)).map (fun k => if isPow2Bool k then 1 else 0)).sum = Nat.log2 m + 1
  | 0, hm => by omega
  | 1, _ => by decide
  | m + 2, _ => by
    have ih := count_pow2_upto (m + 1) (by omega)
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [ih]
    have h1 := nat_log2_spec (m := m + 1) (by omega)
    by_cases hp : isPow2Bool (m + 2) = true
    · simp only [hp, ↓reduceIte]
      rcases isPow2Bool_eq_true_iff.mp hp with ⟨j, hj⟩
      have hlog_m2 : Nat.log2 (m + 2) = j := by
        rw [hj]
        exact nat_log2_eq_of_bounds (Nat.le_refl _) (pow2_strictMono (Nat.lt_succ_self j))
      cases j with
      | zero => simp at hj
      | succ j' =>
        have hlog_m1 : Nat.log2 (m + 1) = j' := by
          apply nat_log2_eq_of_bounds
          · have : 2 ^ (j' + 1) = 2 ^ j' * 2 := Nat.pow_succ 2 j'
            have : 0 < 2 ^ j' := pow2_pos j'
            omega
          · omega
        omega
    · simp [hp]
      have hne : m + 2 ≠ 2 ^ (Nat.log2 (m + 1) + 1) := by
        intro heq
        exact hp (isPow2Bool_eq_true_iff.mpr ⟨Nat.log2 (m + 1) + 1, heq⟩)
      have hlog_eq : Nat.log2 (m + 2) = Nat.log2 (m + 1) :=
        nat_log2_eq_of_bounds (by omega) (by omega)
      omega

private theorem map_sum_complement (f : Nat → Bool) :
    ∀ L : List Nat,
      (L.map (fun k => if f k then 1 else 0)).sum +
      (L.map (fun k => if f k then 0 else 1)).sum = L.length
  | [] => rfl
  | a :: t => by
    have ih := map_sum_complement f t
    cases hf : f a <;> simp [hf] <;> omega

/-- **Omar E. Pol's Conjecture (Sep 30, 2021)**:
    `a(n)` is the number of non-powers of 2 in `{0, 1, ..., n - 1}` (partial sums of A347523). -/
def a347523 (k : Nat) : Nat := if isPow2Bool k then 0 else 1

theorem a182220_pol {n : Nat} (hn : 1 ≤ n) :
    a182220Formula n = ((List.range n).map a347523).sum := by
  by_cases hn1 : n = 1
  · subst hn1; decide
  · have hcomp := map_sum_complement isPow2Bool (List.range n)
    rw [List.length_range] at hcomp
    have hpow := count_pow2_upto (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at hpow
    rw [a182220_karttunen (by omega)]
    unfold a347523
    omega

/-- **Paul Barry's Conjecture (Mar 07, 2017)**:
    `a(n) = n - ∑_{k=0}^{n-2} A036987(k)`, where `A036987(k) = 1` iff `k + 1` is a power of 2. -/
def a036987 (k : Nat) : Nat := if isPow2Bool (k + 1) then 1 else 0

theorem a182220_barry {n : Nat} (hn : 1 ≤ n) :
    a182220Formula n = n - ((List.range (n - 1)).map a036987).sum := by
  by_cases hn1 : n = 1
  · subst hn1; decide
  · have hshift : ∀ m : Nat,
        ((List.range (m + 1)).map (fun k => if isPow2Bool k then 1 else 0)).sum =
        ((List.range m).map a036987).sum := by
      intro m
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      have h0 : (if isPow2Bool 0 = true then 1 else 0) = 0 := by decide
      rw [h0, Nat.zero_add]
      rfl
    have hpow := count_pow2_upto (n - 1) (by omega)
    rw [hshift (n - 1)] at hpow
    rw [a182220_karttunen (by omega)]
    omega

/-- **Wesley Ivan Hurt's Conjecture (Feb 02, 2014)**:
    `a(1) = 1`, and for `n > 1`, `a(n) = n - 1 - ∑_{i=1}^{n} sign(⌊(n - 1) / 2^i⌋)`. -/
def hurtSum (n : Nat) : Nat :=
  ((List.range n).map (fun i => if 0 < (n - 1) / 2 ^ (i + 1) then 1 else 0)).sum

private theorem hurtSum_prefix (m : Nat) (hm : 1 ≤ m) :
    ∀ t : Nat, t ≤ Nat.log2 m →
      ((List.range t).map (fun i => if 0 < m / 2 ^ (i + 1) then 1 else 0)).sum = t
  | 0, _ => rfl
  | t + 1, ht => by
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hle_pow : 2 ^ (t + 1) ≤ m :=
      Nat.le_trans (pow2_mono ht) (nat_log2_spec hm).1
    have hdiv_pos : 0 < m / 2 ^ (t + 1) :=
      Nat.div_pos hle_pow (pow2_pos (t + 1))
    rw [hurtSum_prefix m hm t (by omega)]
    simp [hdiv_pos]

private theorem hurtSum_aux (m : Nat) (hm : 1 ≤ m) :
    ∀ k : Nat, Nat.log2 m ≤ k →
      ((List.range k).map (fun i => if 0 < m / 2 ^ (i + 1) then 1 else 0)).sum = Nat.log2 m := by
  intro k hk
  induction k with
  | zero =>
    have h0 : Nat.log2 m = 0 := by omega
    simp [h0]
  | succ k ih =>
    by_cases heq : Nat.log2 m = k + 1
    · rw [← heq]
      exact hurtSum_prefix m hm (Nat.log2 m) (Nat.le_refl _)
    · have hle : Nat.log2 m ≤ k := by omega
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have hhi : m < 2 ^ (k + 1) :=
        Nat.lt_of_lt_of_le (nat_log2_spec hm).2 (pow2_mono (by omega))
      have hlast : m / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt hhi
      rw [ih hle, hlast]
      simp

theorem a182220_hurt {n : Nat} (hn : 2 ≤ n) :
    a182220Formula n = n - 1 - hurtSum n := by
  have hlog_le : Nat.log2 (n - 1) ≤ n := by
    have h1 := (nat_log2_spec (m := n - 1) (by omega)).1
    have h2 := succ_le_pow2 (Nat.log2 (n - 1))
    omega
  have hs := hurtSum_aux (n - 1) (by omega) n hlog_le
  unfold hurtSum
  rw [hs, a182220_karttunen hn]

/-- **Yuchun Ji's Conjecture (Mar 22, 2021) — Arithmetic Form**:
    For all `n ≥ 1`, `a(n + 1) = (n - 1) - ⌊log₂ n⌋ + 1`. -/
theorem a182220_ji {n : Nat} (hn : 1 ≤ n) :
    a182220Formula (n + 1) = (n - 1) - Nat.log2 n + 1 := by
  rw [a182220_karttunen (by omega)]
  simp only [Nat.add_sub_cancel]
  have h1 := (nat_log2_spec hn).1
  have h2 := succ_le_pow2 (Nat.log2 n)
  omega

/-- Rooted binary trees (each node has a left and right, possibly empty, subtree). -/
inductive BinTree where
  | empty : BinTree
  | node : BinTree → BinTree → BinTree

/-- Number of nodes in a binary tree. -/
def BinTree.size : BinTree → Nat
  | .empty => 0
  | .node l r => 1 + l.size + r.size

/-- Number of nodes on a longest root-to-leaf path (`0` for empty, `1` for a single node). -/
def BinTree.nodeHeight : BinTree → Nat
  | .empty => 0
  | .node l r => 1 + max l.nodeHeight r.nodeHeight

/-- Edge-height of a non-empty binary tree (`0` for a 1-node tree). -/
def BinTree.height (t : BinTree) : Nat :=
  t.nodeHeight - 1

theorem BinTree.nodeHeight_pos_of_size_pos {t : BinTree} (h : 1 ≤ t.size) : 1 ≤ t.nodeHeight := by
  cases t with
  | empty => simp [BinTree.size] at h
  | node l r => simp [BinTree.nodeHeight]

/-- Upper bound on node-height: every binary tree has `nodeHeight ≤ size`. -/
theorem BinTree.nodeHeight_le_size : ∀ t : BinTree, t.nodeHeight ≤ t.size
  | .empty => Nat.le_refl 0
  | .node l r => by
    have hl := BinTree.nodeHeight_le_size l
    have hr := BinTree.nodeHeight_le_size r
    simp only [BinTree.nodeHeight, BinTree.size]
    omega

/-- Upper bound on size by height: every binary tree satisfies `size + 1 ≤ 2 ^ nodeHeight`. -/
theorem BinTree.size_add_one_le_pow2_nodeHeight : ∀ t : BinTree, t.size + 1 ≤ 2 ^ t.nodeHeight
  | .empty => by decide
  | .node l r => by
    have hl := BinTree.size_add_one_le_pow2_nodeHeight l
    have hr := BinTree.size_add_one_le_pow2_nodeHeight r
    have hml : 2 ^ l.nodeHeight ≤ 2 ^ max l.nodeHeight r.nodeHeight :=
      pow2_mono (Nat.le_max_left _ _)
    have hmr : 2 ^ r.nodeHeight ≤ 2 ^ max l.nodeHeight r.nodeHeight :=
      pow2_mono (Nat.le_max_right _ _)
    simp only [BinTree.nodeHeight, BinTree.size]
    rw [Nat.add_comm 1 (max l.nodeHeight r.nodeHeight), Nat.pow_succ]
    omega

private theorem exists_binTree_of_nodeHeight_aux :
    ∀ D : Nat, ∀ d n : Nat, d ≤ D → d ≤ n → n + 1 ≤ 2 ^ d →
      ∃ t : BinTree, t.size = n ∧ t.nodeHeight = d
  | 0, d, n, hdD, _, hn2 => by
    have hd0 : d = 0 := by omega
    subst hd0
    have hn0 : n = 0 := by simp at hn2; omega
    subst hn0
    exact ⟨.empty, rfl, rfl⟩
  | D + 1, d, n, hdD, hdn, hn2 => by
    cases d with
    | zero =>
      have hn0 : n = 0 := by simp at hn2; omega
      subst hn0
      exact ⟨.empty, rfl, rfl⟩
    | succ d' =>
      have hd'D : d' ≤ D := by omega
      have hpow_d' : 0 < 2 ^ d' := pow2_pos d'
      have hpow_split : 2 ^ (d' + 1) = 2 ^ d' * 2 := Nat.pow_succ 2 d'
      let nL := min (n - 1) (2 ^ d' - 1)
      let nR := (n - 1) - nL
      have hnL_ge : d' ≤ nL := by
        have hlin := succ_le_pow2 d'
        omega
      have hnL_le : nL + 1 ≤ 2 ^ d' := by omega
      rcases exists_binTree_of_nodeHeight_aux D d' nL hd'D hnL_ge hnL_le with ⟨l, hl_size, hl_h⟩
      have hnR_pow : nR + 1 ≤ 2 ^ d' := by omega
      let dR := min nR d'
      have hdR_D : dR ≤ D := by omega
      have hdR_nR : dR ≤ nR := by omega
      have hnR_pow_dR : nR + 1 ≤ 2 ^ dR := by
        by_cases hcmp : nR ≤ d'
        · have heq : dR = nR := by omega
          rw [heq]
          exact succ_le_pow2 nR
        · have heq : dR = d' := by omega
          rw [heq]
          exact hnR_pow
      rcases exists_binTree_of_nodeHeight_aux D dR nR hdR_D hdR_nR hnR_pow_dR with ⟨r, hr_size, hr_h⟩
      refine ⟨.node l r, ?_, ?_⟩
      · simp only [BinTree.size, hl_size, hr_size]
        omega
      · simp only [BinTree.nodeHeight, hl_h, hr_h]
        have hdR_le : dR ≤ d' := by omega
        omega

/-- Every pair `(n, d)` with `d ≤ n ≤ 2 ^ d - 1` is realized by a binary tree of size `n` and `nodeHeight = d`. -/
theorem exists_binTree_of_nodeHeight {d n : Nat} (hdn : d ≤ n) (hn2 : n + 1 ≤ 2 ^ d) :
    ∃ t : BinTree, t.size = n ∧ t.nodeHeight = d :=
  exists_binTree_of_nodeHeight_aux d d n (Nat.le_refl d) hdn hn2

/-- Predicate: height `h` (in edges) is attained by some `n`-node rooted binary tree. -/
def IsRealizableBinTreeHeight (n h : Nat) : Prop :=
  ∃ t : BinTree, t.size = n ∧ t.height = h

/-- Exact characterization of all realizable heights of `n`-node binary trees (`n ≥ 1`):
    `h` is realized iff `⌊log₂ n⌋ ≤ h ≤ n - 1`. -/
theorem isRealizableBinTreeHeight_iff {n h : Nat} (hn : 1 ≤ n) :
    IsRealizableBinTreeHeight n h ↔ (Nat.log2 n ≤ h ∧ h ≤ n - 1) := by
  constructor
  · rintro ⟨t, hsize, hheight⟩
    have hnh_pos : 1 ≤ t.nodeHeight := BinTree.nodeHeight_pos_of_size_pos (by omega)
    have hnh_eq : t.nodeHeight = h + 1 := by
      unfold BinTree.height at hheight
      omega
    have hle_size : t.nodeHeight ≤ t.size := BinTree.nodeHeight_le_size t
    have hpow := BinTree.size_add_one_le_pow2_nodeHeight t
    rw [hnh_eq] at hpow
    have hlog_lo := (nat_log2_spec hn).1
    have hlt_pow : 2 ^ Nat.log2 n < 2 ^ (h + 1) := by omega
    have hlt_exp : Nat.log2 n < h + 1 := lt_of_pow2_lt hlt_pow
    omega
  · rintro ⟨hlo, hhi⟩
    have hn2 : n + 1 ≤ 2 ^ (h + 1) := by
      have hlog_hi := (nat_log2_spec hn).2
      have hmono : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ (h + 1) := pow2_mono (by omega)
      omega
    rcases exists_binTree_of_nodeHeight (d := h + 1) (n := n) (by omega) hn2 with ⟨t, hsize, hnh⟩
    refine ⟨t, hsize, ?_⟩
    unfold BinTree.height
    omega

/-- Every realizable height of an `n`-node binary tree (`n ≥ 1`) satisfies `h < n`. -/
theorem realizableBinTreeHeight_lt {n h : Nat} (hn : 1 ≤ n) (hh : IsRealizableBinTreeHeight n h) :
    h < n := by
  have ⟨_, hhi⟩ := (isRealizableBinTreeHeight_iff hn).mp hh
  omega

/-- Exact count of distinct possible heights of `n`-node rooted binary trees (`n ≥ 1`),
    counting all `h ∈ {0, ..., n - 1}` for which `∃ t : BinTree, t.size = n ∧ t.height = h`. -/
noncomputable def distinctBinTreeHeightsCount (n : Nat) : Nat :=
  ((List.range n).filter (fun h => @decide (IsRealizableBinTreeHeight n h) (Classical.propDecidable _))).length

/-- **Yuchun Ji's Conjecture (Mar 22, 2021) — Full Combinatorial Theorem**:
    For all `n ≥ 1`, `a(n + 1)` equals the exact number of distinct possible heights of
    rooted binary trees with `n` nodes. -/
theorem a182220_ji_binTree_heights {n : Nat} (hn : 1 ≤ n) :
    a182220Formula (n + 1) = distinctBinTreeHeightsCount n := by
  unfold distinctBinTreeHeightsCount
  have hfilter :
      (List.range n).filter (fun h => @decide (IsRealizableBinTreeHeight n h) (Classical.propDecidable _)) =
      (List.range n).filter (fun h => decide (Nat.log2 n ≤ h)) := by
    apply List.filter_congr
    intro h hh
    have hlt : h < n := List.mem_range.mp hh
    by_cases hge : Nat.log2 n ≤ h
    · have hreal : IsRealizableBinTreeHeight n h :=
        (isRealizableBinTreeHeight_iff hn).mpr ⟨hge, by omega⟩
      simp [hreal, hge]
    · have hnreal : ¬ IsRealizableBinTreeHeight n h := fun hr =>
        hge ((isRealizableBinTreeHeight_iff hn).mp hr).1
      simp [hnreal, hge]
  rw [hfilter]
  have hlog_le : Nat.log2 n ≤ n := by
    have h1 := (nat_log2_spec hn).1
    have h2 := succ_le_pow2 (Nat.log2 n)
    omega
  rw [range_filter_ge_length n (Nat.log2 n) hlog_le, a182220_ji hn]
  have h1 := (nat_log2_spec hn).1
  have h2 := succ_le_pow2 (Nat.log2 n)
  omega

/-- Ceiling of `log₂ k` for `k ≥ 1`: `⌈log₂ 1⌉ = 0`, `⌈log₂ k⌉ = ⌊log₂(k - 1)⌋ + 1` for `k ≥ 2`. -/
def ceilLog2 (k : Nat) : Nat :=
  if k ≤ 1 then 0 else Nat.log2 (k - 1) + 1

/-- Specification of `ceilLog2`: for `k ≥ 2`, `2^(⌈log₂ k⌉ - 1) < k ≤ 2^(⌈log₂ k⌉)`. -/
theorem ceilLog2_spec {k : Nat} (hk : 2 ≤ k) :
    2 ^ (ceilLog2 k - 1) < k ∧ k ≤ 2 ^ ceilLog2 k := by
  unfold ceilLog2
  have hnotle : ¬ (k ≤ 1) := by omega
  simp only [hnotle, ↓reduceIte, Nat.add_sub_cancel]
  have ⟨h1, h2⟩ := nat_log2_spec (m := k - 1) (by omega)
  omega

/-- OEIS A001855: `∑_{k=1}^{m} ⌈log₂ k⌉`. -/
def a001855 (m : Nat) : Nat :=
  ((List.range m).map (fun i => ceilLog2 (i + 1))).sum

/-- OEIS A061168: `∑_{k=1}^{m} ⌊log₂ k⌋`. -/
def a061168 (m : Nat) : Nat :=
  ((List.range m).map (fun i => Nat.log2 (i + 1))).sum

private theorem ceilLog2_eq_log2_add {k : Nat} (hk : 1 ≤ k) :
    ceilLog2 k = Nat.log2 k + a347523 k := by
  unfold a347523
  by_cases hk1 : k = 1
  · subst hk1; decide
  · unfold ceilLog2
    have hnotle : ¬ (k ≤ 1) := by omega
    simp only [hnotle, ↓reduceIte]
    by_cases hp : isPow2Bool k = true
    · simp only [hp, ↓reduceIte, Nat.add_zero]
      rcases isPow2Bool_eq_true_iff.mp hp with ⟨j, rfl⟩
      cases j with
      | zero => simp at hk1
      | succ j' =>
        have hlog_k : Nat.log2 (2 ^ (j' + 1)) = j' + 1 :=
          nat_log2_eq_of_bounds (Nat.le_refl _) (pow2_strictMono (Nat.lt_succ_self (j' + 1)))
        have hlog_km1 : Nat.log2 (2 ^ (j' + 1) - 1) = j' := by
          apply nat_log2_eq_of_bounds
          · have : 2 ^ (j' + 1) = 2 ^ j' * 2 := Nat.pow_succ 2 j'
            have : 0 < 2 ^ j' := pow2_pos j'
            omega
          · have := pow2_pos (j' + 1)
            omega
        omega
    · simp [hp]
      have h1 := nat_log2_spec (m := k - 1) (by omega)
      have hne : k ≠ 2 ^ (Nat.log2 (k - 1) + 1) := by
        intro heq
        exact hp (isPow2Bool_eq_true_iff.mpr ⟨Nat.log2 (k - 1) + 1, heq⟩)
      have hlog_eq : Nat.log2 k = Nat.log2 (k - 1) :=
        nat_log2_eq_of_bounds (by omega) (by omega)
      omega

/-- **Alexander Krivilev's Conjecture (Aug 13, 2026)**:
    `a(1) = 1`, and for `n ≥ 2`, `a(n) = A001855(n - 1) - A061168(n - 1) + 1`. -/
theorem a182220_krivilev {n : Nat} (hn : 2 ≤ n) :
    a182220Formula n = a001855 (n - 1) - a061168 (n - 1) + 1 := by
  have hsum : ∀ m : Nat,
      a001855 m = a061168 m + ((List.range m).map (fun i => a347523 (i + 1))).sum := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      unfold a001855 a061168 at ih ⊢
      rw [List.range_succ, List.map_append, List.sum_append]
      rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have hstep := ceilLog2_eq_log2_add (k := m + 1) (by omega)
      omega
  have hpol := a182220_pol (n := n) (by omega)
  have hsplit_pol : ∀ m : Nat,
      ((List.range (m + 1)).map a347523).sum =
      1 + ((List.range m).map (fun i => a347523 (i + 1))).sum := by
    intro m
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    have h0 : a347523 0 = 1 := by decide
    rw [h0]
    rfl
  have hs1 := hsum (n - 1)
  have hs2 := hsplit_pol (n - 1)
  rw [show n - 1 + 1 = n by omega] at hs2
  omega

end OEISA182220

/-! ## 8. Initial Term Regression Checks (Matching OEIS A182220, A001855, A061168, A036987, A347523) -/
example : (List.range 17).map (fun i => OEISA182220.a182220Formula (i + 1)) =
    [1, 1, 1, 2, 2, 3, 4, 5, 5, 6, 7, 8, 9, 10, 11, 12, 12] := by decide
example : (List.range 9).map (fun i => OEISA182220.a001855 (i + 1)) =
    [0, 1, 3, 5, 8, 11, 14, 17, 21] := by decide
example : (List.range 9).map (fun i => OEISA182220.a061168 (i + 1)) =
    [0, 1, 2, 4, 6, 8, 10, 13, 16] := by decide
example : (List.range 9).map OEISA182220.a036987 =
    [1, 1, 0, 1, 0, 0, 0, 1, 0] := by decide
example : (List.range 10).map OEISA182220.a347523 =
    [1, 0, 0, 1, 0, 1, 1, 1, 0, 1] := by decide

/-! ## 9. Axiom Audit -/
#print axioms OEISA182220.realizable_sourceCount_iff
#print axioms OEISA182220.a182220_max_sources
#print axioms OEISA182220.a182220_karttunen
#print axioms OEISA182220.a182220_pol
#print axioms OEISA182220.a182220_barry
#print axioms OEISA182220.a182220_hurt
#print axioms OEISA182220.a182220_ji
#print axioms OEISA182220.isRealizableBinTreeHeight_iff
#print axioms OEISA182220.a182220_ji_binTree_heights
#print axioms OEISA182220.a182220_krivilev
