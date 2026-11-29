import A400778.CommRing
import A400778.FinCount
import A400778.MatrixDet
import A400778.MatrixTree

/-!
# BEST Theorem for (1, 2)-Balanced Simple Digraphs

For any loopless simple digraph `G` on `N + 1` vertices (root `r = Fin.last N`) with `M` arcs
(`M ≥ 1`) where:
- every vertex `v` has `outdeg(v) = indeg(v) ∈ {1, 2}`,
- the root `r` has `outdeg(r) = indeg(r) = 1`,
- at each degree-2 vertex `v`, a binary choice `cfg v : Bool` selects one of the two bijections
  between its two incoming arcs and two outgoing arcs (and degree-1 vertices have the unique bijection),

we construct an explicit bijection between:
1. Transition configs `cfg` whose induced arc-permutation `nextArc cfg : Fin M → Fin M`
   forms a single cycle of length `M` (an Eulerian circuit of `G`), and
2. Spanning in-arborescences `f : Fin N → Fin (N + 1)` of `G` rooted at `Fin.last N`.

Combined with `det_outLaplacian_eq_arb_sum`, this yields:
  `(# single-cycle configs : Int) = det (outLaplacian W_G)`.
-/

namespace A400778

/-- A loopless simple `(1, 2)`-balanced digraph on `N + 1` vertices (root `Fin.last N`) and `M` arcs.
    Every vertex `v` has a distinguished list of incoming and outgoing arcs of size 1 or 2,
    encoded directly via `isDeg2 v : Bool`, `in0/in1`, `out0/out1`. -/
structure Deg12Digraph (N M : Nat) where
  src : Fin M → Fin (N + 1)
  dst : Fin M → Fin (N + 1)
  loopless : ∀ e : Fin M, src e ≠ dst e
  simple : ∀ e1 e2 : Fin M, src e1 = src e2 → dst e1 = dst e2 → e1 = e2
  isDeg2 : Fin (N + 1) → Bool
  root_deg1 : isDeg2 (Fin.last N) = false
  in0 : Fin (N + 1) → Fin M
  in1 : Fin (N + 1) → Fin M
  out0 : Fin (N + 1) → Fin M
  out1 : Fin (N + 1) → Fin M
  dst_in0 : ∀ v, dst (in0 v) = v
  dst_in1 : ∀ v, dst (in1 v) = v
  src_out0 : ∀ v, src (out0 v) = v
  src_out1 : ∀ v, src (out1 v) = v
  in_deg1_eq : ∀ v, isDeg2 v = false → in1 v = in0 v
  out_deg1_eq : ∀ v, isDeg2 v = false → out1 v = out0 v
  in_deg2_ne : ∀ v, isDeg2 v = true → in0 v ≠ in1 v
  out_deg2_ne : ∀ v, isDeg2 v = true → out0 v ≠ out1 v
  dst_cases : ∀ e : Fin M, e = in0 (dst e) ∨ e = in1 (dst e)
  src_cases : ∀ e : Fin M, e = out0 (src e) ∨ e = out1 (src e)

namespace Deg12Digraph

variable {N M : Nat} (G : Deg12Digraph N M)

/-- Adjacency multiplicity matrix `W_G : Fin N → Fin (N + 1) → Nat` (0 or 1 since `G` is simple). -/
def adjWeight : Fin N → Fin (N + 1) → Nat :=
  fun i j =>
    if G.dst (G.out0 i.castSucc) = j ∨ G.dst (G.out1 i.castSucc) = j then 1 else 0

theorem adjWeight_loopless (i : Fin N) : G.adjWeight i i.castSucc = 0 := by
  unfold adjWeight
  have h0 : G.dst (G.out0 i.castSucc) ≠ i.castSucc := by
    have := G.loopless (G.out0 i.castSucc); rw [G.src_out0] at this; exact Ne.symm this
  have h1 : G.dst (G.out1 i.castSucc) ≠ i.castSucc := by
    have := G.loopless (G.out1 i.castSucc); rw [G.src_out1] at this; exact Ne.symm this
  simp [h0, h1]

theorem adjWeight_eq_one_iff (i : Fin N) (j : Fin (N + 1)) :
    G.adjWeight i j = 1 ↔ G.dst (G.out0 i.castSucc) = j ∨ G.dst (G.out1 i.castSucc) = j := by
  unfold adjWeight; split <;> simp_all

/-- Transition configuration: a Boolean at each degree-2 vertex (canonicalized to `false` on deg-1 vertices). -/
def isCanonicalCfg (cfg : Fin (N + 1) → Bool) : Bool :=
  (finList (N + 1)).all (fun v => decide (G.isDeg2 v = false → cfg v = false))

/-- Next arc under transition configuration `cfg : Fin (N + 1) → Bool`:
    at vertex `v = dst e`:
    - if `isDeg2 v = false`: unique outgoing arc `out0 v`,
    - if `isDeg2 v = true` and `cfg v = false`: `in0 v ↦ out0 v`, `in1 v ↦ out1 v`,
    - if `isDeg2 v = true` and `cfg v = true`:  `in0 v ↦ out1 v`, `in1 v ↦ out0 v`. -/
def nextArc (cfg : Fin (N + 1) → Bool) (e : Fin M) : Fin M :=
  let v := G.dst e
  if G.isDeg2 v = false then G.out0 v
  else if cfg v = false then
    if e = G.in0 v then G.out0 v else G.out1 v
  else
    if e = G.in0 v then G.out1 v else G.out0 v

theorem src_nextArc (cfg : Fin (N + 1) → Bool) (e : Fin M) :
    G.src (G.nextArc cfg e) = G.dst e := by
  dsimp only [nextArc]
  split
  · exact G.src_out0 _
  · split <;> split <;> first | exact G.src_out0 _ | exact G.src_out1 _

/-- Inverse of `nextArc cfg`. -/
def prevArc (cfg : Fin (N + 1) → Bool) (e : Fin M) : Fin M :=
  let v := G.src e
  if G.isDeg2 v = false then G.in0 v
  else if cfg v = false then
    if e = G.out0 v then G.in0 v else G.in1 v
  else
    if e = G.out0 v then G.in1 v else G.in0 v

theorem prevArc_nextArc (cfg : Fin (N + 1) → Bool) (e : Fin M) :
    G.prevArc cfg (G.nextArc cfg e) = e := by
  dsimp only [prevArc, nextArc]
  have hcases := G.dst_cases e
  generalize hv : G.dst e = v at hcases ⊢
  by_cases hd : G.isDeg2 v = false
  · simp only [hd, ↓reduceIte, G.src_out0]
    rcases hcases with h0 | h1
    · exact h0.symm
    · rw [h1, G.in_deg1_eq v hd]
  · have hdt : G.isDeg2 v = true := by cases h : G.isDeg2 v <;> simp_all
    have hout_ne : G.out0 v ≠ G.out1 v := G.out_deg2_ne v hdt
    have hin_ne : G.in0 v ≠ G.in1 v := G.in_deg2_ne v hdt
    by_cases hc : cfg v = false
    · rcases hcases with h0 | h1
      · simp [h0, hd, hc, G.src_out0]
      · simp [h1, hd, hc, Ne.symm hin_ne, Ne.symm hout_ne, G.src_out1]
    · rcases hcases with h0 | h1
      · simp [h0, hd, hc, Ne.symm hout_ne, G.src_out1]
      · simp [h1, hd, hc, Ne.symm hin_ne, G.src_out0]

theorem nextArc_prevArc (cfg : Fin (N + 1) → Bool) (e : Fin M) :
    G.nextArc cfg (G.prevArc cfg e) = e := by
  dsimp only [nextArc, prevArc]
  have hcases := G.src_cases e
  generalize hv : G.src e = v at hcases ⊢
  by_cases hd : G.isDeg2 v = false
  · simp only [hd, ↓reduceIte, G.dst_in0]
    rcases hcases with h0 | h1
    · exact h0.symm
    · rw [h1, G.out_deg1_eq v hd]
  · have hdt : G.isDeg2 v = true := by cases h : G.isDeg2 v <;> simp_all
    have hin_ne : G.in0 v ≠ G.in1 v := G.in_deg2_ne v hdt
    have hout_ne : G.out0 v ≠ G.out1 v := G.out_deg2_ne v hdt
    by_cases hc : cfg v = false
    · rcases hcases with h0 | h1
      · simp [h0, hd, hc, G.dst_in0]
      · simp [h1, hd, hc, Ne.symm hout_ne, Ne.symm hin_ne, G.dst_in1]
    · rcases hcases with h0 | h1
      · simp [h0, hd, hc, Ne.symm hin_ne, G.dst_in1]
      · simp [h1, hd, hc, Ne.symm hout_ne, G.dst_in0]

/-- Iterating `nextArc cfg` `k` steps from `e`. -/
def iterArc (cfg : Fin (N + 1) → Bool) : Nat → Fin M → Fin M
  | 0, e => e
  | k + 1, e => iterArc cfg k (G.nextArc cfg e)

theorem iterArc_add (cfg : Fin (N + 1) → Bool) (a b : Nat) (e : Fin M) :
    G.iterArc cfg (a + b) e = G.iterArc cfg b (G.iterArc cfg a e) := by
  induction a generalizing e with
  | zero => simp [iterArc]
  | succ k ih => rw [Nat.succ_add]; exact ih (G.nextArc cfg e)

theorem iterArc_succ_right (cfg : Fin (N + 1) → Bool) (k : Nat) (e : Fin M) :
    G.iterArc cfg (k + 1) e = G.nextArc cfg (G.iterArc cfg k e) := by
  rw [G.iterArc_add cfg k 1 e]; rfl

theorem iterArc_inj (cfg : Fin (N + 1) → Bool) (k : Nat) {e1 e2 : Fin M}
    (h : G.iterArc cfg k e1 = G.iterArc cfg k e2) : e1 = e2 := by
  induction k generalizing e1 e2 with
  | zero => exact h
  | succ m ih =>
    have h1 := ih h
    calc e1 = G.prevArc cfg (G.nextArc cfg e1) := (G.prevArc_nextArc cfg e1).symm
      _ = G.prevArc cfg (G.nextArc cfg e2) := congrArg (G.prevArc cfg) h1
      _ = e2 := G.prevArc_nextArc cfg e2

/-- Starting arc `e0 = out0 (Fin.last N)`. -/
def rootArc : Fin M := G.out0 (Fin.last N)

/-- List of the `M` arcs visited starting from `rootArc`: `[e0, next e0, ..., next^{M-1} e0]`. -/
def cycleList (cfg : Fin (N + 1) → Bool) : List (Fin M) :=
  (finList M).map (fun t => G.iterArc cfg t.val G.rootArc)

/-- `cfg` forms a single closed loop (Eulerian circuit of length `M`) iff every arc appears in `cycleList cfg`. -/
def isSingleCycle (cfg : Fin (N + 1) → Bool) : Bool :=
  (finList M).all (fun e => (G.cycleList cfg).contains e)

theorem isSingleCycle_iff (cfg : Fin (N + 1) → Bool) :
    G.isSingleCycle cfg = true ↔ ∀ e : Fin M, ∃ t : Fin M, G.iterArc cfg t.val G.rootArc = e := by
  simp only [isSingleCycle, List.all_eq_true, List.contains_iff_mem, cycleList, List.mem_map]
  constructor
  · intro h e
    rcases h e (mem_finList e) with ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  · intro h e _
    rcases h e with ⟨t, ht⟩
    exact ⟨t, mem_finList t, ht⟩

/-- In a single cycle, the map `t ↦ iterArc cfg t.val rootArc` is a bijection `Fin M → Fin M`,
    and `iterArc cfg M rootArc = rootArc`. -/
theorem singleCycle_bij (cfg : Fin (N + 1) → Bool) (hsc : G.isSingleCycle cfg = true) :
    (∀ t1 t2 : Fin M, G.iterArc cfg t1.val G.rootArc = G.iterArc cfg t2.val G.rootArc → t1 = t2) ∧
    G.iterArc cfg M G.rootArc = G.rootArc := by
  have hsurj := (G.isSingleCycle_iff cfg).mp hsc
  -- A surjective map `Fin M → Fin M` is injective!
  let F : Fin M → Fin M := fun t => G.iterArc cfg t.val G.rootArc
  have hbij : ∀ t1 t2 : Fin M, F t1 = F t2 → t1 = t2 := by
    intro t1 t2 h12
    apply Classical.byContradiction
    intro hne
    -- If `F t1 = F t2` with `t1 ≠ t2`, then `((finList M).erase t2).map F` still covers all of `Fin M`
    -- (contradiction: length `M - 1 < M`)!
    have hcov : ∀ e : Fin M, e ∈ ((finList M).erase t2).map F := by
      intro e
      rcases hsurj e with ⟨t, ht⟩
      by_cases ht2 : t = t2
      · subst ht2
        exact List.mem_map.mpr ⟨t1, (List.mem_erase_of_ne hne).mpr (mem_finList t1), h12.trans ht⟩
      · exact List.mem_map.mpr ⟨t, (List.mem_erase_of_ne ht2).mpr (mem_finList t), ht⟩
    -- Pigeonhole: `finList M` (`Nodup`, length `M`) is a subset of `((finList M).erase t2).map F` (length `M - 1`)!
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
          have hne' : z ≠ a := fun heq => hc.1 (heq ▸ hz)
          exact (List.mem_erase_of_ne hne').mpr (hsub1 z (by simp [hz]))
        have hle := iha (l2.erase a) hc.2 hsub'
        have hlen := List.length_erase_of_mem ha
        have hpos := List.length_pos_of_mem ha
        simp only [List.length_cons]; omega
    have hle := hpigeon (finList M) (((finList M).erase t2).map F) (nodup_finList M) (fun z _ => hcov z)
    rw [length_finList, List.length_map, List.length_erase_of_mem (mem_finList t2), length_finList] at hle
    have hMpos : 0 < M := by have := t1.isLt; omega
    omega
  refine ⟨hbij, ?_⟩
  -- Show `iterArc cfg M rootArc = rootArc`: it equals `F t` for some `t : Fin M`; if `t > 0` then `F (M-1) = F (t-1)`, contradiction!
  rcases hsurj (G.iterArc cfg M G.rootArc) with ⟨t, ht⟩
  by_cases ht0 : t.val = 0
  · have htz : t = ⟨0, by have := t.isLt; omega⟩ := Fin.ext ht0
    rw [htz] at ht; exact ht.symm
  · have hMpos : 0 < M := by have := t.isLt; omega
    have h1 : G.iterArc cfg 1 (G.iterArc cfg (t.val - 1) G.rootArc) =
              G.iterArc cfg 1 (G.iterArc cfg (M - 1) G.rootArc) := by
      rw [← G.iterArc_add, ← G.iterArc_add]
      have ha : t.val - 1 + 1 = t.val := by omega
      have hb : M - 1 + 1 = M := by omega
      rw [ha, hb]; exact ht
    have h2 := G.iterArc_inj cfg 1 h1
    have heq := hbij ⟨t.val - 1, by omega⟩ ⟨M - 1, by omega⟩ h2
    have := congrArg Fin.val heq; dsimp at this
    have := t.isLt; omega

/-- Position `posOf cfg e : Fin M` of arc `e` along the Eulerian circuit. -/
def posOf (cfg : Fin (N + 1) → Bool) (e : Fin M) : Fin M :=
  match (finList M).find? (fun t => decide (G.iterArc cfg t.val G.rootArc = e)) with
  | some t => t
  | none => ⟨0, by have := e.isLt; omega⟩

theorem iterArc_posOf (cfg : Fin (N + 1) → Bool) (hsc : G.isSingleCycle cfg = true) (e : Fin M) :
    G.iterArc cfg (G.posOf cfg e).val G.rootArc = e := by
  unfold posOf
  cases hfind : (finList M).find? (fun t => decide (G.iterArc cfg t.val G.rootArc = e)) with
  | some t =>
    have hs := List.find?_some hfind
    exact of_decide_eq_true hs
  | none =>
    rcases (G.isSingleCycle_iff cfg).mp hsc e with ⟨t, ht⟩
    have hf := List.find?_eq_none.mp hfind t (mem_finList t)
    exact False.elim (hf (decide_eq_true ht))

theorem posOf_iterArc (cfg : Fin (N + 1) → Bool) (hsc : G.isSingleCycle cfg = true) (t : Fin M) :
    G.posOf cfg (G.iterArc cfg t.val G.rootArc) = t :=
  (G.singleCycle_bij cfg hsc).1 _ _ (G.iterArc_posOf cfg hsc _)

theorem posOf_nextArc (cfg : Fin (N + 1) → Bool) (hsc : G.isSingleCycle cfg = true) (e : Fin M)
    (hne : G.nextArc cfg e ≠ G.rootArc) :
    (G.posOf cfg (G.nextArc cfg e)).val = (G.posOf cfg e).val + 1 := by
  let t := G.posOf cfg e
  have ht : G.iterArc cfg t.val G.rootArc = e := G.iterArc_posOf cfg hsc e
  have hlt : t.val + 1 < M := by
    apply Classical.byContradiction
    intro hge
    have heq : t.val + 1 = M := by have := t.isLt; omega
    have hnext : G.nextArc cfg e = G.rootArc := by
      rw [← ht, ← G.iterArc_succ_right, heq, (G.singleCycle_bij cfg hsc).2]
    exact hne hnext
  have h1 : G.iterArc cfg (t.val + 1) G.rootArc = G.nextArc cfg e := by
    rw [G.iterArc_succ_right, ht]
  have hpos := G.posOf_iterArc cfg hsc ⟨t.val + 1, hlt⟩
  rw [h1] at hpos
  exact congrArg Fin.val hpos

/-! ### Forward Map (BEST): Single-Cycle `cfg ↦` Spanning In-Arborescence `cfgToArb cfg` -/

/-- The last outgoing arc from non-root vertex `i : Fin N` along the Eulerian circuit. -/
def lastExitArc (cfg : Fin (N + 1) → Bool) (i : Fin N) : Fin M :=
  if (G.posOf cfg (G.out0 i.castSucc)).val ≥ (G.posOf cfg (G.out1 i.castSucc)).val then
    G.out0 i.castSucc
  else
    G.out1 i.castSucc

/-- Forward BEST map: send `i : Fin N` to the head of its last-exit arc. -/
def cfgToArb (cfg : Fin (N + 1) → Bool) : Fin N → Fin (N + 1) :=
  fun i => G.dst (G.lastExitArc cfg i)

theorem cfgToArb_valid (cfg : Fin (N + 1) → Bool) (i : Fin N) :
    G.adjWeight i (G.cfgToArb cfg i) = 1 := by
  rw [G.adjWeight_eq_one_iff]
  unfold cfgToArb lastExitArc
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem lastExitArc_pos_ge (cfg : Fin (N + 1) → Bool) (i : Fin N) (e : Fin M)
    (hsrc : G.src e = i.castSucc) :
    (G.posOf cfg e).val ≤ (G.posOf cfg (G.lastExitArc cfg i)).val := by
  unfold lastExitArc
  rcases G.src_cases e with h0 | h1
  · rw [hsrc] at h0; rw [h0]; split <;> omega
  · rw [hsrc] at h1; rw [h1]; split <;> omega

/-- Strictly increasing position along `cfgToArb cfg`:
    if `cfgToArb cfg i = j.castSucc`, then `posOf (lastExitArc i) < posOf (lastExitArc j)`! -/
theorem cfgToArb_pos_lt (cfg : Fin (N + 1) → Bool) (hsc : G.isSingleCycle cfg = true)
    (i j : Fin N) (h : G.cfgToArb cfg i = j.castSucc) :
    (G.posOf cfg (G.lastExitArc cfg i)).val < (G.posOf cfg (G.lastExitArc cfg j)).val := by
  let e := G.lastExitArc cfg i
  let e' := G.nextArc cfg e
  have hsrc' : G.src e' = j.castSucc := by
    rw [G.src_nextArc]; exact h
  have hne_root : e' ≠ G.rootArc := by
    intro heq
    have hsrc_r : G.src e' = Fin.last N := by rw [heq]; exact G.src_out0 _
    rw [hsrc'] at hsrc_r
    have := congrArg Fin.val hsrc_r; simp at this
    have := j.isLt; omega
  have hpos_next := G.posOf_nextArc cfg hsc e hne_root
  have hge := G.lastExitArc_pos_ge cfg j e' hsrc'
  dsimp only [e, e'] at hpos_next hge
  omega

/-- Every single-cycle `cfg` maps to an acyclic spanning in-arborescence (`isArb (cfgToArb cfg) = true`)! -/
theorem cfgToArb_isArb (cfg : Fin (N + 1) → Bool) (hsc : G.isSingleCycle cfg = true) :
    isArb (G.cfgToArb cfg) = true := by
  apply Classical.byContradiction
  intro hnot
  have hfalse : isArb (G.cfgToArb cfg) = false := by cases h : isArb (G.cfgToArb cfg) <;> simp_all
  rcases exists_onCycle_of_not_isArb (G.cfgToArb cfg) hfalse with ⟨v0, hv0⟩
  rcases (onCycle_iff (G.cfgToArb cfg) v0).mp hv0 with ⟨k, hk1, _, hper⟩
  -- Along any path of length `k ≥ 1` staying in `Fin N`, `posOf (lastExitArc ·)` strictly increases!
  have hinc : ∀ (t : Nat) (x : Fin N)
      (hall : ∀ s ≤ t, (iterF (G.cfgToArb cfg) s x.castSucc).val < N),
      t ≥ 1 →
      (G.posOf cfg (G.lastExitArc cfg x)).val <
      (G.posOf cfg (G.lastExitArc cfg ⟨(iterF (G.cfgToArb cfg) t x.castSucc).val, hall t (Nat.le_refl t)⟩)).val := by
    intro t
    induction t with
    | zero => intro _ _ ht1; omega
    | succ m ihm =>
      intro x hall _
      cases m with
      | zero =>
        have hstep : G.cfgToArb cfg x = (⟨(iterF (G.cfgToArb cfg) 1 x.castSucc).val, hall 1 (Nat.le_refl 1)⟩ : Fin N).castSucc := by
          apply Fin.ext
          simp only [iterF, Fin.val_castSucc, x.isLt, ↓reduceDIte]
        exact G.cfgToArb_pos_lt cfg hsc x _ hstep
      | succ m' =>
        have hall_m : ∀ s ≤ m' + 1, (iterF (G.cfgToArb cfg) s x.castSucc).val < N :=
          fun s hs => hall s (by omega)
        have h1 := ihm x hall_m (by omega)
        let y : Fin N := ⟨(iterF (G.cfgToArb cfg) (m' + 1) x.castSucc).val, hall_m (m' + 1) (Nat.le_refl _)⟩
        let z : Fin N := ⟨(iterF (G.cfgToArb cfg) (m' + 2) x.castSucc).val, hall (m' + 2) (Nat.le_refl _)⟩
        have hyz : G.cfgToArb cfg y = z.castSucc := by
          apply Fin.ext
          have hadd : iterF (G.cfgToArb cfg) (m' + 2) x.castSucc =
                      iterF (G.cfgToArb cfg) 1 (iterF (G.cfgToArb cfg) (m' + 1) x.castSucc) := by
            rw [← iterF_add]
          have hiter1 : ∀ u : Fin (N + 1), (hu : u.val < N) →
              iterF (G.cfgToArb cfg) 1 u = G.cfgToArb cfg ⟨u.val, hu⟩ := by
            intro u hu
            simp only [iterF, hu, ↓reduceDIte]
          have hstep1 : iterF (G.cfgToArb cfg) 1 (iterF (G.cfgToArb cfg) (m' + 1) x.castSucc) =
                        G.cfgToArb cfg y := hiter1 _ (hall_m (m' + 1) (Nat.le_refl _))
          change (G.cfgToArb cfg y).val = (iterF (G.cfgToArb cfg) (m' + 2) x.castSucc).val
          rw [hadd, hstep1]
        have h2 := G.cfgToArb_pos_lt cfg hsc y z hyz
        dsimp only [y, z] at h2
        exact Nat.lt_trans h1 h2
  have hall_lt : ∀ s ≤ k, (iterF (G.cfgToArb cfg) s v0.castSucc).val < N := by
    intro s hs
    have hne : iterF (G.cfgToArb cfg) s v0.castSucc ≠ Fin.last N := by
      intro hlast
      have := reachesRoot_mono (G.cfgToArb cfg) hs v0.castSucc hlast
      rw [hper] at this
      have hv := congrArg Fin.val this; simp at hv
      have := v0.isLt; omega
    have := (iterF (G.cfgToArb cfg) s v0.castSucc).isLt
    have hvne : (iterF (G.cfgToArb cfg) s v0.castSucc).val ≠ N := fun hv => hne (Fin.ext (by simpa using hv))
    omega
  have hlt := hinc k v0 hall_lt hk1
  have hv_eq : (⟨(iterF (G.cfgToArb cfg) k v0.castSucc).val, hall_lt k (Nat.le_refl k)⟩ : Fin N) = v0 :=
    Fin.ext (show (iterF (G.cfgToArb cfg) k v0.castSucc).val = v0.val from congrArg Fin.val hper)
  rw [hv_eq] at hlt
  omega

/-! ### Backward Map (BEST): Spanning In-Arborescence `f ↦` Single-Cycle `arbToCfg f` -/

/-- Given a valid arborescence `f : Fin N → Fin (N + 1)`, at each vertex `v : Fin (N + 1)`
    the "last-exit" (tree) arc is the unique outgoing arc of `v` with head `f v` (or `out0` at root). -/
def treeArc (f : Fin N → Fin (N + 1)) (v : Fin (N + 1)) : Fin M :=
  if h : v.val < N then
    if G.dst (G.out0 v) = f ⟨v.val, h⟩ then G.out0 v else G.out1 v
  else G.out0 v

/-- The "first-exit" (non-tree) arc at a degree-2 vertex `v` (equals `treeArc` if degree-1). -/
def firstArc (f : Fin N → Fin (N + 1)) (v : Fin (N + 1)) : Fin M :=
  if G.isDeg2 v = false then G.out0 v
  else if G.treeArc f v = G.out0 v then G.out1 v else G.out0 v

theorem src_treeArc (f : Fin N → Fin (N + 1)) (v : Fin (N + 1)) :
    G.src (G.treeArc f v) = v := by
  unfold treeArc
  split
  · split <;> first | exact G.src_out0 v | exact G.src_out1 v
  · exact G.src_out0 v

theorem src_firstArc (f : Fin N → Fin (N + 1)) (v : Fin (N + 1)) :
    G.src (G.firstArc f v) = v := by
  unfold firstArc
  split
  · exact G.src_out0 v
  · split <;> first | exact G.src_out1 v | exact G.src_out0 v

theorem dst_treeArc (f : Fin N → Fin (N + 1)) (hvalid : ∀ i : Fin N, G.adjWeight i (f i) = 1)
    (i : Fin N) : G.dst (G.treeArc f i.castSucc) = f i := by
  unfold treeArc
  simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
  rcases (G.adjWeight_eq_one_iff i (f i)).mp (hvalid i) with h0 | h1
  · simp [h0]
  · split
    · rename_i h; exact h
    · exact h1

theorem firstArc_ne_treeArc (f : Fin N → Fin (N + 1)) (v : Fin (N + 1)) (hd2 : G.isDeg2 v = true) :
    G.firstArc f v ≠ G.treeArc f v := by
  unfold firstArc
  have hdf : G.isDeg2 v ≠ false := by rw [hd2]; decide
  simp only [hdf]
  have hne : G.out0 v ≠ G.out1 v := G.out_deg2_ne v hd2
  by_cases ht : G.treeArc f v = G.out0 v
  · rw [ht]; simp [Ne.symm hne]
  · simp only [ht, ↓reduceIte]
    exact Ne.symm ht

/-- Simulate the BEST walk starting from `rootArc` for `steps` steps, tracking visited vertices
    (`vis : Fin (N + 1) → Bool`) and returning the list of arcs traversed AND
    the dynamically determined transition bits `cfg : Fin (N + 1) → Bool`. -/
def walkStep (f : Fin N → Fin (N + 1)) :
    Nat → Fin M → (Fin (N + 1) → Bool) → (Fin (N + 1) → Bool) → (List (Fin M) × (Fin (N + 1) → Bool))
  | 0, _, _, cfg => ([], cfg)
  | k + 1, e, vis, cfg =>
    let v := G.dst e
    if G.isDeg2 v = false then
      let res := walkStep f k (G.out0 v) vis cfg
      (e :: res.1, res.2)
    else
      let outE := if vis v = false then G.firstArc f v else G.treeArc f v
      let vis' := fun u => if u = v then true else vis u
      let cfg' := if vis v = false then
        fun u => if u = v then decide ((e = G.in0 v ∧ outE = G.out1 v) ∨ (e ≠ G.in0 v ∧ outE = G.out0 v))
                 else cfg u
      else cfg
      let res := walkStep f k outE vis' cfg'
      (e :: res.1, res.2)

/-- Backward BEST map: construct transition configuration `arbToCfg f` by running `walkStep` for `M` steps. -/
def arbToCfg (f : Fin N → Fin (N + 1)) : Fin (N + 1) → Bool :=
  (G.walkStep f M G.rootArc (fun _ => false) (fun _ => false)).2

theorem arbToCfg_canonical (f : Fin N → Fin (N + 1)) :
    G.isCanonicalCfg (G.arbToCfg f) = true := by
  -- `walkStep` only modifies `cfg` at vertices with `isDeg2 v = true`!
  have hpres : ∀ (k : Nat) (e : Fin M) (vis cfg : Fin (N + 1) → Bool),
      (∀ v, G.isDeg2 v = false → cfg v = false) →
      ∀ v, G.isDeg2 v = false → (G.walkStep f k e vis cfg).2 v = false := by
    intro k
    induction k with
    | zero => intro _ _ _ h v hv; exact h v hv
    | succ m ih =>
      intro e vis cfg h v hv
      unfold walkStep
      by_cases hd : G.isDeg2 (G.dst e) = false
      · simp only [hd, ↓reduceIte]
        exact ih _ _ _ h v hv
      · simp only [hd]
        apply ih
        · intro u hu
          by_cases huv : vis (G.dst e) = false
          · simp only [huv, ↓reduceIte]
            have hne : u ≠ G.dst e := fun heq => hd (heq ▸ hu)
            simp [hne, h u hu]
          · simp only [huv]
            exact h u hu
        · exact hv
  simp only [isCanonicalCfg, List.all_eq_true, decide_eq_true_eq]
  intro v _ hv
  exact hpres M G.rootArc (fun _ => false) (fun _ => false) (fun _ _ => rfl) v hv

/-! ### Key Properties of the BEST Walk: It Traverses ALL `M` Arcs and Matches `nextArc (arbToCfg f)`! -/

/-- Helper: count how many arcs in `l` have `src = v` (or `dst = v`). -/
def countSrc (l : List (Fin M)) (v : Fin (N + 1)) : Nat :=
  (l.filter (fun e => decide (G.src e = v))).length

def countDst (l : List (Fin M)) (v : Fin (N + 1)) : Nat :=
  (l.filter (fun e => decide (G.dst e = v))).length

def degOf (v : Fin (N + 1)) : Nat :=
  if G.isDeg2 v then 2 else 1

theorem countSrc_le_deg (l : List (Fin M)) (hnd : l.Nodup) (v : Fin (N + 1)) :
    G.countSrc l v ≤ G.degOf v := by
  unfold countSrc degOf
  have hsub : ∀ e ∈ l.filter (fun e => decide (G.src e = v)),
      e ∈ if G.isDeg2 v then [G.out0 v, G.out1 v] else [G.out0 v] := by
    intro e he
    have hsrc := of_decide_eq_true (List.mem_filter.mp he).2
    rcases G.src_cases e with h0 | h1
    · rw [hsrc] at h0; split <;> simp [h0]
    · rw [hsrc] at h1
      split
      · simp [h1]
      · rename_i hnf
        have hdf : G.isDeg2 v = false := by cases h : G.isDeg2 v <;> simp_all
        rw [G.out_deg1_eq v hdf] at h1; simp [h1]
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
        have hne' : z ≠ a := fun heq => hc.1 (heq ▸ hz)
        exact (List.mem_erase_of_ne hne').mpr (hsub1 z (by simp [hz]))
      have hle := iha (l2.erase a) hc.2 hsub'
      have hlen := List.length_erase_of_mem ha
      have hpos := List.length_pos_of_mem ha
      simp only [List.length_cons]; omega
  have hle := hpigeon _ _ (nodup_filter hnd _) hsub
  cases h : G.isDeg2 v <;> simp [h] at hle ⊢ <;> omega

theorem countDst_le_deg (l : List (Fin M)) (hnd : l.Nodup) (v : Fin (N + 1)) :
    G.countDst l v ≤ G.degOf v := by
  unfold countDst degOf
  have hsub : ∀ e ∈ l.filter (fun e => decide (G.dst e = v)),
      e ∈ if G.isDeg2 v then [G.in0 v, G.in1 v] else [G.in0 v] := by
    intro e he
    have hdst := of_decide_eq_true (List.mem_filter.mp he).2
    rcases G.dst_cases e with h0 | h1
    · rw [hdst] at h0; split <;> simp [h0]
    · rw [hdst] at h1
      split
      · simp [h1]
      · rename_i hnf
        have hdf : G.isDeg2 v = false := by cases h : G.isDeg2 v <;> simp_all
        rw [G.in_deg1_eq v hdf] at h1; simp [h1]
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
        have hne' : z ≠ a := fun heq => hc.1 (heq ▸ hz)
        exact (List.mem_erase_of_ne hne').mpr (hsub1 z (by simp [hz]))
      have hle := iha (l2.erase a) hc.2 hsub'
      have hlen := List.length_erase_of_mem ha
      have hpos := List.length_pos_of_mem ha
      simp only [List.length_cons]; omega
  have hle := hpigeon _ _ (nodup_filter hnd _) hsub
  cases h : G.isDeg2 v <;> simp [h] at hle ⊢ <;> omega

theorem countSrc_eq_deg_of_all_mem (l : List (Fin M)) (hnd : l.Nodup) (v : Fin (N + 1))
    (h0 : G.out0 v ∈ l) (h1 : G.out1 v ∈ l) : G.countSrc l v = G.degOf v := by
  have hle := G.countSrc_le_deg l hnd v
  unfold countSrc degOf at hle ⊢
  cases hd : G.isDeg2 v with
  | true =>
    simp only [hd, ↓reduceIte] at hle ⊢
    have hm0 : G.out0 v ∈ l.filter (fun e => decide (G.src e = v)) :=
      List.mem_filter.mpr ⟨h0, decide_eq_true (G.src_out0 v)⟩
    have hm1 : G.out1 v ∈ l.filter (fun e => decide (G.src e = v)) :=
      List.mem_filter.mpr ⟨h1, decide_eq_true (G.src_out1 v)⟩
    have hne : G.out0 v ≠ G.out1 v := G.out_deg2_ne v hd
    have hge2 : 2 ≤ (l.filter (fun e => decide (G.src e = v))).length := by
      have hm1' : G.out1 v ∈ (l.filter (fun e => decide (G.src e = v))).erase (G.out0 v) :=
        (List.mem_erase_of_ne (Ne.symm hne)).mpr hm1
      have hpos1 := List.length_pos_of_mem hm1'
      have hlen := List.length_erase_of_mem hm0
      have hpos0 := List.length_pos_of_mem hm0
      omega
    omega
  | false =>
    simp only [hd, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    have hm0 : G.out0 v ∈ l.filter (fun e => decide (G.src e = v)) :=
      List.mem_filter.mpr ⟨h0, decide_eq_true (G.src_out0 v)⟩
    have hpos := List.length_pos_of_mem hm0
    omega

theorem countSrc_lt_deg_of_not_mem (l : List (Fin M)) (hnd : l.Nodup) (e : Fin M) (hnot : e ∉ l) :
    G.countSrc l (G.src e) < G.degOf (G.src e) := by
  have hle := G.countSrc_le_deg (e :: l) (List.nodup_cons.mpr ⟨hnot, hnd⟩) (G.src e)
  unfold countSrc at hle ⊢
  simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons] at hle
  omega

theorem countDst_lt_deg_of_not_mem (l : List (Fin M)) (hnd : l.Nodup) (e : Fin M) (hnot : e ∉ l) :
    G.countDst l (G.dst e) < G.degOf (G.dst e) := by
  have hle := G.countDst_le_deg (e :: l) (List.nodup_cons.mpr ⟨hnot, hnd⟩) (G.dst e)
  unfold countDst at hle ⊢
  simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons] at hle
  omega

/-- State invariant during the dynamic BEST walk starting from `rootArc`. -/
structure WalkInv (f : Fin N → Fin (N + 1)) (hist : List (Fin M)) (cur : Fin M)
    (vis cfg : Fin (N + 1) → Bool) : Prop where
  nodup : hist.Nodup
  cur_not_mem : cur ∉ hist
  -- Flow conservation for every vertex `v`:
  -- `countDst hist v + (if v = Fin.last N then 1 else 0) = countSrc hist v + (if v = G.src cur then 1 else 0)`
  flow : ∀ v : Fin (N + 1),
    G.countDst hist v + (if v = Fin.last N then 1 else 0) =
    G.countSrc hist v + (if v = G.src cur then 1 else 0)
  -- `vis v = true` ↔ `firstArc f v ∈ hist ++ [cur]`
  vis_iff : ∀ v : Fin (N + 1), G.isDeg2 v = true →
    (vis v = true ↔ G.firstArc f v ∈ hist ∨ cur = G.firstArc f v)
  -- `treeArc` is NEVER used before `firstArc` at a deg-2 vertex!
  tree_after_first : ∀ v : Fin (N + 1), G.isDeg2 v = true →
    (G.treeArc f v ∈ hist ∨ cur = G.treeArc f v) → G.firstArc f v ∈ hist
  -- Every consecutive transition in `hist ++ [cur]` agrees with `nextArc cfg`!
  trail_valid : ∀ (k : Nat) (hk : k < hist.length),
    let a := hist[k]
    let b := if h : k + 1 < hist.length then hist[k + 1] else cur
    G.nextArc cfg a = b
  -- The trail starts at `rootArc`!
  start_root : (hist ++ [cur])[0]'(by simp) = G.rootArc
  -- `cfg` is canonical on deg-1 vertices.
  cfg_deg1 : ∀ v : Fin (N + 1), G.isDeg2 v = false → cfg v = false

/-- From a valid `WalkInv` of length `hist.length < M - 1` (so after appending `cur`, length `< M`),
    the next arc `outE` selected by `walkStep` is NOT in `hist ++ [cur]`!
    This is the heart of the BEST theorem! -/
theorem walkStep_next_not_mem (f : Fin N → Fin (N + 1))
    (harb : isArb f = true) (hvalid : ∀ i : Fin N, G.adjWeight i (f i) = 1)
    {hist : List (Fin M)} {cur : Fin M} {vis cfg : Fin (N + 1) → Bool}
    (inv : G.WalkInv f hist cur vis cfg)
    (hlt : hist.length + 1 < M) :
    let v := G.dst cur
    let outE := if G.isDeg2 v = false then G.out0 v
                else if vis v = false then G.firstArc f v else G.treeArc f v
    outE ∉ (hist ++ [cur]) := by
  intro v outE hmem
  let hist' := hist ++ [cur]
  have hnd' : hist'.Nodup := by
    rw [List.nodup_append]
    exact ⟨inv.nodup, by simp, fun a ha b hb heq => by
      simp only [List.mem_singleton] at hb; subst hb; subst heq; exact inv.cur_not_mem ha⟩
  -- Check `countDst hist' u` vs `countSrc hist' u`!
  have hcntDst' : ∀ u, G.countDst hist' u = G.countDst hist u + (if u = v then 1 else 0) := by
    intro u; unfold countDst
    simp only [hist', List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
    by_cases huv : u = v
    · subst huv; simp [v]
    · have hne : G.dst cur ≠ u := Ne.symm huv
      simp [hne, huv]
  have hcntSrc' : ∀ u, G.countSrc hist' u = G.countSrc hist u + (if u = G.src cur then 1 else 0) := by
    intro u; unfold countSrc
    simp only [hist', List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
    by_cases hus : u = G.src cur
    · subst hus; simp
    · have hne : G.src cur ≠ u := Ne.symm hus
      simp [hne, hus]
  have hflow' : ∀ u : Fin (N + 1),
      G.countDst hist' u + (if u = Fin.last N then 1 else 0) =
      G.countSrc hist' u + (if u = v then 1 else 0) := by
    intro u
    rw [hcntDst' u, hcntSrc' u]
    have hf := inv.flow u
    omega
  -- Check `outE ≠ cur` (since `G.src outE = v = G.dst cur ≠ G.src cur` by `loopless`!)
  have hsrc_outE : G.src outE = v := by
    dsimp only [outE]
    split
    · exact G.src_out0 v
    · split
      · exact G.src_firstArc f v
      · exact G.src_treeArc f v
  have houtE_ne_cur : outE ≠ cur := by
    intro heq
    have hloop := G.loopless cur
    have hEq : G.src cur = G.dst cur := by
      calc G.src cur = G.src outE := congrArg G.src heq.symm
        _ = G.dst cur := hsrc_outE
    exact hloop hEq
  have houtE_in_hist : outE ∈ hist := by
    rw [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact h1
    · exact False.elim (houtE_ne_cur h2)
  -- Case split on whether `v = Fin.last N`!
  by_cases hv_root : v = Fin.last N
  · -- `v = Fin.last N`: then `hist'` is a CLOSED trail of length `< M`!
    -- Therefore EVERY vertex `u` has `countDst hist' u = countSrc hist' u`!
    have hbal : ∀ u, G.countDst hist' u = G.countSrc hist' u := by
      intro u; have := hflow' u; rw [hv_root] at this; omega
    -- Since `hist'.length = hist.length + 1 < M`, there exists an unvisited arc `e0 ∉ hist'`!
    have hex_unvis : ∃ e0 : Fin M, e0 ∉ hist' := by
      apply Classical.byContradiction
      intro hno
      have hall : ∀ e : Fin M, e ∈ hist' := fun e =>
        Classical.byContradiction (fun h => hno ⟨e, h⟩)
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
            have hne' : z ≠ a := fun heq => hc.1 (heq ▸ hz)
            exact (List.mem_erase_of_ne hne').mpr (hsub1 z (by simp [hz]))
          have hle := iha (l2.erase a) hc.2 hsub'
          have hlen := List.length_erase_of_mem ha
          have hpos := List.length_pos_of_mem ha
          simp only [List.length_cons]; omega
      have hle := hpigeon (finList M) hist' (nodup_finList M) (fun e _ => hall e)
      rw [length_finList] at hle
      simp only [hist', List.length_append, List.length_singleton] at hle
      omega
    rcases hex_unvis with ⟨e0, he0⟩
    -- Key BEST propagation: if `countSrc hist' u < degOf u`, then `treeArc f u ∉ hist'`!
    have htree_unvis : ∀ u : Fin (N + 1), G.countSrc hist' u < G.degOf u → G.treeArc f u ∉ hist' := by
      intro u hlt_u hmem_t
      by_cases hd2 : G.isDeg2 u = true
      · -- At a deg-2 vertex `u`, `treeArc f u ∈ hist'` implies `firstArc f u ∈ hist'`,
        -- so BOTH `out0 u, out1 u ∈ hist'`, giving `countSrc hist' u = 2 = degOf u`, contradiction!
        have hmem_f : G.firstArc f u ∈ hist' := by
          rw [List.mem_append, List.mem_singleton] at hmem_t
          exact List.mem_append.mpr (Or.inl (inv.tree_after_first u hd2 (hmem_t.imp id Eq.symm)))
        have hboth : G.out0 u ∈ hist' ∧ G.out1 u ∈ hist' := by
          unfold firstArc at hmem_f
          have hdf : G.isDeg2 u ≠ false := by rw [hd2]; decide
          simp only [hdf] at hmem_f
          by_cases ht0 : G.treeArc f u = G.out0 u
          · simp only [ht0, ↓reduceIte] at hmem_f
            rw [ht0] at hmem_t
            exact ⟨hmem_t, hmem_f⟩
          · simp only [ht0, ↓reduceIte] at hmem_f
            have ht1 : G.treeArc f u = G.out1 u := by
              rcases G.src_cases (G.treeArc f u) with h0 | h1
              · rw [G.src_treeArc] at h0; exact False.elim (ht0 h0)
              · rw [G.src_treeArc] at h1; exact h1
            rw [ht1] at hmem_t
            exact ⟨hmem_f, hmem_t⟩
        have heq := G.countSrc_eq_deg_of_all_mem hist' hnd' u hboth.1 hboth.2
        omega
      · have hdf : G.isDeg2 u = false := by cases h : G.isDeg2 u <;> simp_all
        have ht0 : G.treeArc f u = G.out0 u := by
          rcases G.src_cases (G.treeArc f u) with h0 | h1
          · rw [G.src_treeArc] at h0; exact h0
          · rw [G.src_treeArc, G.out_deg1_eq u hdf] at h1; exact h1
        rw [ht0] at hmem_t
        have h1 : G.out1 u ∈ hist' := by rw [G.out_deg1_eq u hdf]; exact hmem_t
        have heq := G.countSrc_eq_deg_of_all_mem hist' hnd' u hmem_t h1
        omega
    -- Propagate `countSrc hist' u < degOf u` along `f` from `src e0` to `Fin.last N`!
    have hstep_prop : ∀ i : Fin N, G.countSrc hist' i.castSucc < G.degOf i.castSucc →
        G.countSrc hist' (f i) < G.degOf (f i) := by
      intro i hlt_i
      have hnt := htree_unvis i.castSucc hlt_i
      have hdst_lt := G.countDst_lt_deg_of_not_mem hist' hnd' (G.treeArc f i.castSucc) hnt
      rw [G.dst_treeArc f hvalid i, hbal (f i)] at hdst_lt
      exact hdst_lt
    have hiter_prop : ∀ (k : Nat) (x : Fin (N + 1)),
        G.countSrc hist' x < G.degOf x →
        G.countSrc hist' (iterF f k x) < G.degOf (iterF f k x) := by
      intro k
      induction k with
      | zero => intro x hx; exact hx
      | succ m ihm =>
        intro x hx
        simp only [iterF]
        split
        · rename_i hxlt
          exact ihm (f ⟨x.val, hxlt⟩) (hstep_prop ⟨x.val, hxlt⟩ hx)
        · have hxlast : x = Fin.last N := Fin.ext (by have := x.isLt; simp; omega)
          rw [← hxlast]; exact hx
    -- Apply to `x = G.src e0`: after `N` steps `iterF f N (G.src e0) = Fin.last N`!
    have h0_lt : G.countSrc hist' (G.src e0) < G.degOf (G.src e0) :=
      G.countSrc_lt_deg_of_not_mem hist' hnd' e0 he0
    have hroot_lt : G.countSrc hist' (Fin.last N) < G.degOf (Fin.last N) := by
      have hreach : iterF f N (G.src e0) = Fin.last N := by
        by_cases hlt_r : (G.src e0).val < N
        · exact (reachesRootAux_iff f N (G.src e0)).mp
            ((List.all_eq_true.mp harb) ⟨(G.src e0).val, hlt_r⟩ (mem_finList _))
        · have hlast : G.src e0 = Fin.last N := Fin.ext (by have := (G.src e0).isLt; simp; omega)
          rw [hlast, iterF_last]
      rw [← hreach]
      exact hiter_prop N (G.src e0) h0_lt
    -- Contradiction: `rootArc ∈ hist'` has `src rootArc = Fin.last N` and `degOf (Fin.last N) = 1`!
    have hroot_mem : G.rootArc ∈ hist' := by
      have h0 := inv.start_root
      have hmem0 : hist'[0]'(by simp [hist']) ∈ hist' := List.getElem_mem (by simp [hist'])
      rw [h0] at hmem0
      exact hmem0
    have hroot_eq : G.countSrc hist' (Fin.last N) = G.degOf (Fin.last N) := by
      apply G.countSrc_eq_deg_of_all_mem hist' hnd' (Fin.last N) hroot_mem
      rw [G.out_deg1_eq _ G.root_deg1]; exact hroot_mem
    omega
  · -- `v ≠ Fin.last N`: impossible for `outE ∈ hist` because `countSrc hist' v + 1 = countDst hist' v ≤ degOf v`!
    have hflow_v := hflow' v
    simp only [hv_root, ↓reduceIte, Nat.add_zero] at hflow_v
    have hdst_le := G.countDst_le_deg hist' hnd' v
    have hsrc_lt : G.countSrc hist' v < G.degOf v := by omega
    by_cases hd2 : G.isDeg2 v = true
    · -- `degOf v = 2`, so `countSrc hist' v ≤ 1`, hence `countSrc hist v ≤ 1`!
      have hdf : G.isDeg2 v ≠ false := by rw [hd2]; decide
      dsimp only [outE] at houtE_in_hist
      simp only [hdf] at houtE_in_hist
      by_cases hvis : vis v = false
      · -- `vis v = false` ⇒ `outE = firstArc f v ∉ hist` by `inv.vis_iff`!
        simp only [hvis, ↓reduceIte] at houtE_in_hist
        have htrue := (inv.vis_iff v hd2).mpr (Or.inl houtE_in_hist)
        rw [hvis] at htrue; cases htrue
      · -- `vis v = true` ⇒ `firstArc f v ∈ hist'` AND `outE = treeArc f v ∈ hist'` ⇒ `countSrc hist' v = 2`, contradiction!
        have hvist : vis v = true := by cases h : vis v <;> simp_all
        simp only [hvis] at houtE_in_hist
        have hmem_f : G.firstArc f v ∈ hist' := by
          rcases (inv.vis_iff v hd2).mp hvist with h1 | h2
          · exact List.mem_append.mpr (Or.inl h1)
          · exact List.mem_append.mpr (Or.inr (by simp [h2]))
        have hmem_t : G.treeArc f v ∈ hist' := List.mem_append.mpr (Or.inl houtE_in_hist)
        have hboth : G.out0 v ∈ hist' ∧ G.out1 v ∈ hist' := by
          unfold firstArc at hmem_f
          simp only [hdf] at hmem_f
          by_cases ht0 : G.treeArc f v = G.out0 v
          · simp only [ht0, ↓reduceIte] at hmem_f
            rw [ht0] at hmem_t
            exact ⟨hmem_t, hmem_f⟩
          · simp only [ht0, ↓reduceIte] at hmem_f
            have ht1 : G.treeArc f v = G.out1 v := by
              rcases G.src_cases (G.treeArc f v) with h0 | h1
              · rw [G.src_treeArc] at h0; exact False.elim (ht0 h0)
              · rw [G.src_treeArc] at h1; exact h1
            rw [ht1] at hmem_t
            exact ⟨hmem_f, hmem_t⟩
        have heq := G.countSrc_eq_deg_of_all_mem hist' hnd' v hboth.1 hboth.2
        omega
    · -- `isDeg2 v = false`: `degOf v = 1`, `outE = out0 v ∈ hist'`, so `countSrc hist' v = 1`, contradicting `hsrc_lt`!
      have hdf : G.isDeg2 v = false := by cases h : G.isDeg2 v <;> simp_all
      dsimp only [outE] at houtE_in_hist
      simp only [hdf, ↓reduceIte] at houtE_in_hist
      have h0 : G.out0 v ∈ hist' := List.mem_append.mpr (Or.inl houtE_in_hist)
      have h1 : G.out1 v ∈ hist' := by rw [G.out_deg1_eq v hdf]; exact h0
      have heq := G.countSrc_eq_deg_of_all_mem hist' hnd' v h0 h1
      omega

/-! ### Forward Iteration of the BEST Walk (`walkOneStep` / `walkIter`) -/

/-- One step of the BEST walk on state `(hist, cur, vis, cfg)`. -/
def walkOneStep (f : Fin N → Fin (N + 1))
    (st : List (Fin M) × Fin M × (Fin (N + 1) → Bool) × (Fin (N + 1) → Bool)) :
    List (Fin M) × Fin M × (Fin (N + 1) → Bool) × (Fin (N + 1) → Bool) :=
  let (hist, cur, vis, cfg) := st
  let v := G.dst cur
  if G.isDeg2 v = false then
    (hist ++ [cur], G.out0 v, vis, cfg)
  else
    let outE := if vis v = false then G.firstArc f v else G.treeArc f v
    let vis' := fun u => if u = v then true else vis u
    let cfg' := if vis v = false then
      fun u => if u = v then decide ((cur = G.in0 v ∧ outE = G.out1 v) ∨ (cur ≠ G.in0 v ∧ outE = G.out0 v))
               else cfg u
    else cfg
    (hist ++ [cur], outE, vis', cfg')

/-- Iterate `walkOneStep` `k` times. -/
def walkIter (f : Fin N → Fin (N + 1)) : Nat →
    (List (Fin M) × Fin M × (Fin (N + 1) → Bool) × (Fin (N + 1) → Bool)) →
    (List (Fin M) × Fin M × (Fin (N + 1) → Bool) × (Fin (N + 1) → Bool))
  | 0, st => st
  | k + 1, st => walkIter f k (G.walkOneStep f st)

theorem walkIter_succ_right (f : Fin N → Fin (N + 1)) (k : Nat)
    (st : List (Fin M) × Fin M × (Fin (N + 1) → Bool) × (Fin (N + 1) → Bool)) :
    G.walkIter f (k + 1) st = G.walkOneStep f (G.walkIter f k st) := by
  induction k generalizing st with
  | zero => rfl
  | succ m ih => exact ih (G.walkOneStep f st)

theorem walkIter_eq_walkStep (f : Fin N → Fin (N + 1)) (k : Nat)
    (hist : List (Fin M)) (cur : Fin M) (vis cfg : Fin (N + 1) → Bool) :
    (G.walkIter f k (hist, cur, vis, cfg)).1 = hist ++ (G.walkStep f k cur vis cfg).1 ∧
    (G.walkIter f k (hist, cur, vis, cfg)).2.2.2 = (G.walkStep f k cur vis cfg).2 := by
  induction k generalizing hist cur vis cfg with
  | zero => simp [walkIter, walkStep]
  | succ m ih =>
    dsimp only [walkIter, walkOneStep, walkStep]
    by_cases hd : G.isDeg2 (G.dst cur) = false
    · simp only [hd, ↓reduceIte]
      have h := ih (hist ++ [cur]) (G.out0 (G.dst cur)) vis cfg
      exact ⟨by rw [h.1, List.append_assoc]; rfl, h.2⟩
    · simp only [hd, Bool.true_eq_false, ↓reduceIte]
      let v := G.dst cur
      let outE := if vis v = false then G.firstArc f v else G.treeArc f v
      let vis' := fun u => if u = v then true else vis u
      let cfg' := if vis v = false then
        fun u => if u = v then decide ((cur = G.in0 v ∧ outE = G.out1 v) ∨ (cur ≠ G.in0 v ∧ outE = G.out0 v))
                 else cfg u
      else cfg
      have h := ih (hist ++ [cur]) outE vis' cfg'
      exact ⟨by rw [h.1, List.append_assoc]; rfl, h.2⟩

theorem walkIter_length (f : Fin N → Fin (N + 1)) (k : Nat)
    (st : List (Fin M) × Fin M × (Fin (N + 1) → Bool) × (Fin (N + 1) → Bool)) :
    (G.walkIter f k st).1.length = st.1.length + k := by
  induction k generalizing st with
  | zero => simp [walkIter]
  | succ m ih =>
    rw [G.walkIter_succ_right]
    dsimp only [walkOneStep]
    have h := ih st
    split <;> simp [h] <;> omega

/-- Initial state satisfies `WalkInv`. -/
theorem walkInv_init (f : Fin N → Fin (N + 1)) :
    G.WalkInv f [] G.rootArc (fun _ => false) (fun _ => false) where
  nodup := by simp
  cur_not_mem := by simp
  flow := fun v => by
    unfold countDst countSrc
    have hsrc : G.src G.rootArc = Fin.last N := G.src_out0 (Fin.last N)
    rw [hsrc]; simp
  vis_iff := fun v hd2 => by
    constructor
    · intro h; cases h
    · intro h
      rcases h with h1 | h2
      · cases h1
      · have hsrc1 : G.src G.rootArc = Fin.last N := G.src_out0 (Fin.last N)
        have hsrc2 : G.src (G.firstArc f v) = v := G.src_firstArc f v
        have hv : v = Fin.last N := by rw [← hsrc2, ← h2, hsrc1]
        rw [hv, G.root_deg1] at hd2; cases hd2
  tree_after_first := fun v hd2 h => by
    rcases h with h1 | h2
    · cases h1
    · have hsrc1 : G.src G.rootArc = Fin.last N := G.src_out0 (Fin.last N)
      have hsrc2 : G.src (G.treeArc f v) = v := G.src_treeArc f v
      have hv : v = Fin.last N := by rw [← hsrc2, ← h2, hsrc1]
      rw [hv, G.root_deg1] at hd2; cases hd2
  trail_valid := fun k hk => by simp at hk
  start_root := rfl
  cfg_deg1 := fun _ _ => rfl

/-- Helper: at a deg-2 vertex `v`, every outgoing arc is either `firstArc f v` or `treeArc f v`. -/
theorem src_cases_first_tree (f : Fin N → Fin (N + 1)) (v : Fin (N + 1)) (hd2 : G.isDeg2 v = true)
    (e : Fin M) (hsrc : G.src e = v) :
    e = G.firstArc f v ∨ e = G.treeArc f v := by
  have hdf : G.isDeg2 v ≠ false := by rw [hd2]; decide
  unfold firstArc; simp only [hdf]
  rcases G.src_cases e with h0 | h1
  · rw [hsrc] at h0
    by_cases ht0 : G.treeArc f v = G.out0 v
    · exact Or.inr (h0.trans ht0.symm)
    · simp only [ht0, ↓reduceIte]; exact Or.inl h0
  · rw [hsrc] at h1
    by_cases ht0 : G.treeArc f v = G.out0 v
    · simp only [ht0, ↓reduceIte]; exact Or.inl h1
    · have ht1 : G.treeArc f v = G.out1 v := by
        rcases G.src_cases (G.treeArc f v) with ha | hb
        · rw [G.src_treeArc] at ha; exact False.elim (ht0 ha)
        · rw [G.src_treeArc] at hb; exact hb
      exact Or.inr (h1.trans ht1.symm)

/-- Helper: `nextArc cfg'` matches `outE` at `cur` when `cfg'` is the newly updated bit at `v = dst cur`. -/
theorem nextArc_update_eq (v : Fin (N + 1)) (hd2 : G.isDeg2 v = true)
    (cur outE : Fin M) (hdst : G.dst cur = v) (hsrc : G.src outE = v)
    (cfg : Fin (N + 1) → Bool) :
    let b := decide ((cur = G.in0 v ∧ outE = G.out1 v) ∨ (cur ≠ G.in0 v ∧ outE = G.out0 v))
    let cfg' := fun u => if u = v then b else cfg u
    G.nextArc cfg' cur = outE := by
  intro b cfg'
  have hdf : G.isDeg2 v ≠ false := by rw [hd2]; decide
  have hout_ne : G.out0 v ≠ G.out1 v := G.out_deg2_ne v hd2
  dsimp only [nextArc]
  rw [hdst]
  simp only [hdf, cfg', ↓reduceIte]
  rcases G.src_cases outE with ho0 | ho1
  · rw [hsrc] at ho0
    by_cases hi0 : cur = G.in0 v
    · have hb : b = false := by
        dsimp only [b]; rw [decide_eq_false_iff_not]
        intro h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hout_ne (ho0.symm.trans h2)
        · exact h1 hi0
      simp [hb, hi0, ho0]
    · have hb : b = true := by
        dsimp only [b]; exact decide_eq_true (Or.inr ⟨hi0, ho0⟩)
      simp [hb, hi0, ho0]
  · rw [hsrc] at ho1
    by_cases hi0 : cur = G.in0 v
    · have hb : b = true := by
        dsimp only [b]; exact decide_eq_true (Or.inl ⟨hi0, ho1⟩)
      simp [hb, hi0, ho1]
    · have hb : b = false := by
        dsimp only [b]; rw [decide_eq_false_iff_not]
        intro h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hi0 h1
        · exact hout_ne (h2.symm.trans ho1)
      simp [hb, hi0, ho1]

/-- One step of `walkOneStep` preserves `WalkInv` as long as `hist.length + 1 < M`! -/
theorem walkOneStep_preserves_inv (f : Fin N → Fin (N + 1))
    (harb : isArb f = true) (hvalid : ∀ i : Fin N, G.adjWeight i (f i) = 1)
    {hist : List (Fin M)} {cur : Fin M} {vis cfg : Fin (N + 1) → Bool}
    (inv : G.WalkInv f hist cur vis cfg) (hlt : hist.length + 1 < M) :
    let st' := G.walkOneStep f (hist, cur, vis, cfg)
    G.WalkInv f st'.1 st'.2.1 st'.2.2.1 st'.2.2.2 := by
  let v := G.dst cur
  let outE := if G.isDeg2 v = false then G.out0 v
              else if vis v = false then G.firstArc f v else G.treeArc f v
  let vis' := if G.isDeg2 v = false then vis else (fun u => if u = v then true else vis u)
  let cfg' := if G.isDeg2 v = false then cfg
              else if vis v = false then
                fun u => if u = v then decide ((cur = G.in0 v ∧ outE = G.out1 v) ∨ (cur ≠ G.in0 v ∧ outE = G.out0 v))
                         else cfg u
              else cfg
  let hist' := hist ++ [cur]
  have hst_eq : G.walkOneStep f (hist, cur, vis, cfg) = (hist', outE, vis', cfg') := by
    dsimp only [walkOneStep, hist', outE, vis', cfg', v]
    by_cases hd : G.isDeg2 (G.dst cur) = false
    · simp only [hd, ↓reduceIte]
    · simp [hd]
  rw [hst_eq]; dsimp only
  have hnd' : hist'.Nodup := by
    rw [List.nodup_append]
    exact ⟨inv.nodup, by simp, fun a ha b hb heq => by
      simp only [List.mem_singleton] at hb; subst hb; subst heq; exact inv.cur_not_mem ha⟩
  have houtE_not_mem : outE ∉ hist' := G.walkStep_next_not_mem f harb hvalid inv hlt
  have hsrc_outE : G.src outE = v := by
    dsimp only [outE]
    split
    · exact G.src_out0 v
    · split
      · exact G.src_firstArc f v
      · exact G.src_treeArc f v
  have hflow' : ∀ u : Fin (N + 1),
      G.countDst hist' u + (if u = Fin.last N then 1 else 0) =
      G.countSrc hist' u + (if u = G.src outE then 1 else 0) := by
    intro u
    rw [hsrc_outE]
    have hcd : G.countDst hist' u = G.countDst hist u + (if u = v then 1 else 0) := by
      unfold countDst
      simp only [hist', List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
      by_cases huv : u = v
      · subst huv; simp [v]
      · have hne : G.dst cur ≠ u := Ne.symm huv
        simp [hne, huv]
    have hcs : G.countSrc hist' u = G.countSrc hist u + (if u = G.src cur then 1 else 0) := by
      unfold countSrc
      simp only [hist', List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
      by_cases hus : u = G.src cur
      · subst hus; simp
      · have hne : G.src cur ≠ u := Ne.symm hus
        simp [hne, hus]
    rw [hcd, hcs]
    have hf := inv.flow u
    omega
  have hvis_iff' : ∀ u : Fin (N + 1), G.isDeg2 u = true →
      (vis' u = true ↔ G.firstArc f u ∈ hist' ∨ outE = G.firstArc f u) := by
    intro u hu
    by_cases huv : u = v
    · rw [huv] at hu ⊢
      have hdf : G.isDeg2 v ≠ false := by rw [hu]; decide
      have hvis_true : vis' v = true := by dsimp only [vis']; simp [hdf]
      rw [hvis_true]; simp only [true_iff]
      by_cases hv0 : vis v = false
      · right; dsimp only [outE]; simp [hdf, hv0]
      · have hvt : vis v = true := by cases h : vis v <;> simp_all
        left
        rcases (inv.vis_iff v hu).mp hvt with h1 | h2
        · exact List.mem_append.mpr (Or.inl h1)
        · exact List.mem_append.mpr (Or.inr (by simp [h2]))
    · have hvis_eq : vis' u = vis u := by
        dsimp only [vis']
        split
        · rfl
        · simp [huv]
      have hout_ne : outE ≠ G.firstArc f u := by
        intro heq
        have := congrArg G.src heq
        rw [hsrc_outE, G.src_firstArc] at this
        exact huv this.symm
      rw [hvis_eq, inv.vis_iff u hu]
      simp [hist', hout_ne, eq_comm]
  have htree_after' : ∀ u : Fin (N + 1), G.isDeg2 u = true →
      (G.treeArc f u ∈ hist' ∨ outE = G.treeArc f u) → G.firstArc f u ∈ hist' := by
    intro u hu h
    rcases h with h1 | h2
    · rw [List.mem_append, List.mem_singleton] at h1
      exact List.mem_append.mpr (Or.inl (inv.tree_after_first u hu (h1.imp id Eq.symm)))
    · have huv : u = v := by
        have := congrArg G.src h2
        rw [hsrc_outE, G.src_treeArc] at this
        exact this.symm
      rw [huv] at hu h2 ⊢
      have hdf : G.isDeg2 v ≠ false := by rw [hu]; decide
      have hvist : vis v = true := by
        cases hv : vis v
        · dsimp only [outE] at h2
          simp [hdf, hv] at h2
          exact False.elim (G.firstArc_ne_treeArc f v hu h2)
        · rfl
      rcases (inv.vis_iff v hu).mp hvist with ha | hb
      · exact List.mem_append.mpr (Or.inl ha)
      · exact List.mem_append.mpr (Or.inr (by simp [hb]))
  -- Show `nextArc cfg' a = nextArc cfg a` for all `a ∈ hist`!
  have hnext_old : ∀ a ∈ hist, G.nextArc cfg' a = G.nextArc cfg a := by
    intro a ha
    by_cases hchg : G.isDeg2 v = true ∧ vis v = false
    · -- Only `cfg' v` may differ from `cfg v`; show `G.dst a ≠ v`!
      have hne_dst : G.dst a ≠ v := by
        intro hdst_a
        have hpos_dst : 1 ≤ G.countDst hist v := by
          unfold countDst
          have hm : a ∈ hist.filter (fun e => decide (G.dst e = v)) :=
            List.mem_filter.mpr ⟨ha, decide_eq_true hdst_a⟩
          exact List.length_pos_of_mem hm
        have hv_ne_root : v ≠ Fin.last N := by
          intro hEq; rw [hEq, G.root_deg1] at hchg; cases hchg.1
        have hv_ne_src : v ≠ G.src cur := fun hEq => G.loopless cur hEq.symm
        have hfl := inv.flow v
        simp only [hv_ne_root, hv_ne_src, ↓reduceIte, Nat.add_zero] at hfl
        have hpos_src : 0 < (hist.filter (fun e => decide (G.src e = v))).length := by
          unfold countSrc at hfl; omega
        cases hf_eq : hist.filter (fun e => decide (G.src e = v)) with
        | nil => rw [hf_eq] at hpos_src; simp at hpos_src
        | cons b bs =>
          have hbm : b ∈ hist.filter (fun e => decide (G.src e = v)) := by rw [hf_eq]; simp
          have hbh : b ∈ hist := (List.mem_filter.mp hbm).1
          have hbs : G.src b = v := of_decide_eq_true (List.mem_filter.mp hbm).2
          have hmf : G.firstArc f v ∈ hist := by
            rcases G.src_cases_first_tree f v hchg.1 b hbs with hbf | hbt
            · rw [← hbf]; exact hbh
            · exact inv.tree_after_first v hchg.1 (Or.inl (hbt ▸ hbh))
          have hvt := (inv.vis_iff v hchg.1).mpr (Or.inl hmf)
          rw [hchg.2] at hvt; cases hvt
      have hcfg_eq : cfg' (G.dst a) = cfg (G.dst a) := by
        dsimp only [cfg']
        have hdf : G.isDeg2 v ≠ false := by rw [hchg.1]; decide
        simp [hdf, hchg.2, hne_dst]
      dsimp only [nextArc]; rw [hcfg_eq]
    · have hcfg_same : cfg' = cfg := by
        dsimp only [cfg']
        by_cases hd : G.isDeg2 v = false
        · simp [hd]
        · have hdt : G.isDeg2 v = true := by cases h : G.isDeg2 v <;> simp_all
          have hvis_ne : vis v ≠ false := fun hv0 => hchg ⟨hdt, hv0⟩
          simp [hd, hvis_ne]
      rw [hcfg_same]
  -- Show `nextArc cfg' cur = outE`!
  have hnext_cur : G.nextArc cfg' cur = outE := by
    by_cases hd : G.isDeg2 v = false
    · have hcfg_same : cfg' = cfg := by dsimp only [cfg']; simp [hd]
      have hout_eq : outE = G.out0 v := by dsimp only [outE]; simp [hd]
      rw [hcfg_same, hout_eq]; dsimp only [nextArc]; simp [v, hd]
    · have hdt : G.isDeg2 v = true := by cases h : G.isDeg2 v <;> simp_all
      by_cases hv0 : vis v = false
      · have hcfg' : cfg' = fun u => if u = v then
            decide ((cur = G.in0 v ∧ outE = G.out1 v) ∨ (cur ≠ G.in0 v ∧ outE = G.out0 v))
            else cfg u := by dsimp only [cfg']; simp [hd, hv0]
        rw [hcfg']
        exact G.nextArc_update_eq v hdt cur outE rfl hsrc_outE cfg
      · have hvt : vis v = true := by cases h : vis v <;> simp_all
        have hcfg_same : cfg' = cfg := by dsimp only [cfg']; simp [hd, hv0]
        have hout_eq : outE = G.treeArc f v := by dsimp only [outE]; simp [hd, hv0]
        rw [hcfg_same, hout_eq]
        -- Since `vis v = true` and `cur ≠ firstArc f v`, `firstArc f v ∈ hist`!
        have hcur_ne_f : cur ≠ G.firstArc f v := by
          intro heq
          have h1 := congrArg G.src heq
          rw [G.src_firstArc] at h1
          exact G.loopless cur h1
        have hmf : G.firstArc f v ∈ hist := by
          rcases (inv.vis_iff v hdt).mp hvt with h1 | h2
          · exact h1
          · exact False.elim (hcur_ne_f h2)
        -- Find index `j < hist.length` with `hist[j] = firstArc f v`.
        rcases List.getElem_of_mem hmf with ⟨j, hj, hget_j⟩
        have hjpos : 0 < j := by
          apply Classical.byContradiction
          intro hj0
          have hjz : j = 0 := by omega
          subst hjz
          have h0 : hist[0]'hj = G.rootArc := by
            have hs := inv.start_root
            rw [List.getElem_append_left hj] at hs
            exact hs
          rw [h0] at hget_j
          have hsrc_eq := congrArg G.src hget_j
          unfold rootArc at hsrc_eq
          rw [G.src_out0, G.src_firstArc] at hsrc_eq
          rw [← hsrc_eq, G.root_deg1] at hdt; cases hdt
        let a := hist[j - 1]'(by omega)
        have ha_mem : a ∈ hist := List.getElem_mem (by omega)
        have hnext_a : G.nextArc cfg a = G.firstArc f v := by
          have ht := inv.trail_valid (j - 1) (by omega)
          have hltj : j - 1 + 1 < hist.length := by omega
          simp only [hltj, ↓reduceDIte] at ht
          have heqj : j - 1 + 1 = j := by omega
          have hget' : hist[j - 1 + 1]'hltj = hist[j]'hj := by congr 1
          rw [hget', hget_j] at ht
          exact ht
        have ha_ne_cur : a ≠ cur := fun heq => inv.cur_not_mem (heq ▸ ha_mem)
        have hnext_ne_f : G.nextArc cfg cur ≠ G.firstArc f v := by
          intro heq
          have h1 : G.nextArc cfg cur = G.nextArc cfg a := heq.trans hnext_a.symm
          exact ha_ne_cur (G.iterArc_inj cfg 1 h1).symm
        rcases G.src_cases_first_tree f v hdt (G.nextArc cfg cur) (G.src_nextArc cfg cur) with hf | ht
        · exact False.elim (hnext_ne_f hf)
        · exact ht
  refine ⟨hnd', houtE_not_mem, hflow', hvis_iff', htree_after', ?_, ?_, ?_⟩
  · intro k hk
    dsimp only
    have hlen' : hist'.length = hist.length + 1 := by simp [hist']
    by_cases hk_old : k < hist.length
    · have ha_eq : hist'[k]'hk = hist[k]'hk_old := List.getElem_append_left hk_old
      rw [ha_eq, hnext_old _ (List.getElem_mem hk_old)]
      have ht := inv.trail_valid k hk_old
      have hk1 : k + 1 < hist'.length := by omega
      simp only [hk1, ↓reduceDIte]
      by_cases hk1_old : k + 1 < hist.length
      · simp only [hk1_old, ↓reduceDIte] at ht
        rw [List.getElem_append_left hk1_old]; exact ht
      · simp only [hk1_old, ↓reduceDIte] at ht
        have hkeq : k + 1 = hist.length := by omega
        have hget_last : hist'[k + 1]'hk1 = cur := by
          dsimp only [hist']
          rw [List.getElem_append_right (by omega)]
          simp [hkeq]
        rw [hget_last]; exact ht
    · have hkeq : k = hist.length := by omega
      have hnot_lt : ¬(k + 1 < hist'.length) := by omega
      simp only [hnot_lt, ↓reduceDIte]
      have hget_cur : hist'[k]'hk = cur := by
        dsimp only [hist']
        rw [List.getElem_append_right (by omega)]
        simp [hkeq]
      rw [hget_cur]; exact hnext_cur
  · have hs := inv.start_root
    have hlen_pos : 0 < (hist ++ [cur]).length := by simp
    have h1 : (hist' ++ [outE])[0]'(by simp) = (hist ++ [cur])[0]'hlen_pos :=
      List.getElem_append_left hlen_pos
    rw [h1, hs]
  · intro u hu
    dsimp only [cfg']
    by_cases hd : G.isDeg2 v = false
    · simp [hd, inv.cfg_deg1 u hu]
    · by_cases hv0 : vis v = false
      · have hne : u ≠ v := fun heq => hd (heq ▸ hu)
        simp [hd, hv0, hne, inv.cfg_deg1 u hu]
      · simp [hd, hv0, inv.cfg_deg1 u hu]

/-- After any `k < M` steps, `walkIter` preserves `WalkInv`! -/
theorem walkIter_inv (f : Fin N → Fin (N + 1))
    (harb : isArb f = true) (hvalid : ∀ i : Fin N, G.adjWeight i (f i) = 1)
    (k : Nat) (hk : k < M) :
    let st := G.walkIter f k ([], G.rootArc, fun _ => false, fun _ => false)
    G.WalkInv f st.1 st.2.1 st.2.2.1 st.2.2.2 := by
  induction k with
  | zero => exact G.walkInv_init f
  | succ m ih =>
    have inv_m := ih (by omega)
    rw [G.walkIter_succ_right]
    have hlen : (G.walkIter f m ([], G.rootArc, fun _ => false, fun _ => false)).1.length = m := by
      rw [G.walkIter_length]; simp
    exact G.walkOneStep_preserves_inv f harb hvalid inv_m (by omega)

/-- **Main Backward BEST Theorem**: For any valid spanning in-arborescence `f`,
    1. `arbToCfg f` is a canonical single-cycle configuration (`isSingleCycle (arbToCfg f) = true`), and
    2. `cfgToArb (arbToCfg f) = f`! -/
theorem arbToCfg_singleCycle_and_inv (f : Fin N → Fin (N + 1))
    (harb : isArb f = true) (hvalid : ∀ i : Fin N, G.adjWeight i (f i) = 1) :
    G.isSingleCycle (G.arbToCfg f) = true ∧ G.cfgToArb (G.arbToCfg f) = f := by
  have hMpos : 0 < M := by have := G.rootArc.isLt; omega
  let init : List (Fin M) × Fin M × (Fin (N + 1) → Bool) × (Fin (N + 1) → Bool) :=
    ([], G.rootArc, (fun _ => false), (fun _ => false))
  let st := G.walkIter f (M - 1) init
  have inv : G.WalkInv f st.1 st.2.1 st.2.2.1 st.2.2.2 := G.walkIter_inv f harb hvalid (M - 1) (by omega)
  have hlen : st.1.length = M - 1 := by rw [G.walkIter_length]; simp [init]
  let hist' := st.1 ++ [st.2.1]
  have hlen' : hist'.length = M := by simp [hist', hlen]; omega
  have hnd' : hist'.Nodup := by
    rw [List.nodup_append]
    exact ⟨inv.nodup, by simp, fun a ha b hb heq => by
      simp only [List.mem_singleton] at hb; subst hb; subst heq; exact inv.cur_not_mem ha⟩
  -- Every arc `e : Fin M` belongs to `hist'` (since `hist'` is `Nodup` of length `M`)!
  have hall_mem : ∀ e : Fin M, e ∈ hist' := by
    intro e
    apply Classical.byContradiction
    intro hnot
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
          have hne' : z ≠ a := fun heq => hc.1 (heq ▸ hz)
          exact (List.mem_erase_of_ne hne').mpr (hsub1 z (by simp [hz]))
        have hle := iha (l2.erase a) hc.2 hsub'
        have hlen_e := List.length_erase_of_mem ha
        have hpos_e := List.length_pos_of_mem ha
        simp only [List.length_cons]; omega
    have hsub : ∀ z ∈ e :: hist', z ∈ finList M := fun z _ => mem_finList z
    have hle := hpigeon (e :: hist') (finList M) (List.nodup_cons.mpr ⟨hnot, hnd'⟩) hsub
    rw [List.length_cons, hlen', length_finList] at hle
    omega
  -- Therefore at the `M`-th step, `dst st.2.1 = Fin.last N`!
  have hdst_last : G.dst st.2.1 = Fin.last N := by
    have hcd : G.countDst hist' (Fin.last N) = G.countDst st.1 (Fin.last N) + (if Fin.last N = G.dst st.2.1 then 1 else 0) := by
      unfold countDst
      simp only [hist', List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
      by_cases heq : Fin.last N = G.dst st.2.1
      · rw [← heq]; simp
      · have hne : G.dst st.2.1 ≠ Fin.last N := Ne.symm heq
        simp [hne, heq]
    have hcs : G.countSrc hist' (Fin.last N) = G.countSrc st.1 (Fin.last N) + (if Fin.last N = G.src st.2.1 then 1 else 0) := by
      unfold countSrc
      simp only [hist', List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
      by_cases heq : Fin.last N = G.src st.2.1
      · rw [← heq]; simp
      · have hne : G.src st.2.1 ≠ Fin.last N := Ne.symm heq
        simp [hne, heq]
    have hfl := inv.flow (Fin.last N)
    simp only [↓reduceIte] at hfl
    have hsrc_r : G.countSrc hist' (Fin.last N) = 1 := by
      have h1 := G.countSrc_eq_deg_of_all_mem hist' hnd' (Fin.last N) (hall_mem _) (hall_mem _)
      unfold degOf at h1; rw [G.root_deg1] at h1; simpa using h1
    have hdst_r : G.countDst hist' (Fin.last N) = 1 := by
      have hle := G.countDst_le_deg hist' hnd' (Fin.last N)
      unfold degOf at hle; rw [G.root_deg1] at hle
      have hm : G.in0 (Fin.last N) ∈ hist'.filter (fun e => decide (G.dst e = Fin.last N)) :=
        List.mem_filter.mpr ⟨hall_mem _, decide_eq_true (G.dst_in0 _)⟩
      have hpos := List.length_pos_of_mem hm
      unfold countDst at hle ⊢; simp at hle; omega
    by_cases heq : Fin.last N = G.dst st.2.1
    · exact heq.symm
    · simp only [heq, ↓reduceIte, Nat.add_zero] at hcd
      omega
  -- Hence `arbToCfg f = st.2.2.2`!
  have harb_cfg_eq : G.arbToCfg f = st.2.2.2 := by
    unfold arbToCfg
    rw [← (G.walkIter_eq_walkStep f M [] G.rootArc (fun _ => false) (fun _ => false)).2]
    have hM_eq : M = (M - 1) + 1 := by omega
    have hstep := G.walkIter_succ_right f (M - 1) init
    rw [← hM_eq] at hstep
    change (G.walkIter f M init).2.2.2 = st.2.2.2
    rw [hstep]
    change (G.walkOneStep f st).2.2.2 = st.2.2.2
    dsimp only [walkOneStep]
    rw [hdst_last, G.root_deg1]
    simp only [↓reduceIte]
  -- Show `G.iterArc (G.arbToCfg f) t G.rootArc = hist'[t]` for all `t < M`!
  have hiter_eq : ∀ (t : Nat) (ht : t < M),
      G.iterArc (G.arbToCfg f) t G.rootArc = hist'[t]'(by omega) := by
    intro t
    induction t with
    | zero =>
      intro ht
      simp only [iterArc]
      exact inv.start_root.symm
    | succ k ihk =>
      intro hk
      rw [G.iterArc_succ_right, ihk (by omega), harb_cfg_eq]
      have hkl : k < st.1.length := by omega
      have hget_k : hist'[k]'(by omega) = st.1[k]'hkl := List.getElem_append_left hkl
      rw [hget_k]
      have ht := inv.trail_valid k hkl
      by_cases hk1 : k + 1 < st.1.length
      · simp only [hk1, ↓reduceDIte] at ht
        rw [List.getElem_append_left hk1]; exact ht
      · simp only [hk1, ↓reduceDIte] at ht
        have hkeq : k + 1 = st.1.length := by omega
        have hget_last : hist'[k + 1]'(by omega) = st.2.1 := by
          dsimp only [hist']
          rw [List.getElem_append_right (by omega)]
          simp [hkeq]
        rw [hget_last]; exact ht
  -- Part 1: `isSingleCycle (arbToCfg f) = true`!
  have hsc : G.isSingleCycle (G.arbToCfg f) = true := by
    rw [G.isSingleCycle_iff]
    intro e
    rcases List.getElem_of_mem (hall_mem e) with ⟨t, ht, hget⟩
    exact ⟨⟨t, by omega⟩, (hiter_eq t (by omega)).trans hget⟩
  -- Part 2: `cfgToArb (arbToCfg f) = f`!
  refine ⟨hsc, ?_⟩
  funext i
  unfold cfgToArb
  -- Show `G.lastExitArc (G.arbToCfg f) i = G.treeArc f i.castSucc`!
  have hlast_eq : G.lastExitArc (G.arbToCfg f) i = G.treeArc f i.castSucc := by
    by_cases hd2 : G.isDeg2 i.castSucc = true
    · -- Show `(posOf (firstArc)).val < (posOf (treeArc)).val`!
      let t_t := G.posOf (G.arbToCfg f) (G.treeArc f i.castSucc)
      let t_f := G.posOf (G.arbToCfg f) (G.firstArc f i.castSucc)
      have hlt_ft : t_f.val < t_t.val := by
        -- Run `walkIter` for `t_t.val` steps: its `cur` is `hist'[t_t.val] = treeArc f i.castSucc`
        -- and its `hist` is `hist'.take t_t.val`!
        have hprefix : ∀ (s : Nat) (hs : s < M),
            (G.walkIter f s init).1 = hist'.take s ∧
            (G.walkIter f s init).2.1 = hist'[s]'(by omega) := by
          -- Induction on `s`? Even easier: show by induction on `d` that `walkIter (s + d)` extends `walkIter s` by appending!
          have hext : ∀ (s d : Nat) (h1 : s + d < M),
              (G.walkIter f s init).1 ++ [(G.walkIter f s init).2.1] =
              ((G.walkIter f (s + d) init).1 ++ [(G.walkIter f (s + d) init).2.1]).take (s + 1) := by
            intro s d
            induction d with
            | zero =>
              intro _
              have hl : ((G.walkIter f s init).1 ++ [(G.walkIter f s init).2.1]).length = s + 1 := by
                simp [G.walkIter_length, init]
              simp only [Nat.add_zero]
              rw [← hl, List.take_length]
            | succ d' ihd =>
              intro h1
              have hprev := ihd (by omega)
              have hstep : (G.walkIter f (s + (d' + 1)) init).1 =
                  (G.walkIter f (s + d') init).1 ++ [(G.walkIter f (s + d') init).2.1] := by
                have heq : s + (d' + 1) = (s + d') + 1 := by omega
                rw [heq, G.walkIter_succ_right]
                dsimp only [walkOneStep]
                split <;> rfl
              rw [hstep, List.take_append_of_le_length]
              · exact hprev
              · simp [G.walkIter_length, init]
          intro s hs
          have h := hext s (M - 1 - s) (by omega)
          have hsum : s + (M - 1 - s) = M - 1 := by omega
          rw [hsum] at h
          change (G.walkIter f s init).1 ++ [(G.walkIter f s init).2.1] = hist'.take (s + 1) at h
          have hlen_s : (G.walkIter f s init).1.length = s := by rw [G.walkIter_length]; simp [init]
          constructor
          · have htake := congrArg (List.take s) h
            rw [List.take_take, Nat.min_eq_left (by omega)] at htake
            have htl : List.take s (G.walkIter f s init).1 = (G.walkIter f s init).1 := by
              have hlen_take := List.take_length (l := (G.walkIter f s init).1)
              rw [hlen_s] at hlen_take
              exact hlen_take
            rw [List.take_append_of_le_length (by omega), htl] at htake
            exact htake
          · have hget_s := congrArg (fun l => l[s]?) h
            have h1 : ((G.walkIter f s init).1 ++ [(G.walkIter f s init).2.1])[s]? = some (G.walkIter f s init).2.1 := by
              rw [List.getElem?_append_right (by omega), hlen_s]; simp
            have h2 : (hist'.take (s + 1))[s]? = some (hist'[s]'(by omega)) := by
              rw [List.getElem?_take_of_lt (by omega)]
              exact List.getElem?_eq_getElem (by omega)
            rw [h1, h2] at hget_s
            exact Option.some.inj hget_s
        have hst_t := hprefix t_t.val t_t.isLt
        have inv_t := G.walkIter_inv f harb hvalid t_t.val t_t.isLt
        have hcur_t : (G.walkIter f t_t.val init).2.1 = G.treeArc f i.castSucc := by
          rw [hst_t.2, ← hiter_eq t_t.val t_t.isLt]
          exact G.iterArc_posOf (G.arbToCfg f) hsc (G.treeArc f i.castSucc)
        have hmf : G.firstArc f i.castSucc ∈ (G.walkIter f t_t.val init).1 :=
          inv_t.tree_after_first i.castSucc hd2 (Or.inr hcur_t)
        rw [hst_t.1] at hmf
        rcases List.getElem_of_mem hmf with ⟨k, hk, hget_k⟩
        rw [List.length_take, hlen', Nat.min_eq_left (by have := t_t.isLt; omega)] at hk
        rw [List.getElem_take] at hget_k
        have heq_pos : t_f = ⟨k, by have := t_t.isLt; omega⟩ := by
          dsimp only [t_f]
          rw [← hget_k, ← hiter_eq k (by have := t_t.isLt; omega)]
          exact G.posOf_iterArc (G.arbToCfg f) hsc ⟨k, by have := t_t.isLt; omega⟩
        rw [heq_pos]; exact hk
      unfold lastExitArc
      have hdf : G.isDeg2 i.castSucc ≠ false := by rw [hd2]; decide
      by_cases ht0 : G.treeArc f i.castSucc = G.out0 i.castSucc
      · have hf1 : G.firstArc f i.castSucc = G.out1 i.castSucc := by
          unfold firstArc; simp [hdf, ht0]
        dsimp only [t_f, t_t] at hlt_ft
        rw [ht0, hf1] at hlt_ft
        have hge : (G.posOf (G.arbToCfg f) (G.out0 i.castSucc)).val ≥
                   (G.posOf (G.arbToCfg f) (G.out1 i.castSucc)).val := by omega
        rw [ht0]; simp [hge]
      · have ht1 : G.treeArc f i.castSucc = G.out1 i.castSucc := by
          rcases G.src_cases (G.treeArc f i.castSucc) with h0 | h1
          · rw [G.src_treeArc] at h0; exact False.elim (ht0 h0)
          · rw [G.src_treeArc] at h1; exact h1
        have hf0 : G.firstArc f i.castSucc = G.out0 i.castSucc := by
          unfold firstArc; simp [hdf, ht0]
        dsimp only [t_f, t_t] at hlt_ft
        rw [ht1, hf0] at hlt_ft
        have hnge : ¬((G.posOf (G.arbToCfg f) (G.out0 i.castSucc)).val ≥
                      (G.posOf (G.arbToCfg f) (G.out1 i.castSucc)).val) := by omega
        rw [ht1]; simp [hnge]
    · have hdf : G.isDeg2 i.castSucc = false := by cases h : G.isDeg2 i.castSucc <;> simp_all
      have h01 := G.out_deg1_eq i.castSucc hdf
      unfold lastExitArc treeArc
      simp only [h01, Fin.val_castSucc, i.isLt, ↓reduceDIte]
      split <;> split <;> rfl
  rw [hlast_eq]
  exact G.dst_treeArc f hvalid i

/-! ### Left Inverse: `arbToCfg (cfgToArb cfg) = cfg` for Canonical Single-Cycle `cfg` -/

/-- Helper: at a deg-2 vertex `v`, if `nextArc cfg1 cur = nextArc cfg2 cur` (with `dst cur = v`),
    then `cfg1 v = cfg2 v`! -/
theorem cfg_eq_of_nextArc_eq (cfg1 cfg2 : Fin (N + 1) → Bool) (cur : Fin M)
    (hd2 : G.isDeg2 (G.dst cur) = true) (h : G.nextArc cfg1 cur = G.nextArc cfg2 cur) :
    cfg1 (G.dst cur) = cfg2 (G.dst cur) := by
  dsimp only [nextArc] at h
  generalize hv : G.dst cur = v at hd2 h ⊢
  have hdf : G.isDeg2 v ≠ false := by rw [hd2]; decide
  have hout_ne : G.out0 v ≠ G.out1 v := G.out_deg2_ne v hd2
  simp only [hdf] at h
  cases h1 : cfg1 v <;> cases h2 : cfg2 v
  · rfl
  · simp [h1, h2] at h
    by_cases hi : cur = G.in0 v
    · simp [hi] at h; exact False.elim (hout_ne h)
    · simp [hi] at h; exact False.elim (hout_ne h.symm)
  · simp [h1, h2] at h
    by_cases hi : cur = G.in0 v
    · simp [hi] at h; exact False.elim (hout_ne h.symm)
    · simp [hi] at h; exact False.elim (hout_ne h)
  · rfl

/-- For any single-cycle `cfg`, `treeArc (cfgToArb cfg) i.castSucc = lastExitArc cfg i`! -/
theorem treeArc_cfgToArb (cfg : Fin (N + 1) → Bool) (i : Fin N) :
    G.treeArc (G.cfgToArb cfg) i.castSucc = G.lastExitArc cfg i := by
  unfold treeArc cfgToArb
  simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
  by_cases hd2 : G.isDeg2 i.castSucc = true
  · have hdiff : G.dst (G.out0 i.castSucc) ≠ G.dst (G.out1 i.castSucc) := fun heq =>
      G.out_deg2_ne i.castSucc hd2 (G.simple _ _ ((G.src_out0 _).trans (G.src_out1 _).symm) heq)
    unfold lastExitArc
    by_cases hp : (G.posOf cfg (G.out0 i.castSucc)).val ≥ (G.posOf cfg (G.out1 i.castSucc)).val
    · simp [hp]
    · simp [hp, hdiff]
  · have hdf : G.isDeg2 i.castSucc = false := by cases h : G.isDeg2 i.castSucc <;> simp_all
    have h01 := G.out_deg1_eq i.castSucc hdf
    unfold lastExitArc
    simp only [h01]
    split <;> split <;> rfl

/-- **Main Forward-Backward Inverse**: For any canonical single-cycle `cfg`,
    `arbToCfg (cfgToArb cfg) = cfg`! -/
theorem arbToCfg_cfgToArb (cfg : Fin (N + 1) → Bool)
    (hcan : G.isCanonicalCfg cfg = true) (hsc : G.isSingleCycle cfg = true) :
    G.arbToCfg (G.cfgToArb cfg) = cfg := by
  let f := G.cfgToArb cfg
  have hMpos : 0 < M := by have := G.rootArc.isLt; omega
  -- At every deg-2 vertex `v`, `posOf (firstArc f v) < posOf (treeArc f v)`!
  have hpos_ft : ∀ v : Fin (N + 1), G.isDeg2 v = true →
      (G.posOf cfg (G.firstArc f v)).val < (G.posOf cfg (G.treeArc f v)).val := by
    intro v hd2
    have hltN : v.val < N := by
      have := v.isLt
      have hne : v ≠ Fin.last N := fun h => by rw [h, G.root_deg1] at hd2; cases hd2
      have hvne : v.val ≠ N := fun h => hne (Fin.ext (by simpa using h))
      omega
    let i : Fin N := ⟨v.val, hltN⟩
    have hv_eq : v = i.castSucc := Fin.ext rfl
    rw [hv_eq, G.treeArc_cfgToArb cfg i]
    have hle := G.lastExitArc_pos_ge cfg i (G.firstArc f i.castSucc) (G.src_firstArc f i.castSucc)
    have hne_arc : G.firstArc f i.castSucc ≠ G.lastExitArc cfg i := by
      rw [← G.treeArc_cfgToArb cfg i]
      exact G.firstArc_ne_treeArc f i.castSucc (hv_eq ▸ hd2)
    have hne_pos : G.posOf cfg (G.firstArc f i.castSucc) ≠ G.posOf cfg (G.lastExitArc cfg i) := by
      intro heq
      have h1 := G.iterArc_posOf cfg hsc (G.firstArc f i.castSucc)
      have h2 := G.iterArc_posOf cfg hsc (G.lastExitArc cfg i)
      rw [heq] at h1; exact hne_arc (h1.symm.trans h2)
    have hne_val : (G.posOf cfg (G.firstArc f i.castSucc)).val ≠ (G.posOf cfg (G.lastExitArc cfg i)).val :=
      fun hv => hne_pos (Fin.ext hv)
    omega
  -- Simulation invariant along `walkIter f k`:
  let init : List (Fin M) × Fin M × (Fin (N + 1) → Bool) × (Fin (N + 1) → Bool) :=
    ([], G.rootArc, (fun _ => false), (fun _ => false))
  have hsim : ∀ k ≤ M,
      let st := G.walkIter f k init
      st.2.1 = G.iterArc cfg k G.rootArc ∧
      (∀ v : Fin (N + 1), G.isDeg2 v = true →
        (st.2.2.1 v = true ↔ (G.posOf cfg (G.firstArc f v)).val ≤ k)) ∧
      (∀ v : Fin (N + 1), G.isDeg2 v = true → st.2.2.1 v = true → st.2.2.2 v = cfg v) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨rfl, fun v hd2 => ?_, fun _ _ h => by cases h⟩
      constructor
      · intro h; cases h
      · intro hle
        have hz : (G.posOf cfg (G.firstArc f v)).val = 0 := by omega
        have hEq := G.iterArc_posOf cfg hsc (G.firstArc f v)
        rw [hz] at hEq
        have hsrc := congrArg G.src hEq
        simp only [iterArc] at hsrc
        unfold rootArc at hsrc
        rw [G.src_out0, G.src_firstArc] at hsrc
        rw [← hsrc, G.root_deg1] at hd2; cases hd2
    | succ m ih =>
      intro hm
      have ⟨hcur, hvis, hcfg⟩ := ih (by omega)
      rw [G.walkIter_succ_right]
      let st := G.walkIter f m init
      let v := G.dst st.2.1
      let e_next := G.iterArc cfg (m + 1) G.rootArc
      have he_next : e_next = G.nextArc cfg st.2.1 := by
        dsimp only [e_next]; rw [G.iterArc_succ_right, ← hcur]
      have hsrc_next : G.src e_next = v := by rw [he_next]; exact G.src_nextArc cfg st.2.1
      dsimp only [walkOneStep]
      change (let st' := if G.isDeg2 v = false then (st.1 ++ [st.2.1], G.out0 v, st.2.2.1, st.2.2.2)
        else
          let outE := if st.2.2.1 v = false then G.firstArc f v else G.treeArc f v
          let vis' := fun u => if u = v then true else st.2.2.1 u
          let cfg' := if st.2.2.1 v = false then
            fun u => if u = v then decide ((st.2.1 = G.in0 v ∧ outE = G.out1 v) ∨ (st.2.1 ≠ G.in0 v ∧ outE = G.out0 v))
                     else st.2.2.2 u
          else st.2.2.2
          (st.1 ++ [st.2.1], outE, vis', cfg')
        st'.2.1 = e_next ∧
        (∀ u : Fin (N + 1), G.isDeg2 u = true →
          (st'.2.2.1 u = true ↔ (G.posOf cfg (G.firstArc f u)).val ≤ m + 1)) ∧
        (∀ u : Fin (N + 1), G.isDeg2 u = true → st'.2.2.1 u = true → st'.2.2.2 u = cfg u))
      by_cases hd : G.isDeg2 v = false
      · simp only [hd, ↓reduceIte]
        refine ⟨?_, ?_, hcfg⟩
        · rw [he_next]; dsimp only [nextArc]; simp [v, hd]
        · intro u hu
          rw [hvis u hu]
          constructor
          · intro hle; omega
          · intro hle
            have hne_eq : (G.posOf cfg (G.firstArc f u)).val ≠ m + 1 := by
              intro heq
              have h1 := G.iterArc_posOf cfg hsc (G.firstArc f u)
              rw [heq] at h1
              have hsrc := congrArg G.src h1
              rw [hsrc_next, G.src_firstArc] at hsrc
              rw [hsrc, hu] at hd; cases hd
            omega
      · have hdt : G.isDeg2 v = true := by cases h : G.isDeg2 v <;> simp_all
        simp only [hd, Bool.true_eq_false, ↓reduceIte]
        -- Since `v` is deg-2, `v ≠ Fin.last N`, so `e_next ≠ rootArc`, hence `m + 1 < M`!
        have hm1_lt : m + 1 < M := by
          apply Classical.byContradiction
          intro hge
          have heqM : m + 1 = M := by omega
          have h1 : e_next = G.rootArc := by
            dsimp only [e_next]; rw [heqM]; exact (G.singleCycle_bij cfg hsc).2
          have hsrc := congrArg G.src h1
          rw [hsrc_next] at hsrc
          unfold rootArc at hsrc
          rw [G.src_out0] at hsrc
          rw [hsrc, G.root_deg1] at hdt; cases hdt
        have hpos_next : (G.posOf cfg e_next).val = m + 1 := by
          have := G.posOf_iterArc cfg hsc ⟨m + 1, hm1_lt⟩
          exact congrArg Fin.val this
        have hout_eq : (if st.2.2.1 v = false then G.firstArc f v else G.treeArc f v) = e_next := by
          by_cases hv0 : st.2.2.1 v = false
          · simp only [hv0, ↓reduceIte]
            have hgt : m < (G.posOf cfg (G.firstArc f v)).val := by
              have hnot : ¬((G.posOf cfg (G.firstArc f v)).val ≤ m) := fun hle => by
                have := (hvis v hdt).mpr hle; rw [hv0] at this; cases this
              omega
            have hlt_ft := hpos_ft v hdt
            rcases G.src_cases_first_tree f v hdt e_next hsrc_next with hf | ht
            · exact hf.symm
            · rw [ht] at hpos_next; omega
          · have hvt : st.2.2.1 v = true := by cases h : st.2.2.1 v <;> simp_all
            simp only [hv0]
            have hle : (G.posOf cfg (G.firstArc f v)).val ≤ m := (hvis v hdt).mp hvt
            rcases G.src_cases_first_tree f v hdt e_next hsrc_next with hf | ht
            · rw [hf] at hpos_next; omega
            · exact ht.symm
        refine ⟨hout_eq, ?_, ?_⟩
        · intro u hu
          by_cases huv : u = v
          · rw [huv] at hu ⊢
            simp only [↓reduceIte, true_iff]
            by_cases hv0 : st.2.2.1 v = false
            · have hf_eq : G.firstArc f v = e_next := by simp [hv0] at hout_eq; exact hout_eq
              rw [hf_eq, hpos_next]
              exact Nat.le_refl _
            · have hvt : st.2.2.1 v = true := by cases h : st.2.2.1 v <;> simp_all
              have hle := (hvis v hu).mp hvt; omega
          · simp only [huv, ↓reduceIte]
            rw [hvis u hu]
            constructor
            · intro hle; omega
            · intro hle
              have hne_eq : (G.posOf cfg (G.firstArc f u)).val ≠ m + 1 := by
                intro heq
                have h1 := G.iterArc_posOf cfg hsc (G.firstArc f u)
                rw [heq] at h1
                have hsrc := congrArg G.src h1
                rw [hsrc_next, G.src_firstArc] at hsrc
                exact huv hsrc.symm
              omega
        · intro u hu hvis_u
          by_cases huv : u = v
          · rw [huv] at hu ⊢
            by_cases hv0 : st.2.2.1 v = false
            · simp only [hv0, ↓reduceIte]
              let outE := G.firstArc f v
              let b := decide ((st.2.1 = G.in0 v ∧ outE = G.out1 v) ∨ (st.2.1 ≠ G.in0 v ∧ outE = G.out0 v))
              let cfg' := fun w => if w = v then b else st.2.2.2 w
              have h1 : G.nextArc cfg' st.2.1 = outE :=
                G.nextArc_update_eq v hu st.2.1 outE rfl (G.src_firstArc f v) st.2.2.2
              have h2 : outE = G.nextArc cfg st.2.1 := by
                have : outE = e_next := by dsimp only [outE]; simp [hv0] at hout_eq; exact hout_eq
                exact this.trans he_next
              have h3 := G.cfg_eq_of_nextArc_eq cfg' cfg st.2.1 hu (h1.trans h2)
              change (if v = v then b else st.2.2.2 v) = cfg v at h3
              simp only [↓reduceIte] at h3
              exact h3
            · have hvt : st.2.2.1 v = true := by cases h : st.2.2.1 v <;> simp_all
              simp [hv0]
              exact hcfg v hu hvt
          · by_cases hv0 : st.2.2.1 v = false
            · simp only [hv0, huv, ↓reduceIte] at hvis_u ⊢
              exact hcfg u hu hvis_u
            · simp only [hv0, huv, ↓reduceIte] at hvis_u ⊢
              exact hcfg u hu hvis_u
  have ⟨_, hvisM, hcfgM⟩ := hsim M (Nat.le_refl M)
  have harb_eq : G.arbToCfg f = (G.walkIter f M init).2.2.2 :=
    (G.walkIter_eq_walkStep f M [] G.rootArc (fun _ => false) (fun _ => false)).2.symm
  funext v
  rw [harb_eq]
  by_cases hd2 : G.isDeg2 v = true
  · have hleM : (G.posOf cfg (G.firstArc f v)).val ≤ M := by
      have := (G.posOf cfg (G.firstArc f v)).isLt; omega
    exact hcfgM v hd2 ((hvisM v hd2).mpr hleM)
  · have hdf : G.isDeg2 v = false := by cases h : G.isDeg2 v <;> simp_all
    have h1 : G.arbToCfg f v = false := by
      have hc := G.arbToCfg_canonical f
      simp only [isCanonicalCfg, List.all_eq_true, decide_eq_true_eq] at hc
      exact hc v (mem_finList v) hdf
    have h2 : cfg v = false := by
      simp only [isCanonicalCfg, List.all_eq_true, decide_eq_true_eq] at hcan
      exact hcan v (mem_finList v) hdf
    rw [← harb_eq, h1, h2]

/-! ### Enumeration of All Boolean Functions and Final BEST + Matrix-Tree Theorem -/

/-- All functions `Fin k → Bool` (`2^k` elements, `Nodup`). -/
def allBoolFuns : (k : Nat) → List (Fin k → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 =>
    (allBoolFuns k).flatMap (fun f =>
      [false, true].map (fun b =>
        fun i : Fin (k + 1) => if h : i.val < k then f ⟨i.val, h⟩ else b))

theorem nodup_allBoolFuns (k : Nat) : (allBoolFuns k).Nodup := by
  have hfm : ∀ {α β : Type} (l : List α) (g : α → List β),
      l.Nodup → (∀ a ∈ l, (g a).Nodup) →
      (∀ a1 ∈ l, ∀ a2 ∈ l, a1 ≠ a2 → ∀ b, b ∈ g a1 → b ∈ g a2 → False) →
      (l.flatMap g).Nodup := by
    intro α β l g hnd hndg hdisj
    induction l with
    | nil => simp
    | cons a as ih =>
      have hc := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨hndg a (by simp),
        ih hc.2 (fun x hx => hndg x (by simp [hx]))
          (fun x hx y hy hxy b h1 h2 => hdisj x (by simp [hx]) y (by simp [hy]) hxy b h1 h2),
        fun b hb1 c hc2 hbc => ?_⟩
      subst hbc
      rcases List.mem_flatMap.mp hc2 with ⟨x, hx, hbx⟩
      have hne : a ≠ x := fun heq => hc.1 (heq ▸ hx)
      exact hdisj a (by simp) x (by simp [hx]) hne b hb1 hbx
  induction k with
  | zero => simp [allBoolFuns]
  | succ m ih =>
    unfold allBoolFuns
    apply hfm _ _ ih
    · intro f _
      apply nodup_map_inj (by decide : ([false, true] : List Bool).Nodup)
      intro b1 b2 heq
      have h := congrFun heq (Fin.last m)
      simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte] at h
      exact h
    · intro f1 _ f2 _ hne g hg1 hg2
      rcases List.mem_map.mp hg1 with ⟨b1, _, rfl⟩
      rcases List.mem_map.mp hg2 with ⟨b2, _, hEq⟩
      apply hne
      funext i
      have h := congrFun hEq i.castSucc
      simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte] at h
      exact h.symm

theorem mem_allBoolFuns {k : Nat} (f : Fin k → Bool) : f ∈ allBoolFuns k := by
  induction k with
  | zero =>
    simp only [allBoolFuns, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ m ih =>
    unfold allBoolFuns
    rw [List.mem_flatMap]
    refine ⟨fun i => f i.castSucc, ih _, ?_⟩
    rw [List.mem_map]
    refine ⟨f (Fin.last m), by cases f (Fin.last m) <;> simp, ?_⟩
    funext i
    by_cases h : i.val < m
    · simp only [h, ↓reduceDIte]; rfl
    · simp only [h, ↓reduceDIte]
      have hlast : i = Fin.last m := Fin.ext (by have := i.isLt; simp; omega)
      rw [hlast]

/-- List of all canonical single-cycle configurations of `G`. -/
def singleCycleCfgs : List (Fin (N + 1) → Bool) :=
  (allBoolFuns (N + 1)).filter (fun cfg => G.isCanonicalCfg cfg && G.isSingleCycle cfg)

/-- List of all valid spanning in-arborescences of `G` rooted at `Fin.last N`. -/
def validArbs : List (Fin N → Fin (N + 1)) :=
  (allFuns N (N + 1)).filter (fun f => isArb f && (finList N).all (fun i => decide (G.adjWeight i (f i) = 1)))

/-- **BEST Theorem (Bijection Count)** for `(1, 2)`-balanced simple loopless digraphs:
    `#singleCycleCfgs = #validArbs`! -/
theorem best_count_eq : G.singleCycleCfgs.length = G.validArbs.length := by
  apply length_eq_of_bij
    (nodup_filter (nodup_allBoolFuns (N + 1)) _)
    (nodup_filter (nodup_allFuns N (N + 1)) _)
    G.cfgToArb G.arbToCfg
  · intro cfg hcfg
    have hpred := (List.mem_filter.mp hcfg).2
    simp only [Bool.and_eq_true] at hpred
    rw [List.mem_filter]
    refine ⟨mem_allFuns _, ?_⟩
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨G.cfgToArb_isArb cfg hpred.2, fun i _ => G.cfgToArb_valid cfg i⟩
  · intro f hf
    have hpred := (List.mem_filter.mp hf).2
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hpred
    have hvalid : ∀ i : Fin N, G.adjWeight i (f i) = 1 := fun i => hpred.2 i (mem_finList i)
    rw [List.mem_filter]
    refine ⟨mem_allBoolFuns _, ?_⟩
    simp only [Bool.and_eq_true]
    exact ⟨G.arbToCfg_canonical f, (G.arbToCfg_singleCycle_and_inv f hpred.1 hvalid).1⟩
  · intro cfg hcfg
    have hpred := (List.mem_filter.mp hcfg).2
    simp only [Bool.and_eq_true] at hpred
    exact G.arbToCfg_cfgToArb cfg hpred.1 hpred.2
  · intro f hf
    have hpred := (List.mem_filter.mp hf).2
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hpred
    have hvalid : ∀ i : Fin N, G.adjWeight i (f i) = 1 := fun i => hpred.2 i (mem_finList i)
    exact (G.arbToCfg_singleCycle_and_inv f hpred.1 hvalid).2

/-- **BEST + Matrix-Tree Theorem**:
    The number of canonical single-cycle Eulerian circuits equals `det (outLaplacian G.adjWeight)`! -/
theorem best_det_eq :
    (G.singleCycleCfgs.length : Int) = det (outLaplacian G.adjWeight) := by
  rw [G.best_count_eq, det_outLaplacian_eq_arb_sum G.adjWeight G.adjWeight_loopless]
  -- Every `f` has `funWeight G.adjWeight f = 1` if all `adjWeight i (f i) = 1`, else `0`!
  have hwt : ∀ f : Fin N → Fin (N + 1),
      funWeight G.adjWeight f =
      if (finList N).all (fun i => decide (G.adjWeight i (f i) = 1)) then 1 else 0 := by
    intro f
    by_cases hall : (finList N).all (fun i => decide (G.adjWeight i (f i) = 1)) = true
    · simp only [hall, ↓reduceIte]
      have h1 : ∀ i : Fin N, (G.adjWeight i (f i) : Int) = 1 := fun i => by
        have := of_decide_eq_true ((List.all_eq_true.mp hall) i (mem_finList i))
        rw [this]; rfl
      unfold funWeight
      rw [finProd_congr h1, finProd_const, CRing.pow_int]
      have hone : ∀ k : Nat, (1 : Int) ^ k = 1 := fun k => by
        induction k with
        | zero => rfl
        | succ m ih => simp [Int.pow_succ, ih]
      exact hone N
    · simp only [hall]
      have hex : ∃ i : Fin N, G.adjWeight i (f i) = 0 := by
        apply Classical.byContradiction
        intro hno
        apply hall
        rw [List.all_eq_true]
        intro i _
        rw [decide_eq_true_eq]
        have h01 : G.adjWeight i (f i) = 0 ∨ G.adjWeight i (f i) = 1 := by
          unfold adjWeight; split <;> first | exact Or.inr rfl | exact Or.inl rfl
        rcases h01 with h0 | h1
        · exact False.elim (hno ⟨i, h0⟩)
        · exact h1
      rcases hex with ⟨i0, hi0⟩
      unfold funWeight
      have hzero : ∀ (k : Nat) (g : Fin k → Int) (j : Fin k), g j = 0 → finProd (R := Int) g = 0 := by
        intro k
        induction k with
        | zero => intro _ j; exact Fin.elim0 j
        | succ m ihm =>
          intro g j hj
          by_cases hlt : j.val < m
          · have hj_eq : (⟨j.val, hlt⟩ : Fin m).castSucc = j := Fin.ext rfl
            have h1 := ihm (fun x => g x.castSucc) ⟨j.val, hlt⟩ (by rw [hj_eq]; exact hj)
            show CRing.mul (finProd (R := Int) (fun x => g x.castSucc)) (g (Fin.last m)) = 0
            rw [h1]; exact Int.zero_mul _
          · have hlast : j = Fin.last m := Fin.ext (by have := j.isLt; simp; omega)
            rw [hlast] at hj
            show CRing.mul (finProd (R := Int) (fun x => g x.castSucc)) (g (Fin.last m)) = 0
            rw [hj]; exact Int.mul_zero _
      exact hzero N (fun i => (G.adjWeight i (f i) : Int)) i0 (by rw [hi0]; rfl)
  -- Now compare `(validArbs.length : Int)` with `listSum ((allFuns.filter isArb).map (funWeight G.adjWeight))`!
  have hsum_len : ∀ (l : List (Fin N → Fin (N + 1))),
      ((l.filter (fun f => isArb f && (finList N).all (fun i => decide (G.adjWeight i (f i) = 1)))).length : Int) =
      listSum (R := Int) ((l.filter isArb).map (funWeight G.adjWeight)) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons]
      cases ha : isArb x
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih]
      · simp only [Bool.true_and, ↓reduceIte, List.map_cons, listSum_cons, hwt x]
        cases hv : (finList N).all (fun i => decide (G.adjWeight i (x i) = 1))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih]; exact (Int.zero_add _).symm
        · simp only [↓reduceIte, List.length_cons, Int.natCast_add, Int.natCast_one]
          rw [ih]; exact Int.add_comm _ 1
  exact hsum_len (allFuns N (N + 1))

end Deg12Digraph

end A400778
