/-
  Remoteness/ChainTree.lean

  Parametric first-principles construction of rooted trees via parent pointers and
  chain decompositions, specialized to 3-branch caterpillar trees `(L1, L2, P0, P1, P2)`:
  - `ParentTree`: any decreasing parent map on `Fin n` yields an `IsTree` with an exact degree formula
  - `ChainTiling`: contiguous chain intervals `[1, n)` yield a `ParentTree`, exact vertex degrees,
    and an explicit `IsSegmentDecomp`
  - `ThreeBranchSpec`: general 3-branch `(Δ, 3)`-tree with spine `b₀ —(L₁)— b₁ —(L₂)— b₂`
    and pendant lists `P₀, P₁, P₂`, proving `IsTree`, `numBranchVertices = 3`,
    `HasSegmentSequence`, and the exact closed-form transmission of every leaf.
-/

import Remoteness.Segment

namespace Remoteness

/-! ### Part 1: Rooted Trees via Decreasing Parent Maps -/

structure ParentTree (n : Nat) where
  hn : 0 < n
  parent : Fin n → Fin n
  hdec : ∀ v : Fin n, 0 < v.val → (parent v).val < v.val

namespace ParentTree

def root {n : Nat} (pt : ParentTree n) : Fin n := ⟨0, pt.hn⟩

def depth {n : Nat} (pt : ParentTree n) : Fin n → Nat
  | v => if h : 0 < v.val then pt.depth (pt.parent v) + 1 else 0
termination_by v => v.val
decreasing_by exact pt.hdec v h

theorem depth_root {n : Nat} (pt : ParentTree n) : pt.depth pt.root = 0 := by
  rw [depth]
  simp [root]

theorem depth_step {n : Nat} (pt : ParentTree n) {v : Fin n} (hv : 0 < v.val) :
    pt.depth v = pt.depth (pt.parent v) + 1 := by
  rw [depth]
  simp [hv]

def toGraph {n : Nat} (pt : ParentTree n) : SimpleGraph n where
  adj u v :=
    (decide (0 < u.val) && decide (pt.parent u = v)) ||
    (decide (0 < v.val) && decide (pt.parent v = u))
  symm u v := Bool.or_comm _ _
  loopless u := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    constructor <;> (
      by_cases hu : 0 < u.val
      · right
        intro heq
        have hlt := pt.hdec u hu
        rw [heq] at hlt
        omega
      · left; exact hu)

theorem adj_iff {n : Nat} (pt : ParentTree n) (u v : Fin n) :
    pt.toGraph.adj u v = true ↔
      (0 < u.val ∧ pt.parent u = v) ∨ (0 < v.val ∧ pt.parent v = u) := by
  simp [toGraph]

theorem adj_parent {n : Nat} (pt : ParentTree n) {v : Fin n} (hv : 0 < v.val) :
    pt.toGraph.adj v (pt.parent v) = true :=
  (pt.adj_iff v (pt.parent v)).mpr (Or.inl ⟨hv, rfl⟩)

theorem adj_of_parent {n : Nat} (pt : ParentTree n) {v : Fin n} (hv : 0 < v.val) :
    pt.toGraph.adj (pt.parent v) v = true :=
  (pt.adj_iff (pt.parent v) v).mpr (Or.inr ⟨hv, rfl⟩)

def walkToRoot {n : Nat} (pt : ParentTree n) : (v : Fin n) → Walk pt.toGraph v pt.root
  | v =>
    if h : 0 < v.val then
      Walk.cons (pt.adj_parent h) (pt.walkToRoot (pt.parent v))
    else
      have hEq : pt.root = v := Fin.ext (by simp [root]; omega)
      cast (congrArg (fun x => Walk pt.toGraph x pt.root) hEq) (Walk.nil pt.root)
termination_by v => v.val
decreasing_by exact pt.hdec v h

theorem toGraph_isConnected {n : Nat} (pt : ParentTree n) : IsConnected pt.toGraph := by
  intro u v
  exact ⟨(pt.walkToRoot u).append (pt.walkToRoot v).reverse⟩

/-- Once a simple walk takes a downward step (`parent b = a`), every subsequent step is downward,
    so the endpoint has strictly greater depth than the start. -/
private theorem downward_lock {n : Nat} (pt : ParentTree n) :
    ∀ {a b c : Fin n} (h : pt.toGraph.adj a b = true) (rest : Walk pt.toGraph b c),
      (Walk.cons h rest).verts.Nodup →
      0 < b.val → pt.parent b = a →
      pt.depth a < pt.depth c := by
  intro a b c h rest hnd hb hpb
  induction rest generalizing a with
  | nil _ =>
    have hd := pt.depth_step hb
    rw [hpb] at hd
    omega
  | @cons b' d c' hbd rest' ih =>
    have hnd_rest : (Walk.cons hbd rest').verts.Nodup := (List.nodup_cons.mp hnd).2
    have ha_not : a ∉ (Walk.cons hbd rest').verts := (List.nodup_cons.mp hnd).1
    have had : d ≠ a := by
      intro heq; subst heq
      exact ha_not (List.mem_cons_of_mem _ rest'.start_mem_verts)
    rcases (pt.adj_iff b' d).mp hbd with ⟨_, hpb'⟩ | ⟨hd_pos, hpd⟩
    · exfalso; exact had (hpb'.symm.trans hpb)
    · have hlt := ih hbd hnd_rest hd_pos hpd
      have hdb := pt.depth_step hb
      rw [hpb] at hdb
      omega

private theorem acyclic_aux {n : Nat} (pt : ParentTree n) :
    ∀ (k : Nat) {u v : Fin n} (p₁ p₂ : Walk pt.toGraph u v),
      p₁.len + p₂.len ≤ k →
      p₁.verts.Nodup → p₂.verts.Nodup →
      p₁.verts = p₂.verts := by
  intro k
  induction k with
  | zero =>
    intro u v p₁ p₂ hlen _ _
    cases p₁ with
    | nil _ =>
      cases p₂ with
      | nil _ => rfl
      | cons _ _ => simp [Walk.len] at hlen
    | cons _ _ => simp [Walk.len] at hlen
  | succ k ih =>
    intro u v p₁ p₂ hlen hnd₁ hnd₂
    by_cases huv : u = v
    · subst huv
      cases p₁ with
      | cons _ rest₁ =>
        exfalso
        exact (List.nodup_cons.mp hnd₁).1 rest₁.end_mem_verts
      | nil _ =>
        cases p₂ with
        | nil _ => rfl
        | cons _ rest₂ =>
          exfalso
          exact (List.nodup_cons.mp hnd₂).1 rest₂.end_mem_verts
    · cases p₁ with
      | nil _ => exact absurd rfl huv
      | @cons _ x₁ _ h₁ r₁ =>
        cases p₂ with
        | nil _ => exact absurd rfl huv
        | @cons _ x₂ _ h₂ r₂ =>
          by_cases hdep : pt.depth v ≤ pt.depth u
          · have hx₁ : 0 < u.val ∧ pt.parent u = x₁ := by
              rcases (pt.adj_iff u x₁).mp h₁ with hup | ⟨hx1p, hpx1⟩
              · exact hup
              · exfalso
                have hlt := pt.downward_lock h₁ r₁ hnd₁ hx1p hpx1
                omega
            have hx₂ : 0 < u.val ∧ pt.parent u = x₂ := by
              rcases (pt.adj_iff u x₂).mp h₂ with hup | ⟨hx2p, hpx2⟩
              · exact hup
              · exfalso
                have hlt := pt.downward_lock h₂ r₂ hnd₂ hx2p hpx2
                omega
            have hx_eq : x₁ = x₂ := hx₁.2.symm.trans hx₂.2
            subst hx_eq
            have hrec := ih r₁ r₂ (by simp [Walk.len] at hlen; omega)
              (List.nodup_cons.mp hnd₁).2 (List.nodup_cons.mp hnd₂).2
            simp [Walk.verts, hrec]
          · -- `pt.depth u < pt.depth v`: reverse both walks so the start has greater depth
            let q₁ := (Walk.cons h₁ r₁).reverse
            let q₂ := (Walk.cons h₂ r₂).reverse
            have hq₁_nd : q₁.verts.Nodup := Walk.reverse_nodup _ hnd₁
            have hq₂_nd : q₂.verts.Nodup := Walk.reverse_nodup _ hnd₂
            have hq_len : q₁.len + q₂.len ≤ k + 1 := by
              simp only [q₁, q₂, Walk.reverse_len]
              exact hlen
            cases hq₁_def : q₁ with
            | nil _ =>
              have hlen0 : q₁.len = 0 := by rw [hq₁_def]; rfl
              simp only [q₁, Walk.reverse_len, Walk.len] at hlen0
              omega
            | @cons _ y₁ _ g₁ s₁ =>
              cases hq₂_def : q₂ with
              | nil _ =>
                have hlen0 : q₂.len = 0 := by rw [hq₂_def]; rfl
                simp only [q₂, Walk.reverse_len, Walk.len] at hlen0
                omega
              | @cons _ y₂ _ g₂ s₂ =>
                rw [hq₁_def] at hq₁_nd hq_len
                rw [hq₂_def] at hq₂_nd hq_len
                have hy₁ : 0 < v.val ∧ pt.parent v = y₁ := by
                  rcases (pt.adj_iff v y₁).mp g₁ with hup | ⟨hy1p, hpy1⟩
                  · exact hup
                  · exfalso
                    have hlt := pt.downward_lock g₁ s₁ hq₁_nd hy1p hpy1
                    omega
                have hy₂ : 0 < v.val ∧ pt.parent v = y₂ := by
                  rcases (pt.adj_iff v y₂).mp g₂ with hup | ⟨hy2p, hpy2⟩
                  · exact hup
                  · exfalso
                    have hlt := pt.downward_lock g₂ s₂ hq₂_nd hy2p hpy2
                    omega
                have hy_eq : y₁ = y₂ := hy₁.2.symm.trans hy₂.2
                subst hy_eq
                have hrec := ih s₁ s₂ (by simp [Walk.len] at hq_len; omega)
                  (List.nodup_cons.mp hq₁_nd).2 (List.nodup_cons.mp hq₂_nd).2
                have hrev_eq : q₁.verts = q₂.verts := by
                  rw [hq₁_def, hq₂_def]
                  simp [Walk.verts, hrec]
                simp only [q₁, q₂, Walk.reverse_verts] at hrev_eq
                have := congrArg List.reverse hrev_eq
                simpa using this

theorem toGraph_isAcyclic {n : Nat} (pt : ParentTree n) : IsAcyclic pt.toGraph := by
  intro u v p₁ p₂ h₁ h₂
  exact pt.acyclic_aux (p₁.len + p₂.len) p₁ p₂ (Nat.le_refl _) h₁ h₂

theorem toGraph_isTree {n : Nat} (pt : ParentTree n) : IsTree pt.toGraph :=
  ⟨pt.toGraph_isConnected, pt.toGraph_isAcyclic⟩

/-- Children of `v` in the parent tree. -/
def children {n : Nat} (pt : ParentTree n) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun u => decide (0 < u.val ∧ pt.parent u = v))

theorem children_nodup {n : Nat} (pt : ParentTree n) (v : Fin n) :
    (pt.children v).Nodup :=
  (List.nodup_finRange n).filter _

theorem mem_children_iff {n : Nat} (pt : ParentTree n) (v u : Fin n) :
    u ∈ pt.children v ↔ 0 < u.val ∧ pt.parent u = v := by
  simp [children, List.mem_finRange]

theorem deg_root {n : Nat} (pt : ParentTree n) :
    deg pt.toGraph pt.root = (pt.children pt.root).length := by
  unfold deg neighbors children
  apply congrArg List.length
  apply List.filter_congr
  intro u _
  by_cases h1 : 0 < u.val <;> by_cases h2 : pt.parent u = ⟨0, pt.hn⟩ <;> simp [toGraph, root, h1, h2]

theorem deg_pos {n : Nat} (pt : ParentTree n) {v : Fin n} (hv : 0 < v.val) :
    deg pt.toGraph v = 1 + (pt.children v).length := by
  have hnd_n : (neighbors pt.toGraph v).Nodup := neighbors_nodup pt.toGraph v
  have hnot_ch : pt.parent v ∉ pt.children v := by
    intro hmem
    rcases (pt.mem_children_iff v (pt.parent v)).mp hmem with ⟨hp_pos, hpp⟩
    have h1 := pt.hdec v hv
    have h2 := pt.hdec (pt.parent v) hp_pos
    rw [hpp] at h2
    omega
  have hnd_c : (pt.parent v :: pt.children v).Nodup :=
    List.nodup_cons.mpr ⟨hnot_ch, pt.children_nodup v⟩
  have hperm : List.Perm (neighbors pt.toGraph v) (pt.parent v :: pt.children v) := by
    rw [List.perm_iff_count]
    intro x
    have hiff : x ∈ neighbors pt.toGraph v ↔ x ∈ pt.parent v :: pt.children v := by
      rw [mem_neighbors_iff, pt.adj_iff, List.mem_cons, pt.mem_children_iff]
      constructor
      · rintro (⟨_, hpx⟩ | hch)
        · exact Or.inl hpx.symm
        · exact Or.inr hch
      · rintro (rfl | hch)
        · exact Or.inl ⟨hv, rfl⟩
        · exact Or.inr hch
    by_cases hmem : x ∈ neighbors pt.toGraph v
    · have hmem' : x ∈ pt.parent v :: pt.children v := hiff.mp hmem
      have h1 := nodup_count_le_one _ hnd_n x
      have h2 := List.count_pos_iff.mpr hmem
      have h3 := nodup_count_le_one _ hnd_c x
      have h4 := List.count_pos_iff.mpr hmem'
      omega
    · have hmem' : x ∉ pt.parent v :: pt.children v := fun h => hmem (hiff.mpr h)
      rw [List.count_eq_zero.mpr hmem, List.count_eq_zero.mpr hmem']
  have hlen := hperm.length_eq
  unfold deg
  rw [hlen, List.length_cons]
  omega

end ParentTree

/-! ### Part 2: Chain-Tiled Trees and Segment Decompositions -/

structure Chain where
  anchor : Nat
  start : Nat
  len : Nat
deriving DecidableEq

def Chain.endIdx (c : Chain) : Nat := c.start + c.len - 1

def buildChains (off : Nat) : List (Nat × Nat) → List Chain
  | [] => []
  | (a, l) :: rest => { anchor := a, start := off, len := l } :: buildChains (off + l) rest

/-- `ChainTiling off cs stop` asserts that `cs` partitions `[off, stop)` into contiguous
    non-empty intervals `[c.start, c.start + c.len)` with `c.anchor < c.start`. -/
def ChainTiling : Nat → List Chain → Nat → Prop
  | off, [], stop => off = stop
  | off, c :: rest, stop =>
    c.start = off ∧ 0 < c.len ∧ c.anchor < off ∧ ChainTiling (off + c.len) rest stop

theorem chainTiling_le : ∀ {off stop : Nat} {cs : List Chain},
    ChainTiling off cs stop → off ≤ stop := by
  intro off stop cs ht
  induction cs generalizing off with
  | nil => simp [ChainTiling] at ht; omega
  | cons c rest ih =>
    rcases ht with ⟨_, hlen, _, hrest⟩
    have := ih hrest
    omega

theorem chainTiling_mem_bounds : ∀ {off stop : Nat} {cs : List Chain},
    ChainTiling off cs stop → ∀ c ∈ cs,
      off ≤ c.start ∧ 0 < c.len ∧ c.anchor < c.start ∧ c.start + c.len ≤ stop := by
  intro off stop cs ht
  induction cs generalizing off with
  | nil => intro c hc; cases hc
  | cons c0 rest ih =>
    rcases ht with ⟨hs, hlen, hanc, hrest⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · have hle := chainTiling_le hrest
      omega
    · rcases ih hrest c hmem with ⟨h1, h2, h3, h4⟩
      omega

theorem chainTiling_disjoint : ∀ {off stop : Nat} {cs : List Chain},
    ChainTiling off cs stop →
    ∀ (i j : Fin cs.length), i ≠ j →
      ∀ v : Nat,
        (cs.get i).start ≤ v → v < (cs.get i).start + (cs.get i).len →
        (cs.get j).start ≤ v → v < (cs.get j).start + (cs.get j).len →
        False := by
  intro off stop cs ht
  induction cs generalizing off with
  | nil => intro i; exact Fin.elim0 i
  | cons c0 rest ih =>
    rcases ht with ⟨hs, hlen, _, hrest⟩
    intro i j hij v hi1 hi2 hj1 hj2
    cases hi : i.val with
    | zero =>
      cases hj : j.val with
      | zero => exact hij (Fin.ext (hi.trans hj.symm))
      | succ j' =>
        have hj'lt : j' < rest.length := by have := j.isLt; simp [hj] at this; omega
        have hj_mem : (c0 :: rest).get j ∈ rest := by
          have : (c0 :: rest).get j = rest[j']'hj'lt := by simp [List.get_eq_getElem, hj]
          rw [this]; exact List.getElem_mem hj'lt
        have hb := chainTiling_mem_bounds hrest _ hj_mem
        have hi_eq : (c0 :: rest).get i = c0 := by simp [List.get_eq_getElem, hi]
        rw [hi_eq] at hi1 hi2
        omega
    | succ i' =>
      cases hj : j.val with
      | zero =>
        have hi'lt : i' < rest.length := by have := i.isLt; simp [hi] at this; omega
        have hi_mem : (c0 :: rest).get i ∈ rest := by
          have : (c0 :: rest).get i = rest[i']'hi'lt := by simp [List.get_eq_getElem, hi]
          rw [this]; exact List.getElem_mem hi'lt
        have hb := chainTiling_mem_bounds hrest _ hi_mem
        have hj_eq : (c0 :: rest).get j = c0 := by simp [List.get_eq_getElem, hj]
        rw [hj_eq] at hj1 hj2
        omega
      | succ j' =>
        have hi'lt : i' < rest.length := by have := i.isLt; simp [hi] at this; omega
        have hj'lt : j' < rest.length := by have := j.isLt; simp [hj] at this; omega
        have hne' : (⟨i', hi'lt⟩ : Fin rest.length) ≠ ⟨j', hj'lt⟩ := by
          intro h; apply hij; apply Fin.ext
          have := congrArg Fin.val h; simp at this; omega
        have hi_eq : (c0 :: rest).get i = rest.get ⟨i', hi'lt⟩ := by simp [List.get_eq_getElem, hi]
        have hj_eq : (c0 :: rest).get j = rest.get ⟨j', hj'lt⟩ := by simp [List.get_eq_getElem, hj]
        rw [hi_eq] at hi1 hi2
        rw [hj_eq] at hj1 hj2
        exact ih hrest ⟨i', hi'lt⟩ ⟨j', hj'lt⟩ hne' v hi1 hi2 hj1 hj2

theorem chainTiling_cover : ∀ {off stop : Nat} {cs : List Chain},
    ChainTiling off cs stop → ∀ v : Nat, off ≤ v → v < stop →
      ∃ c ∈ cs, c.start ≤ v ∧ v < c.start + c.len := by
  intro off stop cs ht
  induction cs generalizing off with
  | nil =>
    intro v h1 h2
    simp [ChainTiling] at ht
    omega
  | cons c0 rest ih =>
    rcases ht with ⟨hs, hlen, _, hrest⟩
    intro v h1 h2
    by_cases hv : v < off + c0.len
    · exact ⟨c0, List.mem_cons_self, by omega, by omega⟩
    · rcases ih hrest v (by omega) h2 with ⟨c, hc, hlo, hhi⟩
      exact ⟨c, List.mem_cons_of_mem _ hc, hlo, hhi⟩

theorem chainTiling_start_inj {off stop : Nat} {cs : List Chain} (ht : ChainTiling off cs stop)
    {i j : Fin cs.length} (heq : (cs.get i).start = (cs.get j).start) : i = j := by
  by_cases hne : i = j
  · exact hne
  · exfalso
    have hbi := chainTiling_mem_bounds ht _ (List.get_mem _ i)
    have hbj := chainTiling_mem_bounds ht _ (List.get_mem _ j)
    exact chainTiling_disjoint ht i j hne (cs.get i).start
      (Nat.le_refl _) (by omega) (by omega) (by omega)

def findParentNat : List Chain → Nat → Nat
  | [], _ => 0
  | c :: rest, v =>
    if c.start ≤ v ∧ v < c.start + c.len then
      if v = c.start then c.anchor else v - 1
    else
      findParentNat rest v

theorem findParentNat_eq_of_mem {off stop : Nat} {cs : List Chain} (ht : ChainTiling off cs stop)
    {c : Chain} (hc : c ∈ cs) {v : Nat} (h1 : c.start ≤ v) (h2 : v < c.start + c.len) :
    findParentNat cs v = if v = c.start then c.anchor else v - 1 := by
  induction cs generalizing off with
  | nil => cases hc
  | cons c0 rest ih =>
    rcases ht with ⟨hs, hlen, _, hrest⟩
    simp only [findParentNat]
    rcases List.mem_cons.mp hc with rfl | hc_rest
    · simp [h1, h2]
    · have hb := chainTiling_mem_bounds hrest c hc_rest
      have hnot : ¬ (c0.start ≤ v ∧ v < c0.start + c0.len) := by omega
      simp only [hnot, ↓reduceIte]
      exact ih hrest hc_rest

theorem findParentNat_lt {off stop : Nat} {cs : List Chain} (ht : ChainTiling off cs stop)
    {v : Nat} (h1 : off ≤ v) (h2 : v < stop) :
    findParentNat cs v < v := by
  rcases chainTiling_cover ht v h1 h2 with ⟨c, hc, hlo, hhi⟩
  rw [findParentNat_eq_of_mem ht hc hlo hhi]
  have hb := chainTiling_mem_bounds ht c hc
  split
  · next heq => subst heq; exact hb.2.2.1
  · omega

def chainParentTree (n : Nat) (cs : List Chain) (ht : ChainTiling 1 cs n) (hn : 0 < n) :
    ParentTree n where
  hn := hn
  parent v :=
    if h : 0 < v.val then
      ⟨findParentNat cs v.val, Nat.lt_trans (findParentNat_lt ht h v.isLt) v.isLt⟩
    else
      ⟨0, hn⟩
  hdec v hv := by
    simp only [hv, ↓reduceDIte]
    exact findParentNat_lt ht hv v.isLt

def attachCount (cs : List Chain) (v : Nat) : Nat :=
  (cs.filter (fun c => decide (c.anchor = v))).length

/-- Exact children count in a chain-tiled tree. -/
private theorem perm_count_of_nodup_iff {α : Type} [DecidableEq α] (l₁ l₂ : List α)
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length := by
  have hperm : List.Perm l₁ l₂ := by
    rw [List.perm_iff_count]
    intro x
    by_cases hm : x ∈ l₁
    · have hm' := (hiff x).mp hm
      have c1 := nodup_count_le_one l₁ h1 x
      have p1 := List.count_pos_iff.mpr hm
      have c2 := nodup_count_le_one l₂ h2 x
      have p2 := List.count_pos_iff.mpr hm'
      omega
    · have hm' : x ∉ l₂ := fun h => hm ((hiff x).mpr h)
      rw [List.count_eq_zero.mpr hm, List.count_eq_zero.mpr hm']
  exact hperm.length_eq

private theorem nodup_map_start {off stop : Nat} {cs : List Chain} (ht : ChainTiling off cs stop) :
    (cs.map Chain.start).Nodup := by
  induction cs generalizing off with
  | nil => simp
  | cons c0 rest ih =>
    rcases ht with ⟨hs, hlen, _, hrest⟩
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hrest⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨c, hc, heq⟩
    have hb := chainTiling_mem_bounds hrest c hc
    omega

private theorem nodup_filter_map_start {off stop : Nat} {cs : List Chain}
    (ht : ChainTiling off cs stop) (p : Chain → Bool) :
    ((cs.filter p).map Chain.start).Nodup :=
  ((List.filter_sublist).map Chain.start).nodup (nodup_map_start ht)

theorem chainParentTree_children_root (n : Nat) (cs : List Chain)
    (ht : ChainTiling 1 cs n) (hn : 0 < n) :
    ((chainParentTree n cs ht hn).children ⟨0, hn⟩).length = attachCount cs 0 := by
  let pt := chainParentTree n cs ht hn
  let l1 : List Nat := (pt.children ⟨0, hn⟩).map Fin.val
  let l2 : List Nat := (cs.filter (fun c => decide (c.anchor = 0))).map Chain.start
  have hnd1 : l1.Nodup :=
    List.Pairwise.map Fin.val (fun _ _ h hval => h (Fin.ext hval)) (pt.children_nodup ⟨0, hn⟩)
  have hnd2 : l2.Nodup := nodup_filter_map_start ht _
  have hiff : ∀ x : Nat, x ∈ l1 ↔ x ∈ l2 := by
    intro x
    constructor
    · intro hx
      rw [List.mem_map] at hx
      rcases hx with ⟨u, hu, rfl⟩
      rcases (pt.mem_children_iff ⟨0, hn⟩ u).mp hu with ⟨hu_pos, hpu⟩
      have hfp : findParentNat cs u.val = 0 := by
        have := congrArg Fin.val hpu
        simpa [pt, chainParentTree, hu_pos] using this
      rcases chainTiling_cover ht u.val hu_pos u.isLt with ⟨c, hc, hlo, hhi⟩
      rw [findParentNat_eq_of_mem ht hc hlo hhi] at hfp
      by_cases hst : u.val = c.start
      · simp only [hst, ↓reduceIte] at hfp
        rw [List.mem_map]
        exact ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true hfp⟩, hst.symm⟩
      · simp only [hst, ↓reduceIte] at hfp
        have hb := chainTiling_mem_bounds ht c hc
        omega
    · intro hx
      rw [List.mem_map] at hx
      rcases hx with ⟨c, hc_filt, rfl⟩
      rcases List.mem_filter.mp hc_filt with ⟨hc, hanc⟩
      simp only [decide_eq_true_eq] at hanc
      have hb := chainTiling_mem_bounds ht c hc
      let u : Fin n := ⟨c.start, by omega⟩
      rw [List.mem_map]
      refine ⟨u, ?_, rfl⟩
      rw [pt.mem_children_iff]
      have hu_pos : 0 < u.val := by dsimp [u]; omega
      refine ⟨hu_pos, Fin.ext ?_⟩
      simp only [pt, chainParentTree, hu_pos, ↓reduceDIte]
      have := findParentNat_eq_of_mem ht hc (v := c.start) (Nat.le_refl _) (by omega)
      simpa [u, hanc] using this
  have hlen := perm_count_of_nodup_iff l1 l2 hnd1 hnd2 hiff
  simpa [l1, l2, attachCount] using hlen

theorem chainParentTree_children_pos (n : Nat) (cs : List Chain)
    (ht : ChainTiling 1 cs n) (hn : 0 < n)
    {c : Chain} (hc : c ∈ cs) {v : Fin n} (h1 : c.start ≤ v.val) (h2 : v.val < c.start + c.len) :
    ((chainParentTree n cs ht hn).children v).length =
      attachCount cs v.val + (if v.val + 1 < c.start + c.len then 1 else 0) := by
  let pt := chainParentTree n cs ht hn
  let l1 : List Nat := (pt.children v).map Fin.val
  let lA : List Nat := (cs.filter (fun c' => decide (c'.anchor = v.val))).map Chain.start
  have hnd1 : l1.Nodup :=
    List.Pairwise.map Fin.val (fun _ _ h hval => h (Fin.ext hval)) (pt.children_nodup v)
  have hndA : lA.Nodup := nodup_filter_map_start ht _
  have hb_c := chainTiling_mem_bounds ht c hc
  by_cases hint : v.val + 1 < c.start + c.len
  · simp only [hint, ↓reduceIte]
    let l2 : List Nat := (v.val + 1) :: lA
    have hnot_in : v.val + 1 ∉ lA := by
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨c', hc'_f, heq⟩
      have hc' := (List.mem_filter.mp hc'_f).1
      rcases List.get_of_mem hc with ⟨i, hi⟩
      rcases List.get_of_mem hc' with ⟨j, hj⟩
      by_cases hij : i = j
      · have hcc : c = c' := by rw [← hi, ← hj, hij]
        subst hcc; omega
      · have hb' := chainTiling_mem_bounds ht c' hc'
        exact chainTiling_disjoint ht i j hij (v.val + 1)
          (by rw [hi]; omega) (by rw [hi]; omega)
          (by rw [hj]; omega) (by rw [hj]; omega)
    have hnd2 : l2.Nodup := List.nodup_cons.mpr ⟨hnot_in, hndA⟩
    have hiff : ∀ x : Nat, x ∈ l1 ↔ x ∈ l2 := by
      intro x
      constructor
      · intro hx
        rw [List.mem_map] at hx
        rcases hx with ⟨u, hu, rfl⟩
        rcases (pt.mem_children_iff v u).mp hu with ⟨hu_pos, hpu⟩
        have hfp : findParentNat cs u.val = v.val := by
          have := congrArg Fin.val hpu
          simpa [pt, chainParentTree, hu_pos] using this
        rcases chainTiling_cover ht u.val hu_pos u.isLt with ⟨c', hc', hlo', hhi'⟩
        rw [findParentNat_eq_of_mem ht hc' hlo' hhi'] at hfp
        by_cases hst : u.val = c'.start
        · simp only [hst, ↓reduceIte] at hfp
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c', List.mem_filter.mpr ⟨hc', decide_eq_true hfp⟩, hst.symm⟩)
        · simp only [hst, ↓reduceIte] at hfp
          exact List.mem_cons.mpr (Or.inl (by omega))
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hxA
        · let u : Fin n := ⟨v.val + 1, by omega⟩
          rw [List.mem_map]
          refine ⟨u, ?_, rfl⟩
          rw [pt.mem_children_iff]
          have hu_pos : 0 < u.val := by dsimp [u]; omega
          refine ⟨hu_pos, Fin.ext ?_⟩
          simp only [pt, chainParentTree, hu_pos, ↓reduceDIte]
          have := findParentNat_eq_of_mem ht hc (v := v.val + 1) (by omega) hint
          have hne : v.val + 1 ≠ c.start := by omega
          simpa [u, hne] using this
        · rw [List.mem_map] at hxA
          rcases hxA with ⟨c', hc'_f, rfl⟩
          rcases List.mem_filter.mp hc'_f with ⟨hc', hanc⟩
          simp only [decide_eq_true_eq] at hanc
          have hb' := chainTiling_mem_bounds ht c' hc'
          let u : Fin n := ⟨c'.start, by omega⟩
          rw [List.mem_map]
          refine ⟨u, ?_, rfl⟩
          rw [pt.mem_children_iff]
          have hu_pos : 0 < u.val := by dsimp [u]; omega
          refine ⟨hu_pos, Fin.ext ?_⟩
          simp only [pt, chainParentTree, hu_pos, ↓reduceDIte]
          have := findParentNat_eq_of_mem ht hc' (v := c'.start) (Nat.le_refl _) (by omega)
          simpa [u, hanc] using this
    have hlen := perm_count_of_nodup_iff l1 l2 hnd1 hnd2 hiff
    simp only [l1, l2, lA, List.length_cons, List.length_map] at hlen
    unfold attachCount
    omega
  · simp only [hint, ↓reduceIte, Nat.add_zero]
    have hiff : ∀ x : Nat, x ∈ l1 ↔ x ∈ lA := by
      intro x
      constructor
      · intro hx
        rw [List.mem_map] at hx
        rcases hx with ⟨u, hu, rfl⟩
        rcases (pt.mem_children_iff v u).mp hu with ⟨hu_pos, hpu⟩
        have hfp : findParentNat cs u.val = v.val := by
          have := congrArg Fin.val hpu
          simpa [pt, chainParentTree, hu_pos] using this
        rcases chainTiling_cover ht u.val hu_pos u.isLt with ⟨c', hc', hlo', hhi'⟩
        rw [findParentNat_eq_of_mem ht hc' hlo' hhi'] at hfp
        by_cases hst : u.val = c'.start
        · simp only [hst, ↓reduceIte] at hfp
          exact List.mem_map.mpr ⟨c', List.mem_filter.mpr ⟨hc', decide_eq_true hfp⟩, hst.symm⟩
        · exfalso
          simp only [hst, ↓reduceIte] at hfp
          -- u.val = v.val + 1, and u.val - 1 = v.val is also in c' since c'.start < u.val
          have hv_in_c' : c'.start ≤ v.val ∧ v.val < c'.start + c'.len := by omega
          rcases List.get_of_mem hc with ⟨i, hi⟩
          rcases List.get_of_mem hc' with ⟨j, hj⟩
          by_cases hij : i = j
          · have hcc : c = c' := by rw [← hi, ← hj, hij]
            subst hcc; omega
          · exact chainTiling_disjoint ht i j hij v.val
              (by rw [hi]; omega) (by rw [hi]; omega)
              (by rw [hj]; omega) (by rw [hj]; omega)
      · intro hxA
        rw [List.mem_map] at hxA
        rcases hxA with ⟨c', hc'_f, rfl⟩
        rcases List.mem_filter.mp hc'_f with ⟨hc', hanc⟩
        simp only [decide_eq_true_eq] at hanc
        have hb' := chainTiling_mem_bounds ht c' hc'
        let u : Fin n := ⟨c'.start, by omega⟩
        rw [List.mem_map]
        refine ⟨u, ?_, rfl⟩
        rw [pt.mem_children_iff]
        have hu_pos : 0 < u.val := by dsimp [u]; omega
        refine ⟨hu_pos, Fin.ext ?_⟩
        simp only [pt, chainParentTree, hu_pos, ↓reduceDIte]
        have := findParentNat_eq_of_mem ht hc' (v := c'.start) (Nat.le_refl _) (by omega)
        simpa [u, hanc] using this
    have hlen := perm_count_of_nodup_iff l1 lA hnd1 hndA hiff
    simpa [l1, lA, attachCount] using hlen

theorem chainParentTree_deg_root (n : Nat) (cs : List Chain)
    (ht : ChainTiling 1 cs n) (hn : 0 < n) :
    deg (chainParentTree n cs ht hn).toGraph ⟨0, hn⟩ = attachCount cs 0 := by
  change deg (chainParentTree n cs ht hn).toGraph (chainParentTree n cs ht hn).root = attachCount cs 0
  rw [(chainParentTree n cs ht hn).deg_root]
  exact chainParentTree_children_root n cs ht hn

theorem chainParentTree_deg_pos (n : Nat) (cs : List Chain)
    (ht : ChainTiling 1 cs n) (hn : 0 < n)
    {c : Chain} (hc : c ∈ cs) {v : Fin n} (h1 : c.start ≤ v.val) (h2 : v.val < c.start + c.len) :
    deg (chainParentTree n cs ht hn).toGraph v =
      1 + attachCount cs v.val + (if v.val + 1 < c.start + c.len then 1 else 0) := by
  have hb := chainTiling_mem_bounds ht c hc
  rw [(chainParentTree n cs ht hn).deg_pos (by omega)]
  rw [chainParentTree_children_pos n cs ht hn hc h1 h2]
  omega

/-! ### Part 3: Walks and Segments Along Chains -/

def rangeWalk {n : Nat} (cs : List Chain) (ht : ChainTiling 1 cs n) (hn : 0 < n)
    (c : Chain) (hc : c ∈ cs) (s k : Nat)
    (hs : c.start ≤ s) (hlt : s + k < c.start + c.len) :
    Walk (chainParentTree n cs ht hn).toGraph
      ⟨s, Nat.lt_of_lt_of_le (by omega) (chainTiling_mem_bounds ht c hc).2.2.2⟩
      ⟨s + k, Nat.lt_of_lt_of_le (by omega) (chainTiling_mem_bounds ht c hc).2.2.2⟩ :=
  match k with
  | 0 => Walk.nil _
  | k + 1 =>
    have hb := chainTiling_mem_bounds ht c hc
    have hadj : (chainParentTree n cs ht hn).toGraph.adj
        ⟨s, by omega⟩ ⟨s + 1, by omega⟩ = true := by
      rw [(chainParentTree n cs ht hn).adj_iff]
      right
      have hs1 : 0 < s + 1 := by omega
      refine ⟨by dsimp; omega, Fin.ext ?_⟩
      simp only [chainParentTree, hs1, ↓reduceDIte]
      have hfp := findParentNat_eq_of_mem ht hc (v := s + 1) (by omega) (by omega)
      have hne : s + 1 ≠ c.start := by omega
      simp [hfp, hne]
    have hrest := rangeWalk cs ht hn c hc (s + 1) k (by omega) (by omega)
    Walk.cons hadj (hrest.castEnd (Fin.ext (by simp; omega)))

theorem rangeWalk_len {n : Nat} (cs : List Chain) (ht : ChainTiling 1 cs n) (hn : 0 < n)
    (c : Chain) (hc : c ∈ cs) (s k : Nat) (hs : c.start ≤ s) (hlt : s + k < c.start + c.len) :
    (rangeWalk cs ht hn c hc s k hs hlt).len = k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [rangeWalk, Walk.len, Walk.castEnd_len, ih]

theorem mem_rangeWalk_verts_iff {n : Nat} (cs : List Chain) (ht : ChainTiling 1 cs n) (hn : 0 < n)
    (c : Chain) (hc : c ∈ cs) (s k : Nat) (hs : c.start ≤ s) (hlt : s + k < c.start + c.len)
    (x : Fin n) :
    x ∈ (rangeWalk cs ht hn c hc s k hs hlt).verts ↔ s ≤ x.val ∧ x.val ≤ s + k := by
  induction k generalizing s with
  | zero =>
    simp only [rangeWalk, Walk.verts, List.mem_singleton, Nat.add_zero]
    constructor
    · intro h; rw [h]; dsimp; omega
    · intro ⟨h1, h2⟩; exact Fin.ext (by dsimp; omega)
  | succ k ih =>
    simp only [rangeWalk, Walk.verts, Walk.castEnd_verts, List.mem_cons]
    rw [ih (s + 1) (by omega) (by omega)]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · dsimp; exact ⟨Nat.le_refl _, by omega⟩
      · omega
    · intro ⟨h1, h2⟩
      by_cases hxs : x.val = s
      · left; exact Fin.ext hxs
      · right; omega

theorem rangeWalk_nodup {n : Nat} (cs : List Chain) (ht : ChainTiling 1 cs n) (hn : 0 < n)
    (c : Chain) (hc : c ∈ cs) (s k : Nat) (hs : c.start ≤ s) (hlt : s + k < c.start + c.len) :
    (rangeWalk cs ht hn c hc s k hs hlt).verts.Nodup := by
  induction k generalizing s with
  | zero => simp [rangeWalk, Walk.verts]
  | succ k ih =>
    simp only [rangeWalk, Walk.verts, Walk.castEnd_verts, List.nodup_cons]
    refine ⟨?_, ih (s + 1) (by omega) (by omega)⟩
    rw [mem_rangeWalk_verts_iff]
    dsimp; omega

theorem mem_rangeWalk_edges_iff {n : Nat} (cs : List Chain) (ht : ChainTiling 1 cs n) (hn : 0 < n)
    (c : Chain) (hc : c ∈ cs) (s k : Nat) (hs : c.start ≤ s) (hlt : s + k < c.start + c.len)
    (u v : Fin n) :
    (u, v) ∈ (rangeWalk cs ht hn c hc s k hs hlt).edges ↔
      s ≤ u.val ∧ u.val < s + k ∧ v.val = u.val + 1 := by
  induction k generalizing s with
  | zero =>
    simp [rangeWalk, Walk.edges]
    omega
  | succ k ih =>
    have hcast : ∀ {a b b' : Fin n} (heq : b = b') (w : Walk (chainParentTree n cs ht hn).toGraph a b),
        (w.castEnd heq).edges = w.edges := by
      intro _ _ _ heq _; cases heq; rfl
    simp only [rangeWalk, Walk.edges, hcast, List.mem_cons, Prod.mk.injEq]
    rw [ih (s + 1) (by omega) (by omega)]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩)
      · dsimp; exact ⟨Nat.le_refl _, by omega, rfl⟩
      · omega
    · intro ⟨h1, h2, h3⟩
      by_cases hus : u.val = s
      · left; exact ⟨Fin.ext hus, Fin.ext (by dsimp; omega)⟩
      · right; omega

def chainWalk {n : Nat} (cs : List Chain) (ht : ChainTiling 1 cs n) (hn : 0 < n)
    (c : Chain) (hc : c ∈ cs) :
    Walk (chainParentTree n cs ht hn).toGraph
      ⟨c.anchor, by have hb := chainTiling_mem_bounds ht c hc; omega⟩
      ⟨c.endIdx, by have hb := chainTiling_mem_bounds ht c hc; unfold Chain.endIdx; omega⟩ :=
  have hb := chainTiling_mem_bounds ht c hc
  have hadj : (chainParentTree n cs ht hn).toGraph.adj
      ⟨c.anchor, by omega⟩ ⟨c.start, by omega⟩ = true := by
    rw [(chainParentTree n cs ht hn).adj_iff]
    right
    have hcs : 0 < c.start := by omega
    refine ⟨by dsimp; omega, Fin.ext ?_⟩
    simp only [chainParentTree, hcs, ↓reduceDIte]
    have hfp := findParentNat_eq_of_mem ht hc (v := c.start) (Nat.le_refl _) (by omega)
    simp [hfp]
  let rw0 := rangeWalk cs ht hn c hc c.start (c.len - 1) (Nat.le_refl _) (by omega)
  Walk.cons hadj (rw0.castEnd (Fin.ext (by unfold Chain.endIdx; dsimp; omega)))

theorem chainWalk_len {n : Nat} (cs : List Chain) (ht : ChainTiling 1 cs n) (hn : 0 < n)
    (c : Chain) (hc : c ∈ cs) :
    (chainWalk cs ht hn c hc).len = c.len := by
  have hb := chainTiling_mem_bounds ht c hc
  simp only [chainWalk, Walk.len, Walk.castEnd_len, rangeWalk_len]
  omega

theorem mem_chainWalk_tail_iff {n : Nat} (cs : List Chain) (ht : ChainTiling 1 cs n) (hn : 0 < n)
    (c : Chain) (hc : c ∈ cs) (x : Fin n) :
    x ∈ (chainWalk cs ht hn c hc).verts.tail ↔ c.start ≤ x.val ∧ x.val < c.start + c.len := by
  have hb := chainTiling_mem_bounds ht c hc
  simp only [chainWalk, Walk.verts, List.tail_cons, Walk.castEnd_verts]
  rw [mem_rangeWalk_verts_iff]
  omega

theorem chainWalk_nodup {n : Nat} (cs : List Chain) (ht : ChainTiling 1 cs n) (hn : 0 < n)
    (c : Chain) (hc : c ∈ cs) :
    (chainWalk cs ht hn c hc).verts.Nodup := by
  have hb := chainTiling_mem_bounds ht c hc
  simp only [chainWalk, Walk.verts, Walk.castEnd_verts, List.nodup_cons]
  refine ⟨?_, rangeWalk_nodup cs ht hn c hc c.start (c.len - 1) (Nat.le_refl _) (by omega)⟩
  rw [mem_rangeWalk_verts_iff]
  simp; omega

theorem chainWalk_hasEdge_iff {n : Nat} (cs : List Chain) (ht : ChainTiling 1 cs n) (hn : 0 < n)
    (c : Chain) (hc : c ∈ cs) (u v : Fin n) :
    (chainWalk cs ht hn c hc).hasEdge u v ↔
      ((0 < u.val ∧ (chainParentTree n cs ht hn).parent u = v ∧ c.start ≤ u.val ∧ u.val < c.start + c.len) ∨
       (0 < v.val ∧ (chainParentTree n cs ht hn).parent v = u ∧ c.start ≤ v.val ∧ v.val < c.start + c.len)) := by
  have hb := chainTiling_mem_bounds ht c hc
  have hcast : ∀ {a b b' : Fin n} (heq : b = b') (w : Walk (chainParentTree n cs ht hn).toGraph a b),
      (w.castEnd heq).edges = w.edges := by
    intro _ _ _ heq _; cases heq; rfl
  have hedge_dir : ∀ x y : Fin n,
      (x, y) ∈ (chainWalk cs ht hn c hc).edges ↔
        (0 < y.val ∧ (chainParentTree n cs ht hn).parent y = x ∧ c.start ≤ y.val ∧ y.val < c.start + c.len) := by
    intro x y
    simp only [chainWalk, Walk.edges, hcast, List.mem_cons, Prod.mk.injEq]
    rw [mem_rangeWalk_edges_iff]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩)
      · refine ⟨by simp; omega, Fin.ext ?_, by simp, by simp; omega⟩
        simp only [chainParentTree, show 0 < c.start by omega, ↓reduceDIte]
        have := findParentNat_eq_of_mem ht hc (v := c.start) (Nat.le_refl _) (by omega)
        simpa using this
      · refine ⟨by omega, Fin.ext ?_, by omega, by omega⟩
        simp only [chainParentTree, show 0 < y.val by omega, ↓reduceDIte]
        have := findParentNat_eq_of_mem ht hc (v := y.val) (by omega) (by omega)
        have hne : y.val ≠ c.start := by omega
        simp [this, hne]; omega
    · rintro ⟨hy_pos, hpy, hlo, hhi⟩
      have hfp : findParentNat cs y.val = x.val := by
        have := congrArg Fin.val hpy
        simpa [chainParentTree, hy_pos] using this
      rw [findParentNat_eq_of_mem ht hc hlo hhi] at hfp
      by_cases hst : y.val = c.start
      · simp only [hst, ↓reduceIte] at hfp
        left; exact ⟨Fin.ext hfp.symm, Fin.ext hst⟩
      · simp only [hst, ↓reduceIte] at hfp
        right; omega
  unfold Walk.hasEdge
  rw [hedge_dir u v, hedge_dir v u]
  exact or_comm

def chainToSeg {n : Nat} (cs : List Chain) (ht : ChainTiling 1 cs n) (hn : 0 < n)
    (c : Chain) (hc : c ∈ cs)
    (hStartTerm : deg (chainParentTree n cs ht hn).toGraph
      ⟨c.anchor, by have hb := chainTiling_mem_bounds ht c hc; omega⟩ ≠ 2)
    (hEndTerm : deg (chainParentTree n cs ht hn).toGraph
      ⟨c.endIdx, by have hb := chainTiling_mem_bounds ht c hc; unfold Chain.endIdx; omega⟩ ≠ 2)
    (hIntNoAttach : ∀ x : Nat, c.start ≤ x → x + 1 < c.start + c.len → attachCount cs x = 0) :
    Seg (chainParentTree n cs ht hn).toGraph where
  startVert := ⟨c.anchor, by have hb := chainTiling_mem_bounds ht c hc; omega⟩
  endVert := ⟨c.endIdx, by have hb := chainTiling_mem_bounds ht c hc; unfold Chain.endIdx; omega⟩
  walk := chainWalk cs ht hn c hc
  nodup := chainWalk_nodup cs ht hn c hc
  len_pos := by rw [chainWalk_len]; exact (chainTiling_mem_bounds ht c hc).2.1
  start_term := hStartTerm
  end_term := hEndTerm
  internal_deg2 := by
    intro x hx hxs hxe
    have hxtail : x ∈ (chainWalk cs ht hn c hc).verts.tail := by
      have hw := (chainWalk cs ht hn c hc).verts_eq_cons_tail
      rw [hw] at hx
      exact (List.mem_cons.mp hx).resolve_left hxs
    rcases (mem_chainWalk_tail_iff cs ht hn c hc x).mp hxtail with ⟨hlo, hhi⟩
    have hlt : x.val + 1 < c.start + c.len := by
      have : x.val ≠ c.endIdx := fun h => hxe (Fin.ext h)
      unfold Chain.endIdx at this
      omega
    rw [chainParentTree_deg_pos n cs ht hn hc hlo hhi]
    simp [hlt, hIntNoAttach x.val hlo hlt]

theorem chainToSeg_isDecomp {n : Nat} (cs : List Chain) (ht : ChainTiling 1 cs n) (hn : 0 < n)
    (segs : List (Seg (chainParentTree n cs ht hn).toGraph))
    (hlen : segs.length = cs.length)
    (heq : ∀ i : Fin cs.length,
      (segs.get ⟨i.val, by omega⟩).hasEdge =
        (chainWalk cs ht hn (cs.get i) (List.get_mem cs i)).hasEdge) :
    IsSegmentDecomp (chainParentTree n cs ht hn).toGraph segs := by
  intro u v hadj
  rw [countP_eq_one_iff]
  have hcover : ∃ i : Fin cs.length,
      (0 < u.val ∧ (chainParentTree n cs ht hn).parent u = v ∧
        (cs.get i).start ≤ u.val ∧ u.val < (cs.get i).start + (cs.get i).len) ∨
      (0 < v.val ∧ (chainParentTree n cs ht hn).parent v = u ∧
        (cs.get i).start ≤ v.val ∧ v.val < (cs.get i).start + (cs.get i).len) := by
    rcases ((chainParentTree n cs ht hn).adj_iff u v).mp hadj with ⟨hu, hpu⟩ | ⟨hv, hpv⟩
    · rcases chainTiling_cover ht u.val hu u.isLt with ⟨c, hc, hlo, hhi⟩
      rcases List.get_of_mem hc with ⟨i, rfl⟩
      exact ⟨i, Or.inl ⟨hu, hpu, hlo, hhi⟩⟩
    · rcases chainTiling_cover ht v.val hv v.isLt with ⟨c, hc, hlo, hhi⟩
      rcases List.get_of_mem hc with ⟨i, rfl⟩
      exact ⟨i, Or.inr ⟨hv, hpv, hlo, hhi⟩⟩
  rcases hcover with ⟨i, hi⟩
  refine ⟨⟨i.val, by omega⟩, ?_, ?_⟩
  · rw [Seg.hasEdgeB_eq_true]
    change (segs.get ⟨i.val, by omega⟩).hasEdge u v
    rw [heq i, chainWalk_hasEdge_iff cs ht hn (cs.get i) (List.get_mem cs i)]
    exact hi
  · intro j hj
    rw [Seg.hasEdgeB_eq_true] at hj
    have hj' : (segs.get ⟨j.val, by omega⟩).hasEdge u v := hj
    have hj_lt : j.val < cs.length := by omega
    rw [heq ⟨j.val, hj_lt⟩, chainWalk_hasEdge_iff cs ht hn (cs.get ⟨j.val, hj_lt⟩) (List.get_mem cs _)] at hj'
    by_cases hne : j = ⟨i.val, by omega⟩
    · exact hne
    · exfalso
      have hne' : (⟨j.val, hj_lt⟩ : Fin cs.length) ≠ i := by
        intro h; apply hne; exact Fin.ext (congrArg Fin.val h : j.val = i.val)
      rcases hi with ⟨hu, hpu, hu1, hu2⟩ | ⟨hv, hpv, hv1, hv2⟩
      · rcases hj' with ⟨_, _, hu3, hu4⟩ | ⟨hv, hpv, _, _⟩
        · exact chainTiling_disjoint ht ⟨j.val, hj_lt⟩ i hne' u.val hu3 hu4 hu1 hu2
        · have h1 := (chainParentTree n cs ht hn).hdec u hu
          have h2 := (chainParentTree n cs ht hn).hdec v hv
          rw [hpu] at h1; rw [hpv] at h2; omega
      · rcases hj' with ⟨hu, hpu, _, _⟩ | ⟨_, _, hv3, hv4⟩
        · have h1 := (chainParentTree n cs ht hn).hdec u hu
          have h2 := (chainParentTree n cs ht hn).hdec v hv
          rw [hpu] at h1; rw [hpv] at h2; omega
        · exact chainTiling_disjoint ht ⟨j.val, hj_lt⟩ i hne' v.val hv3 hv4 hv1 hv2

/-! ### Part 4: Parametric 3-Branch Caterpillar Trees -/

structure ThreeBranchSpec where
  L1 : Nat
  L2 : Nat
  P0 : List Nat
  P1 : List Nat
  P2 : List Nat
  hL1 : 0 < L1
  hL2 : 0 < L2
  hP0_len : 2 ≤ P0.length
  hP1_len : 1 ≤ P1.length
  hP2_len : 2 ≤ P2.length
  hP0_pos : ∀ p ∈ P0, 0 < p
  hP1_pos : ∀ p ∈ P1, 0 < p
  hP2_pos : ∀ p ∈ P2, 0 < p

namespace ThreeBranchSpec

def order (sp : ThreeBranchSpec) : Nat :=
  1 + sp.L1 + sp.L2 + sp.P0.sum + sp.P1.sum + sp.P2.sum

theorem order_pos (sp : ThreeBranchSpec) : 0 < sp.order := by
  unfold order; omega

def rawSpecs (sp : ThreeBranchSpec) : List (Nat × Nat) :=
  (0, sp.L1) :: (sp.L1, sp.L2) ::
    (sp.P0.map (fun p => (0, p)) ++
     sp.P1.map (fun p => (sp.L1, p)) ++
     sp.P2.map (fun p => (sp.L1 + sp.L2, p)))

def chains (sp : ThreeBranchSpec) : List Chain :=
  buildChains 1 sp.rawSpecs

private theorem buildChains_tiling (off : Nat) (specs : List (Nat × Nat))
    (hpos : ∀ al ∈ specs, 0 < al.2)
    (hanc : ∀ al ∈ specs, al.1 < off) :
    ChainTiling off (buildChains off specs) (off + (specs.map Prod.snd).sum) := by
  induction specs generalizing off with
  | nil => simp [buildChains, ChainTiling]
  | cons al rest ih =>
    rcases al with ⟨a, l⟩
    simp only [buildChains, ChainTiling, List.map_cons, List.sum_cons]
    refine ⟨trivial, hpos (a, l) List.mem_cons_self, hanc (a, l) List.mem_cons_self, ?_⟩
    have hrec := ih (off + l)
      (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
      (fun x hx => Nat.lt_of_lt_of_le (hanc x (List.mem_cons_of_mem _ hx)) (Nat.le_add_right off l))
    simpa [Nat.add_assoc] using hrec

theorem chains_tiling (sp : ThreeBranchSpec) :
    ChainTiling 1 sp.chains sp.order := by
  unfold chains rawSpecs buildChains
  simp only [ChainTiling]
  refine ⟨trivial, sp.hL1, by omega, rfl, sp.hL2, by show sp.L1 < 1 + sp.L1; omega, ?_⟩
  let rest := sp.P0.map (fun p => (0, p)) ++
              sp.P1.map (fun p => (sp.L1, p)) ++
              sp.P2.map (fun p => (sp.L1 + sp.L2, p))
  have hpos : ∀ al ∈ rest, 0 < al.2 := by
    intro al hal
    simp only [rest, List.mem_append, List.mem_map] at hal
    rcases hal with (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · exact sp.hP0_pos p hp
    · exact sp.hP1_pos p hp
    · exact sp.hP2_pos p hp
  have hanc : ∀ al ∈ rest, al.1 < 1 + sp.L1 + sp.L2 := by
    intro al hal
    simp only [rest, List.mem_append, List.mem_map] at hal
    rcases hal with (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩ <;> simp <;> omega
  have ht := buildChains_tiling (1 + sp.L1 + sp.L2) rest hpos hanc
  have hsum : (rest.map Prod.snd).sum = sp.P0.sum + sp.P1.sum + sp.P2.sum := by
    simp [rest, List.map_append, List.sum_append, List.map_map, Function.comp_def, Nat.add_assoc]
  have hord : 1 + sp.L1 + sp.L2 + (rest.map Prod.snd).sum = sp.order := by
    rw [hsum]; unfold order; omega
  rw [hord] at ht
  exact ht

def parentTree (sp : ThreeBranchSpec) : ParentTree sp.order :=
  chainParentTree sp.order sp.chains sp.chains_tiling sp.order_pos

def graph (sp : ThreeBranchSpec) : SimpleGraph sp.order :=
  sp.parentTree.toGraph

theorem graph_isTree (sp : ThreeBranchSpec) : IsTree sp.graph :=
  sp.parentTree.toGraph_isTree

private theorem buildChains_map_anchor (off : Nat) (specs : List (Nat × Nat)) :
    (buildChains off specs).map Chain.anchor = specs.map Prod.fst := by
  induction specs generalizing off with
  | nil => rfl
  | cons al rest ih =>
    rcases al with ⟨a, l⟩
    simp [buildChains, ih]

private theorem buildChains_map_len (off : Nat) (specs : List (Nat × Nat)) :
    (buildChains off specs).map Chain.len = specs.map Prod.snd := by
  induction specs generalizing off with
  | nil => rfl
  | cons al rest ih =>
    rcases al with ⟨a, l⟩
    simp [buildChains, ih]

theorem attachCount_eq_count_anchors (cs : List Chain) (v : Nat) :
    attachCount cs v = ((cs.map Chain.anchor).filter (fun a => decide (a = v))).length := by
  unfold attachCount
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    by_cases h : c.anchor = v <;> simp [h, ih]

private theorem filter_const_eq {α : Type} (l : List α) (a v : Nat) :
    ((l.map (fun _ => a)).filter (fun x => decide (x = v))).length =
      if a = v then l.length else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases h : a = v
    · subst h; simpa using ih
    · simp [h, ih]

theorem attachCount_chains (sp : ThreeBranchSpec) (v : Nat) :
    attachCount sp.chains v =
      (if 0 = v then 1 + sp.P0.length else 0) +
      (if sp.L1 = v then 1 + sp.P1.length else 0) +
      (if sp.L1 + sp.L2 = v then sp.P2.length else 0) := by
  rw [attachCount_eq_count_anchors]
  unfold chains
  rw [buildChains_map_anchor]
  unfold rawSpecs
  simp only [List.map_cons, List.map_append, List.map_map, Function.comp_def,
             List.filter_cons, List.filter_append]
  have hF0 := filter_const_eq sp.P0 0 v
  have hF1 := filter_const_eq sp.P1 sp.L1 v
  have hF2 := filter_const_eq sp.P2 (sp.L1 + sp.L2) v
  by_cases h0 : 0 = v <;> by_cases h1 : sp.L1 = v <;> by_cases h2 : sp.L1 + sp.L2 = v <;> (
    simp only [decide_eq_true_eq, h0, h1, h2, ↓reduceIte,
               List.length_cons, List.length_append] at hF0 hF1 hF2 ⊢
    omega)

def b0 (sp : ThreeBranchSpec) : Fin sp.order := ⟨0, sp.order_pos⟩
def b1 (sp : ThreeBranchSpec) : Fin sp.order := ⟨sp.L1, by unfold order; omega⟩
def b2 (sp : ThreeBranchSpec) : Fin sp.order := ⟨sp.L1 + sp.L2, by unfold order; omega⟩

theorem deg_b0 (sp : ThreeBranchSpec) :
    deg sp.graph sp.b0 = 1 + sp.P0.length := by
  have h1 := chainParentTree_deg_root sp.order sp.chains sp.chains_tiling sp.order_pos
  have ha := sp.attachCount_chains 0
  have hL1 := sp.hL1; have hL2 := sp.hL2
  have hne1 : sp.L1 ≠ 0 := by omega
  have hne2 : sp.L1 + sp.L2 ≠ 0 := by omega
  simp only [hne1, hne2, ↓reduceIte] at ha
  change deg (chainParentTree sp.order sp.chains sp.chains_tiling sp.order_pos).toGraph ⟨0, sp.order_pos⟩ = _
  rw [h1, ha]; omega

theorem deg_b1 (sp : ThreeBranchSpec) :
    deg sp.graph sp.b1 = 2 + sp.P1.length := by
  have hc0 : { anchor := 0, start := 1, len := sp.L1 } ∈ sp.chains := by
    simp [chains, rawSpecs, buildChains]
  have hL1 := sp.hL1; have hL2 := sp.hL2
  have hdeg := chainParentTree_deg_pos sp.order sp.chains sp.chains_tiling sp.order_pos
    hc0 (v := sp.b1) (by simp [b1]; omega) (by simp [b1])
  have ha := sp.attachCount_chains sp.L1
  have hne0 : 0 ≠ sp.L1 := by omega
  have hne2 : sp.L1 + sp.L2 ≠ sp.L1 := by omega
  simp only [hne0, hne2, ↓reduceIte] at ha
  change deg (chainParentTree sp.order sp.chains sp.chains_tiling sp.order_pos).toGraph sp.b1 = _
  rw [hdeg]
  simp only [b1, ha]
  have hnot : ¬ (sp.L1 + 1 < 1 + sp.L1) := by omega
  simp [hnot]; omega

theorem deg_b2 (sp : ThreeBranchSpec) :
    deg sp.graph sp.b2 = 1 + sp.P2.length := by
  have hc1 : { anchor := sp.L1, start := 1 + sp.L1, len := sp.L2 } ∈ sp.chains := by
    simp [chains, rawSpecs, buildChains]
  have hL1 := sp.hL1; have hL2 := sp.hL2
  have hdeg := chainParentTree_deg_pos sp.order sp.chains sp.chains_tiling sp.order_pos
    hc1 (v := sp.b2) (by simp [b2]; omega) (by simp [b2])
  have ha := sp.attachCount_chains (sp.L1 + sp.L2)
  have hne0 : 0 ≠ sp.L1 + sp.L2 := by omega
  have hne1 : sp.L1 ≠ sp.L1 + sp.L2 := by omega
  simp only [hne0, hne1, ↓reduceIte] at ha
  change deg (chainParentTree sp.order sp.chains sp.chains_tiling sp.order_pos).toGraph sp.b2 = _
  rw [hdeg]
  simp only [b2, ha]
  have hnot : ¬ (sp.L1 + sp.L2 + 1 < 1 + sp.L1 + sp.L2) := by omega
  simp [hnot]

theorem deg_other_lt_three (sp : ThreeBranchSpec) (v : Fin sp.order)
    (h0 : v ≠ sp.b0) (h1 : v ≠ sp.b1) (h2 : v ≠ sp.b2) :
    deg sp.graph v ≤ 2 := by
  have hv0 : 0 < v.val := by
    by_cases h : 0 < v.val
    · exact h
    · exfalso; apply h0; exact Fin.ext (by simp [b0]; omega)
  have hv1 : sp.L1 ≠ v.val := fun h => h1 (Fin.ext (by simp [b1, h]))
  have hv2 : sp.L1 + sp.L2 ≠ v.val := fun h => h2 (Fin.ext (by simp [b2, h]))
  rcases chainTiling_cover sp.chains_tiling v.val hv0 v.isLt with ⟨c, hc, hlo, hhi⟩
  have hdeg := chainParentTree_deg_pos sp.order sp.chains sp.chains_tiling sp.order_pos
    hc (v := v) hlo hhi
  have ha := sp.attachCount_chains v.val
  have hne0 : 0 ≠ v.val := by omega
  simp only [hne0, hv1, hv2, ↓reduceIte] at ha
  change deg (chainParentTree sp.order sp.chains sp.chains_tiling sp.order_pos).toGraph v ≤ 2
  rw [hdeg, ha]
  by_cases hlt : v.val + 1 < c.start + c.len <;> simp [hlt]

theorem numBranchVertices_eq_three (sp : ThreeBranchSpec) :
    numBranchVertices sp.graph = 3 := by
  have hL1 := sp.hL1; have hL2 := sp.hL2
  have h01 : sp.b0 ≠ sp.b1 := fun h => by have := congrArg Fin.val h; simp [b0, b1] at this; omega
  have h02 : sp.b0 ≠ sp.b2 := fun h => by have := congrArg Fin.val h; simp [b0, b2] at this; omega
  have h12 : sp.b1 ≠ sp.b2 := fun h => by have := congrArg Fin.val h; simp [b1, b2] at this; omega
  have hnd1 : (branchVertices sp.graph).Nodup := (List.nodup_finRange _).filter _
  have hnd2 : ([sp.b0, sp.b1, sp.b2] : List (Fin sp.order)).Nodup := by
    simp [h01, h02, h12]
  have hiff : ∀ v : Fin sp.order, v ∈ branchVertices sp.graph ↔ v ∈ [sp.b0, sp.b1, sp.b2] := by
    intro v
    simp only [branchVertices, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
               List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro hdeg
      by_cases e0 : v = sp.b0
      · exact Or.inl e0
      · by_cases e1 : v = sp.b1
        · exact Or.inr (Or.inl e1)
        · by_cases e2 : v = sp.b2
          · exact Or.inr (Or.inr e2)
          · exfalso
            have := sp.deg_other_lt_three v e0 e1 e2
            omega
    · rintro (rfl | rfl | rfl)
      · rw [sp.deg_b0]; have := sp.hP0_len; omega
      · rw [sp.deg_b1]; have := sp.hP1_len; omega
      · rw [sp.deg_b2]; have := sp.hP2_len; omega
  unfold numBranchVertices
  exact perm_count_of_nodup_iff _ _ hnd1 hnd2 hiff

/-- Every chain in `sp.chains` yields a valid `Seg sp.graph`. -/
def chainSeg (sp : ThreeBranchSpec) (c : Chain) (hc : c ∈ sp.chains) : Seg sp.graph :=
  chainToSeg sp.chains sp.chains_tiling sp.order_pos c hc
    (by
      have hb := chainTiling_mem_bounds sp.chains_tiling c hc
      have hanc_mem : c.anchor ∈ sp.chains.map Chain.anchor := List.mem_map.mpr ⟨c, hc, rfl⟩
      unfold chains at hanc_mem
      rw [buildChains_map_anchor] at hanc_mem
      unfold rawSpecs at hanc_mem
      simp only [List.map_cons, List.map_append, List.map_map, Function.comp_def,
                 List.mem_cons, List.mem_append, List.mem_map] at hanc_mem
      rcases hanc_mem with ha0 | ha1 | (⟨_, _, ha0⟩ | ⟨_, _, ha1⟩) | ⟨_, _, ha2⟩
      · have hEq : (⟨c.anchor, by omega⟩ : Fin sp.order) = sp.b0 := Fin.ext ha0
        change deg sp.graph _ ≠ 2
        rw [hEq, sp.deg_b0]; have := sp.hP0_len; omega
      · have hEq : (⟨c.anchor, by omega⟩ : Fin sp.order) = sp.b1 := Fin.ext ha1
        change deg sp.graph _ ≠ 2
        rw [hEq, sp.deg_b1]; have := sp.hP1_len; omega
      · have hEq : (⟨c.anchor, by omega⟩ : Fin sp.order) = sp.b0 := Fin.ext ha0.symm
        change deg sp.graph _ ≠ 2
        rw [hEq, sp.deg_b0]; have := sp.hP0_len; omega
      · have hEq : (⟨c.anchor, by omega⟩ : Fin sp.order) = sp.b1 := Fin.ext ha1.symm
        change deg sp.graph _ ≠ 2
        rw [hEq, sp.deg_b1]; have := sp.hP1_len; omega
      · have hEq : (⟨c.anchor, by omega⟩ : Fin sp.order) = sp.b2 := Fin.ext ha2.symm
        change deg sp.graph _ ≠ 2
        rw [hEq, sp.deg_b2]; have := sp.hP2_len; omega)
    (by
      have hb := chainTiling_mem_bounds sp.chains_tiling c hc
      have hdeg := chainParentTree_deg_pos sp.order sp.chains sp.chains_tiling sp.order_pos
        hc (v := ⟨c.endIdx, by unfold Chain.endIdx; omega⟩)
        (by dsimp; unfold Chain.endIdx; omega) (by dsimp; unfold Chain.endIdx; omega)
      have hnot_lt : ¬ (c.endIdx + 1 < c.start + c.len) := by unfold Chain.endIdx; omega
      rw [hdeg]
      simp only [hnot_lt, ↓reduceIte, Nat.add_zero]
      have ha := sp.attachCount_chains c.endIdx
      have hL1 := sp.hL1; have hL2 := sp.hL2
      have hP0 := sp.hP0_len; have hP1 := sp.hP1_len; have hP2 := sp.hP2_len
      by_cases e0 : 0 = c.endIdx <;> by_cases e1 : sp.L1 = c.endIdx <;> by_cases e2 : sp.L1 + sp.L2 = c.endIdx <;>
        simp only [e0, e1, e2, ↓reduceIte] at ha <;> omega)
    (by
      intro x hx1 hx2
      have hb := chainTiling_mem_bounds sp.chains_tiling c hc
      have ha := sp.attachCount_chains x
      have hL1 := sp.hL1; have hL2 := sp.hL2
      have hne0 : 0 ≠ x := by omega
      have hne1 : sp.L1 ≠ x := by
        intro hEq
        have hc0 : { anchor := 0, start := 1, len := sp.L1 } ∈ sp.chains := by
          simp [chains, rawSpecs, buildChains]
        rcases List.get_of_mem hc with ⟨i, hi⟩
        rcases List.get_of_mem hc0 with ⟨j, hj⟩
        by_cases hij : i = j
        · have hcc : c = { anchor := 0, start := 1, len := sp.L1 } := by rw [← hi, ← hj, hij]
          rw [hcc] at hx2; simp at hx2; omega
        · exact chainTiling_disjoint sp.chains_tiling i j hij x
            (by rw [hi]; omega) (by rw [hi]; omega)
            (by rw [hj]; simp; omega) (by rw [hj]; simp; omega)
      have hne2 : sp.L1 + sp.L2 ≠ x := by
        intro hEq
        have hc1 : { anchor := sp.L1, start := 1 + sp.L1, len := sp.L2 } ∈ sp.chains := by
          simp [chains, rawSpecs, buildChains]
        rcases List.get_of_mem hc with ⟨i, hi⟩
        rcases List.get_of_mem hc1 with ⟨j, hj⟩
        by_cases hij : i = j
        · have hcc : c = { anchor := sp.L1, start := 1 + sp.L1, len := sp.L2 } := by rw [← hi, ← hj, hij]
          rw [hcc] at hx2; simp at hx2; omega
        · exact chainTiling_disjoint sp.chains_tiling i j hij x
            (by rw [hi]; omega) (by rw [hi]; omega)
            (by rw [hj]; simp; omega) (by rw [hj]; simp; omega)
      simp [hne0, hne1, hne2] at ha
      exact ha)

def allSegs (sp : ThreeBranchSpec) : List (Seg sp.graph) :=
  (List.finRange sp.chains.length).map (fun i => sp.chainSeg (sp.chains.get i) (List.get_mem _ i))

theorem allSegs_isDecomp (sp : ThreeBranchSpec) : IsSegmentDecomp sp.graph sp.allSegs :=
  chainToSeg_isDecomp sp.chains sp.chains_tiling sp.order_pos sp.allSegs
    (by
      have h : sp.allSegs.length = sp.chains.length := by simp [allSegs]
      exact h)
    (fun i => by
      have h : (sp.allSegs.get ⟨i.val, by simp [allSegs]⟩).hasEdge =
          (chainWalk sp.chains sp.chains_tiling sp.order_pos (sp.chains.get i) (List.get_mem _ i)).hasEdge := by
        simp only [allSegs, List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
        rfl
      exact h)

theorem allSegs_map_len (sp : ThreeBranchSpec) :
    sp.allSegs.map Seg.len = sp.L1 :: sp.L2 :: (sp.P0 ++ sp.P1 ++ sp.P2) := by
  have h1 : sp.allSegs.map Seg.len = sp.chains.map Chain.len := by
    apply List.ext_getElem
    · simp [allSegs]
    · intro i h1 h2
      simp only [allSegs, List.getElem_map, List.getElem_finRange]
      change (sp.chainSeg (sp.chains.get ⟨i, by simp [allSegs] at h1; exact h1⟩) _).walk.len = _
      simp only [chainSeg, chainToSeg, List.get_eq_getElem]
      exact chainWalk_len sp.chains sp.chains_tiling sp.order_pos _ _
  rw [h1]
  unfold chains
  rw [buildChains_map_len]
  simp [rawSpecs, List.map_append, List.map_map, Function.comp_def]

theorem hasSegmentSequence (sp : ThreeBranchSpec) (D : List Nat)
    (hSorted : List.Pairwise (· ≥ ·) D)
    (hPerm : List.Perm (sp.L1 :: sp.L2 :: (sp.P0 ++ sp.P1 ++ sp.P2)) D) :
    HasSegmentSequence sp.graph D := by
  refine ⟨hSorted, sp.allSegs, sp.allSegs_isDecomp, ?_⟩
  rw [sp.allSegs_map_len]
  exact hPerm

/-! ### Part 5: Exact Leaf Transmission Formula for `ThreeBranchSpec` -/

private def segBr1 (sp : ThreeBranchSpec) : Seg sp.graph :=
  sp.chainSeg { anchor := 0, start := 1, len := sp.L1 } (by simp [chains, rawSpecs, buildChains])

private def segBr2 (sp : ThreeBranchSpec) : Seg sp.graph :=
  sp.chainSeg { anchor := sp.L1, start := 1 + sp.L1, len := sp.L2 } (by simp [chains, rawSpecs, buildChains])

private theorem buildChains_append (off : Nat) (l₁ l₂ : List (Nat × Nat)) :
    buildChains off (l₁ ++ l₂) =
      buildChains off l₁ ++ buildChains (off + (l₁.map Prod.snd).sum) l₂ := by
  induction l₁ generalizing off with
  | nil => simp [buildChains]
  | cons al rest ih =>
    rcases al with ⟨a, l⟩
    simp [buildChains, ih, Nat.add_assoc]

private def chainsP0 (sp : ThreeBranchSpec) : List Chain :=
  buildChains (1 + sp.L1 + sp.L2) (sp.P0.map (fun p => (0, p)))

private def chainsP1 (sp : ThreeBranchSpec) : List Chain :=
  buildChains (1 + sp.L1 + sp.L2 + sp.P0.sum) (sp.P1.map (fun p => (sp.L1, p)))

private def chainsP2 (sp : ThreeBranchSpec) : List Chain :=
  buildChains (1 + sp.L1 + sp.L2 + sp.P0.sum + sp.P1.sum) (sp.P2.map (fun p => (sp.L1 + sp.L2, p)))

private theorem chains_split (sp : ThreeBranchSpec) :
    sp.chains =
      { anchor := 0, start := 1, len := sp.L1 } ::
      { anchor := sp.L1, start := 1 + sp.L1, len := sp.L2 } ::
      (sp.chainsP0 ++ sp.chainsP1 ++ sp.chainsP2) := by
  unfold chains rawSpecs chainsP0 chainsP1 chainsP2
  simp only [buildChains, buildChains_append]
  have hsum0 : ((sp.P0.map (fun p => (0, p))).map Prod.snd).sum = sp.P0.sum := by
    simp [List.map_map, Function.comp_def]
  have hsum1 : (((sp.P0.map (fun p => (0, p)) ++ sp.P1.map (fun p => (sp.L1, p))).map Prod.snd).sum) =
      sp.P0.sum + sp.P1.sum := by
    simp [List.map_append, List.sum_append, List.map_map, Function.comp_def]
  rw [hsum0, hsum1, Nat.add_assoc (1 + sp.L1 + sp.L2)]

private def segsOfSublist (sp : ThreeBranchSpec) (sub : List Chain)
    (hsub : ∀ c ∈ sub, c ∈ sp.chains) : List (Seg sp.graph) :=
  (List.finRange sub.length).map (fun i => sp.chainSeg (sub.get i) (hsub _ (List.get_mem _ i)))

private theorem segsOfSublist_map_len (sp : ThreeBranchSpec) (sub : List Chain)
    (hsub : ∀ c ∈ sub, c ∈ sp.chains) :
    (sp.segsOfSublist sub hsub).map Seg.len = sub.map Chain.len := by
  apply List.ext_getElem
  · simp [segsOfSublist]
  · intro i h1 h2
    simp only [segsOfSublist, List.getElem_map, List.getElem_finRange]
    change (sp.chainSeg (sub.get ⟨i, by simp [segsOfSublist] at h1; exact h1⟩) _).walk.len = _
    simp only [chainSeg, chainToSeg, List.get_eq_getElem]
    exact chainWalk_len sp.chains sp.chains_tiling sp.order_pos _ _

private def segsP0 (sp : ThreeBranchSpec) : List (Seg sp.graph) :=
  sp.segsOfSublist sp.chainsP0 (fun c hc => by rw [sp.chains_split]; simp [hc])

private def segsP1 (sp : ThreeBranchSpec) : List (Seg sp.graph) :=
  sp.segsOfSublist sp.chainsP1 (fun c hc => by rw [sp.chains_split]; simp [hc])

private def segsP2 (sp : ThreeBranchSpec) : List (Seg sp.graph) :=
  sp.segsOfSublist sp.chainsP2 (fun c hc => by rw [sp.chains_split]; simp [hc])

private theorem segsP0_map_len (sp : ThreeBranchSpec) : sp.segsP0.map Seg.len = sp.P0 := by
  rw [segsP0, segsOfSublist_map_len, chainsP0, buildChains_map_len]
  simp [List.map_map, Function.comp_def]

private theorem segsP1_map_len (sp : ThreeBranchSpec) : sp.segsP1.map Seg.len = sp.P1 := by
  rw [segsP1, segsOfSublist_map_len, chainsP1, buildChains_map_len]
  simp [List.map_map, Function.comp_def]

private theorem segsP2_map_len (sp : ThreeBranchSpec) : sp.segsP2.map Seg.len = sp.P2 := by
  rw [segsP2, segsOfSublist_map_len, chainsP2, buildChains_map_len]
  simp [List.map_map, Function.comp_def]

private theorem segsP0_start (sp : ThreeBranchSpec) : ∀ s ∈ sp.segsP0, s.startVert = sp.b0 := by
  intro s hs
  simp only [segsP0, segsOfSublist, List.mem_map, List.mem_finRange, true_and] at hs
  rcases hs with ⟨i, rfl⟩
  have hmem : (sp.chainsP0.get i).anchor ∈ sp.chainsP0.map Chain.anchor :=
    List.mem_map.mpr ⟨_, List.get_mem _ i, rfl⟩
  unfold chainsP0 at hmem
  rw [buildChains_map_anchor] at hmem
  simp only [List.map_map, Function.comp_def, List.mem_map] at hmem
  rcases hmem with ⟨_, _, ha⟩
  exact Fin.ext ha.symm

private theorem segsP1_start (sp : ThreeBranchSpec) : ∀ s ∈ sp.segsP1, s.startVert = sp.b1 := by
  intro s hs
  simp only [segsP1, segsOfSublist, List.mem_map, List.mem_finRange, true_and] at hs
  rcases hs with ⟨i, rfl⟩
  have hmem : (sp.chainsP1.get i).anchor ∈ sp.chainsP1.map Chain.anchor :=
    List.mem_map.mpr ⟨_, List.get_mem _ i, rfl⟩
  unfold chainsP1 at hmem
  rw [buildChains_map_anchor] at hmem
  simp only [List.map_map, Function.comp_def, List.mem_map] at hmem
  rcases hmem with ⟨_, _, ha⟩
  exact Fin.ext ha.symm

private theorem segsP2_start (sp : ThreeBranchSpec) : ∀ s ∈ sp.segsP2, s.startVert = sp.b2 := by
  intro s hs
  simp only [segsP2, segsOfSublist, List.mem_map, List.mem_finRange, true_and] at hs
  rcases hs with ⟨i, rfl⟩
  have hmem : (sp.chainsP2.get i).anchor ∈ sp.chainsP2.map Chain.anchor :=
    List.mem_map.mpr ⟨_, List.get_mem _ i, rfl⟩
  unfold chainsP2 at hmem
  rw [buildChains_map_anchor] at hmem
  simp only [List.map_map, Function.comp_def, List.mem_map] at hmem
  rcases hmem with ⟨_, _, ha⟩
  exact Fin.ext ha.symm

private theorem segBr1_ends (sp : ThreeBranchSpec) :
    sp.segBr1.startVert = sp.b0 ∧ sp.segBr1.endVert = sp.b1 ∧ sp.segBr1.len = sp.L1 := by
  have hL1 := sp.hL1
  refine ⟨Fin.ext rfl, Fin.ext ?_, ?_⟩
  · simp [segBr1, chainSeg, chainToSeg, Chain.endIdx, b1]
  · simp only [segBr1, chainSeg, chainToSeg, Seg.len]
    exact chainWalk_len sp.chains sp.chains_tiling sp.order_pos _ _

private theorem segBr2_ends (sp : ThreeBranchSpec) :
    sp.segBr2.startVert = sp.b1 ∧ sp.segBr2.endVert = sp.b2 ∧ sp.segBr2.len = sp.L2 := by
  have hL2 := sp.hL2
  refine ⟨Fin.ext rfl, Fin.ext ?_, ?_⟩
  · simp [segBr2, chainSeg, chainToSeg, Chain.endIdx, b2]; omega
  · simp only [segBr2, chainSeg, chainToSeg, Seg.len]
    exact chainWalk_len sp.chains sp.chains_tiling sp.order_pos _ _

private theorem allVerts_nodup_and_mem (sp : ThreeBranchSpec) :
    let segsList := sp.segBr1 :: sp.segBr2 :: (sp.segsP0 ++ sp.segsP1 ++ sp.segsP2)
    (sp.b0 :: segsList.flatMap Seg.nonStartVerts).Nodup ∧
    (∀ x : Fin sp.order, x ∈ sp.b0 :: segsList.flatMap Seg.nonStartVerts) := by
  let segsList := sp.segBr1 :: sp.segBr2 :: (sp.segsP0 ++ sp.segsP1 ++ sp.segsP2)
  have hlen : segsList.length = sp.chains.length := by
    rw [sp.chains_split]
    simp [segsList, segsP0, segsP1, segsP2, segsOfSublist]
  have htail_mem : ∀ (i : Fin segsList.length) (x : Fin sp.order),
      x ∈ (segsList.get i).nonStartVerts ↔
        (sp.chains.get ⟨i.val, by omega⟩).start ≤ x.val ∧
        x.val < (sp.chains.get ⟨i.val, by omega⟩).start + (sp.chains.get ⟨i.val, by omega⟩).len := by
    intro i x
    -- Compare segsList.get i with sp.chainSeg (sp.chains.get ⟨i.val, _⟩) _
    have hseg_tail : (segsList.get i).nonStartVerts =
        (chainWalk sp.chains sp.chains_tiling sp.order_pos (sp.chains.get ⟨i.val, by omega⟩) (List.get_mem _ _)).verts.tail := by
      have hi_lt : i.val < segsList.length := i.isLt
      have hchains_eq := sp.chains_split
      have hcw_congr : ∀ {c₁ c₂ : Chain} (h₁ : c₁ ∈ sp.chains) (h₂ : c₂ ∈ sp.chains), c₁ = c₂ →
          (chainWalk sp.chains sp.chains_tiling sp.order_pos c₁ h₁).verts.tail =
          (chainWalk sp.chains sp.chains_tiling sp.order_pos c₂ h₂).verts.tail := by
        intro c₁ c₂ h₁ h₂ heq; subst heq; rfl
      have heq_sub : ∀ (idx : Nat) (h1 : idx < segsList.length) (h2 : idx < sp.chains.length),
          (segsList[idx]'h1).nonStartVerts =
          (chainWalk sp.chains sp.chains_tiling sp.order_pos (sp.chains[idx]'h2) (List.getElem_mem h2)).verts.tail := by
        intro idx h1 h2
        match idx with
        | 0 =>
          have hc0 : sp.chains[0]'h2 = { anchor := 0, start := 1, len := sp.L1 } := by
            simp [chains, rawSpecs, buildChains]
          simp only [segsList, segBr1, chainSeg, chainToSeg, Seg.nonStartVerts]
          congr 2
        | 1 =>
          have hc1 : sp.chains[1]'h2 = { anchor := sp.L1, start := 1 + sp.L1, len := sp.L2 } := by
            simp [chains, rawSpecs, buildChains]
          simp only [segsList, List.getElem_cons_succ, segBr2, chainSeg, chainToSeg, Seg.nonStartVerts]
          congr 2
        | k + 2 =>
          have hk1 : k < (sp.segsP0 ++ sp.segsP1 ++ sp.segsP2).length := by
            simp only [segsList, List.length_cons] at h1; omega
          have hk2 : k < (sp.chainsP0 ++ sp.chainsP1 ++ sp.chainsP2).length := by
            rw [hchains_eq] at h2; simp only [List.length_cons] at h2; omega
          have hch_k : sp.chains[k + 2]'h2 = (sp.chainsP0 ++ sp.chainsP1 ++ sp.chainsP2)[k]'hk2 := by
            have hget : ∀ {l₁ l₂ : List Chain} (heq : l₁ = l₂) (idx : Nat) (ha : idx < l₁.length) (hb : idx < l₂.length),
                l₁[idx]'ha = l₂[idx]'hb := by
              intro l₁ l₂ heq; subst heq; intro _ _ _; rfl
            exact hget hchains_eq (k + 2) h2 (by simp only [List.length_cons]; omega)
          have hsg_k : segsList[k + 2]'h1 = (sp.segsP0 ++ sp.segsP1 ++ sp.segsP2)[k]'hk1 := rfl
          rw [hsg_k]
          by_cases h0 : k < sp.chainsP0.length
          · have h0s : k < sp.segsP0.length := by simp [segsP0, segsOfSublist, h0]
            have h0a : k < (sp.segsP0 ++ sp.segsP1).length := by simp; omega
            have h0c : k < (sp.chainsP0 ++ sp.chainsP1).length := by simp; omega
            rw [List.getElem_append_left h0a, List.getElem_append_left h0s]
            have hc_eq : sp.chains[k + 2]'h2 = sp.chainsP0[k]'h0 := by
              rw [hch_k, List.getElem_append_left h0c, List.getElem_append_left h0]
            simp only [segsP0, segsOfSublist]
            rw [List.getElem_map, List.getElem_finRange]
            simp only [chainSeg, chainToSeg, Seg.nonStartVerts, List.get_eq_getElem, Fin.val_cast]
            exact hcw_congr _ _ hc_eq.symm
          · by_cases h1' : k < sp.chainsP0.length + sp.chainsP1.length
            · have h1s : k < (sp.segsP0 ++ sp.segsP1).length := by
                simp [segsP0, segsP1, segsOfSublist]; omega
              have h0s : ¬ (k < sp.segsP0.length) := by simp [segsP0, segsOfSublist]; omega
              have h1c : k < (sp.chainsP0 ++ sp.chainsP1).length := by simp; omega
              rw [List.getElem_append_left h1s, List.getElem_append_right (Nat.le_of_not_lt h0s)]
              have hlen0 : sp.segsP0.length = sp.chainsP0.length := by simp [segsP0, segsOfSublist]
              have hc_eq : sp.chains[k + 2]'h2 = sp.chainsP1[k - sp.chainsP0.length]'(by omega) := by
                rw [hch_k, List.getElem_append_left h1c, List.getElem_append_right (Nat.le_of_not_lt h0)]
              simp only [segsP1, segsOfSublist]
              rw [List.getElem_map, List.getElem_finRange]
              simp only [chainSeg, chainToSeg, Seg.nonStartVerts, List.get_eq_getElem, Fin.val_cast]
              have hc_eq' : sp.chainsP1[k - sp.segsP0.length]'(by omega) = sp.chains[k + 2]'h2 := by
                simpa [hlen0] using hc_eq.symm
              exact hcw_congr _ _ hc_eq'
            · have h1s : ¬ (k < (sp.segsP0 ++ sp.segsP1).length) := by
                simp [segsP0, segsP1, segsOfSublist]; omega
              have h1c : ¬ (k < (sp.chainsP0 ++ sp.chainsP1).length) := by simp; omega
              rw [List.getElem_append_right (Nat.le_of_not_lt h1s)]
              have hlen01 : (sp.segsP0 ++ sp.segsP1).length = (sp.chainsP0 ++ sp.chainsP1).length := by
                simp [segsP0, segsP1, segsOfSublist]
              have hk2_p2 : k - (sp.chainsP0 ++ sp.chainsP1).length < sp.chainsP2.length := by
                simp only [List.length_append] at hk2 h1c ⊢; omega
              have hc_eq : sp.chains[k + 2]'h2 = sp.chainsP2[k - (sp.chainsP0 ++ sp.chainsP1).length]'hk2_p2 := by
                rw [hch_k, List.getElem_append_right (Nat.le_of_not_lt h1c)]
              simp only [segsP2, segsOfSublist]
              rw [List.getElem_map, List.getElem_finRange]
              simp only [chainSeg, chainToSeg, Seg.nonStartVerts, List.get_eq_getElem, Fin.val_cast]
              have hc_eq' : sp.chainsP2[k - (sp.segsP0 ++ sp.segsP1).length]'(by omega) = sp.chains[k + 2]'h2 := by
                simpa [hlen01] using hc_eq.symm
              exact hcw_congr _ _ hc_eq'
      simpa [List.get_eq_getElem] using heq_sub i.val hi_lt (by omega)
    rw [hseg_tail]
    exact mem_chainWalk_tail_iff sp.chains sp.chains_tiling sp.order_pos _ _ x
  constructor
  · rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨s, hs, hxb0⟩
      rcases List.get_of_mem hs with ⟨i, rfl⟩
      have hrange := (htail_mem i sp.b0).mp hxb0
      have hi_lt : i.val < sp.chains.length := hlen ▸ i.isLt
      have hb := chainTiling_mem_bounds sp.chains_tiling _ (List.get_mem _ ⟨i.val, hi_lt⟩)
      have hb1 : 1 ≤ (sp.chains.get ⟨i.val, hi_lt⟩).start := hb.1
      have hlo : (sp.chains.get ⟨i.val, hi_lt⟩).start ≤ 0 := hrange.1
      omega
    · apply nodup_flatMap_of_disjoint segsList Seg.nonStartVerts
      · intro s _; exact s.nonStartVerts_nodup
      · intro i j hij x hxi hxj
        have hi := (htail_mem i x).mp hxi
        have hj := (htail_mem j x).mp hxj
        have hne : (⟨i.val, by omega⟩ : Fin sp.chains.length) ≠ ⟨j.val, by omega⟩ := by
          intro h; apply hij; apply Fin.ext
          have hv := congrArg Fin.val h; exact hv
        exact chainTiling_disjoint sp.chains_tiling _ _ hne x hi.1 hi.2 hj.1 hj.2
  · intro x
    by_cases hx0 : x = sp.b0
    · subst hx0; exact List.mem_cons_self
    · have hpos : 0 < x.val := by
        by_cases h : 0 < x.val
        · exact h
        · exfalso; apply hx0; exact Fin.ext (by simp [b0]; omega)
      rcases chainTiling_cover sp.chains_tiling x.val hpos x.isLt with ⟨c, hc, hlo, hhi⟩
      rcases List.get_of_mem hc with ⟨i, hi⟩
      apply List.mem_cons_of_mem
      rw [List.mem_flatMap]
      refine ⟨segsList.get ⟨i.val, by omega⟩, List.get_mem _ _, ?_⟩
      rw [htail_mem ⟨i.val, by omega⟩ x]
      have hi' : sp.chains.get ⟨i.val, by omega⟩ = c := hi
      rw [hi']
      exact ⟨hlo, hhi⟩

private theorem leaf_is_pendant_end (sp : ThreeBranchSpec) (v : Fin sp.order)
    (hleaf : IsLeaf sp.graph v) :
    (∃ s ∈ sp.segsP0, s.endVert = v) ∨
    (∃ s ∈ sp.segsP1, s.endVert = v) ∨
    (∃ s ∈ sp.segsP2, s.endVert = v) := by
  have hv0 : 0 < v.val := by
    by_cases h : 0 < v.val
    · exact h
    · exfalso
      have heq : v = sp.b0 := Fin.ext (by simp [b0]; omega)
      unfold IsLeaf at hleaf
      rw [heq, sp.deg_b0] at hleaf
      have := sp.hP0_len; omega
  rcases chainTiling_cover sp.chains_tiling v.val hv0 v.isLt with ⟨c, hc, hlo, hhi⟩
  have hdeg := chainParentTree_deg_pos sp.order sp.chains sp.chains_tiling sp.order_pos hc hlo hhi
  change deg (chainParentTree sp.order sp.chains sp.chains_tiling sp.order_pos).toGraph v = 1 at hleaf
  rw [hdeg] at hleaf
  have hnot_int : ¬ (v.val + 1 < c.start + c.len) := by
    intro hlt; simp [hlt] at hleaf
  have hv_end : v.val = c.endIdx := by unfold Chain.endIdx; omega
  have ha0 : attachCount sp.chains v.val = 0 := by simp [hnot_int] at hleaf; exact hleaf
  have hv_ne_b1 : v.val ≠ sp.L1 := by
    intro h; rw [h, sp.attachCount_chains] at ha0; simp at ha0
  have hv_ne_b2 : v.val ≠ sp.L1 + sp.L2 := by
    intro h
    have hge : sp.P2.length ≤ attachCount sp.chains (sp.L1 + sp.L2) := by
      rw [sp.attachCount_chains]; simp
    have hP2 := sp.hP2_len
    rw [h] at ha0; omega
  rw [sp.chains_split] at hc
  rcases List.mem_cons.mp hc with rfl | hc'
  · exfalso; simp [Chain.endIdx] at hv_end; have := sp.hL1; omega
  · rcases List.mem_cons.mp hc' with rfl | hc''
    · exfalso; simp [Chain.endIdx] at hv_end; have := sp.hL2; omega
    · rcases List.mem_append.mp hc'' with hc01 | hc2
      · rcases List.mem_append.mp hc01 with hc0 | hc1
        · left
          rcases List.get_of_mem hc0 with ⟨i, hi⟩
          refine ⟨sp.segsP0.get ⟨i.val, by simp [segsP0, segsOfSublist]⟩, List.get_mem _ _, ?_⟩
          apply Fin.ext
          simp only [segsP0, segsOfSublist, List.get_eq_getElem]
          rw [List.getElem_map, List.getElem_finRange]
          simp only [chainSeg, chainToSeg, Fin.val_cast]
          rw [List.get_eq_getElem] at hi
          rw [hi]
          exact hv_end.symm
        · right; left
          rcases List.get_of_mem hc1 with ⟨i, hi⟩
          refine ⟨sp.segsP1.get ⟨i.val, by simp [segsP1, segsOfSublist]⟩, List.get_mem _ _, ?_⟩
          apply Fin.ext
          simp only [segsP1, segsOfSublist, List.get_eq_getElem]
          rw [List.getElem_map, List.getElem_finRange]
          simp only [chainSeg, chainToSeg, Fin.val_cast]
          rw [List.get_eq_getElem] at hi
          rw [hi]
          exact hv_end.symm
      · right; right
        rcases List.get_of_mem hc2 with ⟨i, hi⟩
        refine ⟨sp.segsP2.get ⟨i.val, by simp [segsP2, segsOfSublist]⟩, List.get_mem _ _, ?_⟩
        apply Fin.ext
        simp only [segsP2, segsOfSublist, List.get_eq_getElem]
        rw [List.getElem_map, List.getElem_finRange]
        simp only [chainSeg, chainToSeg, Fin.val_cast]
        rw [List.get_eq_getElem] at hi
        rw [hi]
        exact hv_end.symm

private theorem walk_castBoth_len {n : Nat} {G : SimpleGraph n} {u u' v v' : Fin n}
    (hu : u = u') (hv : v = v') (w : Walk G u v) :
    (w.castBoth hu hv).len = w.len := by
  cases hu; cases hv; rfl

/-- Helper: given a walk `p` from `u0` to `a` whose vertices lie in a prefix `pref`,
    and a segment `s` starting at `a` whose `nonStartVerts` are disjoint from `pref`,
    compute the sum of `graphDist` over `s.nonStartVerts`. -/
private theorem sum_seg_tail_from_prefix {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u0 a : Fin n} (p : Walk G u0 a) (hp_nd : p.verts.Nodup)
    (s : Seg G) (hs_start : s.startVert = a)
    (pref : List (Fin n)) (hp_sub : ∀ z ∈ p.verts, z ∈ pref)
    (hdisj : ∀ z ∈ pref, z ∈ s.nonStartVerts → False) :
    (s.nonStartVerts.map (graphDist G u0)).sum = s.len * p.len + tri s.len := by
  let p' : Walk G u0 s.startVert := p.castEnd hs_start.symm
  apply Walk.sum_tail_linear s.walk hT s.nodup u0 p.len p'
    (by rw [Walk.castEnd_verts]; exact hp_nd) (Walk.castEnd_len _ _)
  intro z hz1 hz2
  rw [Walk.castEnd_verts] at hz1
  by_cases hza : z = s.startVert
  · exact hza
  · exfalso
    rw [s.walk.verts_eq_cons_tail] at hz2
    have hns := (List.mem_cons.mp hz2).resolve_left hza
    exact hdisj z (hp_sub z hz1) hns

/-- Exact transmission of any leaf on a pendant segment at `b₀`. -/
theorem transmission_leaf_P0 (sp : ThreeBranchSpec) (D : List Nat)
    (hPerm : List.Perm (sp.L1 :: sp.L2 :: (sp.P0 ++ sp.P1 ++ sp.P2)) D)
    {s0 : Seg sp.graph} (hs0 : s0 ∈ sp.segsP0) :
    transmission sp.graph s0.endVert =
      segConst D + sp.L1 * (sp.L2 + sp.P1.sum + sp.P2.sum) + sp.L2 * sp.P2.sum +
      s0.len * (D.sum - s0.len) := by
  have hT := sp.graph_isTree
  rcases sp.allVerts_nodup_and_mem with ⟨hall_nd, hall_mem⟩
  rcases List.get_of_mem hs0 with ⟨i0, hi0⟩
  let pref0 := sp.segsP0.take i0.val
  let suff0 := sp.segsP0.drop (i0.val + 1)
  let rest0 := pref0 ++ suff0
  have hperm0 : List.Perm sp.segsP0 (s0 :: rest0) := by
    have h1 := List.take_append_drop i0.val sp.segsP0
    have h2 : sp.segsP0.drop i0.val = s0 :: suff0 := by
      rw [List.drop_eq_getElem_cons i0.isLt]
      exact congrArg (· :: suff0) (by simpa [List.get_eq_getElem] using hi0)
    rw [h2] at h1
    rw [← h1]
    exact List.perm_middle
  have hs0_start : s0.startVert = sp.b0 := sp.segsP0_start s0 hs0
  rcases sp.segBr1_ends with ⟨hbr1_s, hbr1_e, hbr1_len⟩
  rcases sp.segBr2_ends with ⟨hbr2_s, hbr2_e, hbr2_len⟩
  -- Permute allVerts into: s0.verts ++ sbr1.ns ++ sbr2.ns ++ rest0.ns ++ segsP1.ns ++ segsP2.ns
  let L_all := s0.verts ++ sp.segBr1.nonStartVerts ++ sp.segBr2.nonStartVerts ++
    rest0.flatMap Seg.nonStartVerts ++ sp.segsP1.flatMap Seg.nonStartVerts ++ sp.segsP2.flatMap Seg.nonStartVerts
  have hperm_segs : List.Perm (sp.segBr1 :: sp.segBr2 :: (sp.segsP0 ++ sp.segsP1 ++ sp.segsP2))
      (s0 :: sp.segBr1 :: sp.segBr2 :: (rest0 ++ sp.segsP1 ++ sp.segsP2)) := by
    have h1 : List.Perm (sp.segsP0 ++ sp.segsP1 ++ sp.segsP2) (s0 :: (rest0 ++ sp.segsP1 ++ sp.segsP2)) := by
      simpa [List.cons_append] using (hperm0.append_right sp.segsP1).append_right sp.segsP2
    have h2 := (h1.cons sp.segBr2).trans (List.Perm.swap _ _ _)
    exact (h2.cons sp.segBr1).trans (List.Perm.swap _ _ _)
  have hperm_v : List.Perm (sp.b0 :: (sp.segBr1 :: sp.segBr2 :: (sp.segsP0 ++ sp.segsP1 ++ sp.segsP2)).flatMap Seg.nonStartVerts) L_all := by
    have hf := (perm_flatMap hperm_segs Seg.nonStartVerts).cons sp.b0
    have heq : sp.b0 :: (s0 :: sp.segBr1 :: sp.segBr2 :: (rest0 ++ sp.segsP1 ++ sp.segsP2)).flatMap Seg.nonStartVerts = L_all := by
      simp only [List.flatMap_cons, List.flatMap_append, L_all, s0.verts_eq_cons_nonStartVerts, hs0_start,
                 List.cons_append, List.append_assoc]
    rwa [heq] at hf
  have hL_nd : L_all.Nodup := hperm_v.nodup_iff.mp hall_nd
  have hL_mem : ∀ x, x ∈ L_all := fun x => hperm_v.mem_iff.mp (hall_mem x)
  let u0 := s0.endVert
  have htr : transmission sp.graph u0 = (L_all.map (graphDist sp.graph u0)).sum :=
    sum_map_eq_of_perm_finRange L_all (graphDist sp.graph u0) hL_nd hL_mem
  simp only [L_all, List.map_append, List.sum_append, sum_map_flatMap] at htr
  -- Walk p_b0 : u0 → b0
  let p_b0 : Walk sp.graph u0 sp.b0 := s0.walk.reverse.castEnd hs0_start
  have hp0_nd : p_b0.verts.Nodup := by rw [Walk.castEnd_verts]; exact Walk.reverse_nodup _ s0.nodup
  have hp0_len : p_b0.len = s0.len := (Walk.castEnd_len _ _).trans s0.reverse_len
  have hp0_sub : ∀ z ∈ p_b0.verts, z ∈ s0.verts := by
    intro z hz; rw [Walk.castEnd_verts, Walk.reverse_verts, List.mem_reverse] at hz; exact hz
  -- Extract pairwise disjointness from hL_nd
  have hnd_5 := List.nodup_append.mp hL_nd
  have hnd_4 := List.nodup_append.mp hnd_5.1
  have hnd_3 := List.nodup_append.mp hnd_4.1
  have hnd_2 := List.nodup_append.mp hnd_3.1
  have hnd_1 := List.nodup_append.mp hnd_2.1
  -- Walk p_b1 : u0 → b1
  let p_b1 : Walk sp.graph u0 sp.b1 := (p_b0.append (sp.segBr1.walk.castBoth hbr1_s hbr1_e))
  have hp1_nd : p_b1.verts.Nodup := by
    apply Walk.append_nodup p_b0 _ hp0_nd (by rw [Walk.castBoth_verts]; exact sp.segBr1.nodup)
    intro z hz1 hz2
    rw [Walk.castBoth_verts] at hz2
    by_cases hzb : z = sp.b0
    · exact hzb
    · exfalso
      change z ∈ sp.segBr1.verts at hz2
      rw [sp.segBr1.verts_eq_cons_nonStartVerts, hbr1_s] at hz2
      exact hnd_1.2.2 z (hp0_sub z hz1) z ((List.mem_cons.mp hz2).resolve_left hzb) rfl
  have hp1_len : p_b1.len = s0.len + sp.L1 := by
    rw [Walk.append_len, hp0_len, walk_castBoth_len]
    exact congrArg (s0.len + ·) hbr1_len
  have hp1_sub : ∀ z ∈ p_b1.verts, z ∈ s0.verts ++ sp.segBr1.nonStartVerts := by
    intro z hz
    rw [Walk.append_verts_eq, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact List.mem_append_left _ (hp0_sub z ((List.dropLast_sublist _).subset h1))
    · rw [Walk.castBoth_verts] at h2
      change z ∈ sp.segBr1.verts at h2
      rw [sp.segBr1.verts_eq_cons_nonStartVerts, hbr1_s] at h2
      rcases List.mem_cons.mp h2 with rfl | hns
      · exact List.mem_append_left _ (hs0_start ▸ s0.walk.start_mem_verts)
      · exact List.mem_append_right _ hns
  -- Walk p_b2 : u0 → b2
  let p_b2 : Walk sp.graph u0 sp.b2 := p_b1.append (sp.segBr2.walk.castBoth hbr2_s hbr2_e)
  have hp2_nd : p_b2.verts.Nodup := by
    apply Walk.append_nodup p_b1 _ hp1_nd (by rw [Walk.castBoth_verts]; exact sp.segBr2.nodup)
    intro z hz1 hz2
    rw [Walk.castBoth_verts] at hz2
    by_cases hzb : z = sp.b1
    · exact hzb
    · exfalso
      change z ∈ sp.segBr2.verts at hz2
      rw [sp.segBr2.verts_eq_cons_nonStartVerts, hbr2_s] at hz2
      exact hnd_2.2.2 z (hp1_sub z hz1) z ((List.mem_cons.mp hz2).resolve_left hzb) rfl
  have hp2_len : p_b2.len = s0.len + sp.L1 + sp.L2 := by
    rw [Walk.append_len, hp1_len, walk_castBoth_len]
    exact congrArg (s0.len + sp.L1 + ·) hbr2_len
  have hp2_sub : ∀ z ∈ p_b2.verts, z ∈ s0.verts ++ sp.segBr1.nonStartVerts ++ sp.segBr2.nonStartVerts := by
    intro z hz
    rw [Walk.append_verts_eq, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact List.mem_append_left _ (hp1_sub z ((List.dropLast_sublist _).subset h1))
    · rw [Walk.castBoth_verts] at h2
      change z ∈ sp.segBr2.verts at h2
      rw [sp.segBr2.verts_eq_cons_nonStartVerts, hbr2_s] at h2
      rcases List.mem_cons.mp h2 with rfl | hns
      · exact List.mem_append_left _ (List.mem_append_right _ (hbr1_e ▸ sp.segBr1.end_mem_nonStartVerts))
      · exact List.mem_append_right _ hns
  -- Compute each of the 6 sums
  have hsum_s0 : (s0.verts.map (graphDist sp.graph u0)).sum = tri s0.len :=
    Walk.sum_verts_from_end s0.walk hT s0.nodup
  have hsum_br1 : (sp.segBr1.nonStartVerts.map (graphDist sp.graph u0)).sum = sp.L1 * s0.len + tri sp.L1 := by
    have := sum_seg_tail_from_prefix hT p_b0 hp0_nd sp.segBr1 hbr1_s s0.verts hp0_sub
      (fun z h1 h2 => hnd_1.2.2 z h1 z h2 rfl)
    rwa [hp0_len, hbr1_len] at this
  have hsum_br2 : (sp.segBr2.nonStartVerts.map (graphDist sp.graph u0)).sum =
      sp.L2 * (s0.len + sp.L1) + tri sp.L2 := by
    have := sum_seg_tail_from_prefix hT p_b1 hp1_nd sp.segBr2 hbr2_s
      (s0.verts ++ sp.segBr1.nonStartVerts) hp1_sub
      (fun z h1 h2 => hnd_2.2.2 z h1 z h2 rfl)
    rwa [hp1_len, hbr2_len] at this
  have hsum_rest0 : (rest0.map (fun s => (s.nonStartVerts.map (graphDist sp.graph u0)).sum)).sum =
      (rest0.map Seg.len).sum * s0.len + (rest0.map (fun s => tri s.len)).sum := by
    have heach : rest0.map (fun s => (s.nonStartVerts.map (graphDist sp.graph u0)).sum) =
        rest0.map (fun s => s.len * s0.len + tri s.len) := by
      apply List.map_congr_left
      intro s hs
      have hstart := sp.segsP0_start s (hperm0.mem_iff.mpr (List.mem_cons_of_mem _ hs))
      have := sum_seg_tail_from_prefix hT p_b0 hp0_nd s hstart s0.verts hp0_sub
        (fun z h1 h2 => hnd_3.2.2 z (List.mem_append_left _ (List.mem_append_left _ h1)) z
          (List.mem_flatMap.mpr ⟨s, hs, h2⟩) rfl)
      rwa [hp0_len] at this
    rw [heach, sum_map_add, sum_map_mul_right]
  have hsum_P1 : (sp.segsP1.map (fun s => (s.nonStartVerts.map (graphDist sp.graph u0)).sum)).sum =
      (sp.segsP1.map Seg.len).sum * (s0.len + sp.L1) + (sp.segsP1.map (fun s => tri s.len)).sum := by
    have heach : sp.segsP1.map (fun s => (s.nonStartVerts.map (graphDist sp.graph u0)).sum) =
        sp.segsP1.map (fun s => s.len * (s0.len + sp.L1) + tri s.len) := by
      apply List.map_congr_left
      intro s hs
      have := sum_seg_tail_from_prefix hT p_b1 hp1_nd s (sp.segsP1_start s hs)
        (s0.verts ++ sp.segBr1.nonStartVerts) hp1_sub
        (fun z h1 h2 => hnd_4.2.2 z (List.mem_append_left _ (List.mem_append_left _ h1)) z
          (List.mem_flatMap.mpr ⟨s, hs, h2⟩) rfl)
      rwa [hp1_len] at this
    rw [heach, sum_map_add, sum_map_mul_right]
  have hsum_P2 : (sp.segsP2.map (fun s => (s.nonStartVerts.map (graphDist sp.graph u0)).sum)).sum =
      (sp.segsP2.map Seg.len).sum * (s0.len + sp.L1 + sp.L2) + (sp.segsP2.map (fun s => tri s.len)).sum := by
    have heach : sp.segsP2.map (fun s => (s.nonStartVerts.map (graphDist sp.graph u0)).sum) =
        sp.segsP2.map (fun s => s.len * (s0.len + sp.L1 + sp.L2) + tri s.len) := by
      apply List.map_congr_left
      intro s hs
      have := sum_seg_tail_from_prefix hT p_b2 hp2_nd s (sp.segsP2_start s hs)
        (s0.verts ++ sp.segBr1.nonStartVerts ++ sp.segBr2.nonStartVerts) hp2_sub
        (fun z h1 h2 => hnd_5.2.2 z (List.mem_append_left _ (List.mem_append_left _ h1)) z
          (List.mem_flatMap.mpr ⟨s, hs, h2⟩) rfl)
      rwa [hp2_len] at this
    rw [heach, sum_map_add, sum_map_mul_right]
  rw [hsum_s0, hsum_br1, hsum_br2, hsum_rest0, hsum_P1, hsum_P2] at htr
  -- Relate sums to D, P0, P1, P2
  have hP0_perm : List.Perm sp.P0 (s0.len :: rest0.map Seg.len) := by
    rw [← sp.segsP0_map_len]; exact hperm0.map Seg.len
  have hP0_sum : sp.P0.sum = s0.len + (rest0.map Seg.len).sum := by
    simpa using perm_sum_eq hP0_perm
  have hD_sum : D.sum = sp.L1 + sp.L2 + sp.P0.sum + sp.P1.sum + sp.P2.sum := by
    have := perm_sum_eq hPerm
    simp only [List.sum_cons, List.sum_append] at this
    omega
  have hD_const : segConst D =
      tri sp.L1 + tri sp.L2 + tri s0.len +
      (rest0.map (fun s => tri s.len)).sum +
      (sp.segsP1.map (fun s => tri s.len)).sum +
      (sp.segsP2.map (fun s => tri s.len)).sum := by
    have h1 := segConst_perm hPerm.symm
    have h2 := segConst_perm hP0_perm
    have h3 : segConst sp.P1 = (sp.segsP1.map (fun s => tri s.len)).sum := by
      rw [← sp.segsP1_map_len]; simp [segConst, List.map_map, Function.comp_def]
    have h4 : segConst sp.P2 = (sp.segsP2.map (fun s => tri s.len)).sum := by
      rw [← sp.segsP2_map_len]; simp [segConst, List.map_map, Function.comp_def]
    simp only [segConst, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
               List.map_map, Function.comp_def] at h1 h2 h3 h4 ⊢
    omega
  rw [sp.segsP1_map_len, sp.segsP2_map_len] at htr
  have hsub : D.sum - s0.len = sp.L1 + sp.L2 + (rest0.map Seg.len).sum + sp.P1.sum + sp.P2.sum := by omega
  rw [htr, hD_const, hsub]
  simp only [Nat.mul_add]
  have c1 : sp.L1 * s0.len = s0.len * sp.L1 := Nat.mul_comm _ _
  have c2 : sp.L2 * s0.len = s0.len * sp.L2 := Nat.mul_comm _ _
  have c3 : (rest0.map Seg.len).sum * s0.len = s0.len * (rest0.map Seg.len).sum := Nat.mul_comm _ _
  have c4 : sp.P1.sum * s0.len = s0.len * sp.P1.sum := Nat.mul_comm _ _
  have c5 : sp.P2.sum * s0.len = s0.len * sp.P2.sum := Nat.mul_comm _ _
  have c6 : sp.L2 * sp.L1 = sp.L1 * sp.L2 := Nat.mul_comm _ _
  have c7 : sp.P1.sum * sp.L1 = sp.L1 * sp.P1.sum := Nat.mul_comm _ _
  have c8 : sp.P2.sum * sp.L1 = sp.L1 * sp.P2.sum := Nat.mul_comm _ _
  have c9 : sp.P2.sum * sp.L2 = sp.L2 * sp.P2.sum := Nat.mul_comm _ _
  omega

/-- Exact transmission of any leaf on a pendant segment at `b₁`. -/
theorem transmission_leaf_P1 (sp : ThreeBranchSpec) (D : List Nat)
    (hPerm : List.Perm (sp.L1 :: sp.L2 :: (sp.P0 ++ sp.P1 ++ sp.P2)) D)
    {s0 : Seg sp.graph} (hs0 : s0 ∈ sp.segsP1) :
    transmission sp.graph s0.endVert =
      segConst D + sp.L1 * sp.P0.sum + sp.L2 * sp.P2.sum +
      s0.len * (D.sum - s0.len) := by
  have hT := sp.graph_isTree
  rcases sp.allVerts_nodup_and_mem with ⟨hall_nd, hall_mem⟩
  rcases List.get_of_mem hs0 with ⟨i0, hi0⟩
  let pref1 := sp.segsP1.take i0.val
  let suff1 := sp.segsP1.drop (i0.val + 1)
  let rest1 := pref1 ++ suff1
  have hperm1 : List.Perm sp.segsP1 (s0 :: rest1) := by
    have h1 := List.take_append_drop i0.val sp.segsP1
    have h2 : sp.segsP1.drop i0.val = s0 :: suff1 := by
      rw [List.drop_eq_getElem_cons i0.isLt]
      exact congrArg (· :: suff1) (by simpa [List.get_eq_getElem] using hi0)
    rw [h2] at h1; rw [← h1]; exact List.perm_middle
  have hs0_start : s0.startVert = sp.b1 := sp.segsP1_start s0 hs0
  rcases sp.segBr1_ends with ⟨hbr1_s, hbr1_e, hbr1_len⟩
  rcases sp.segBr2_ends with ⟨hbr2_s, hbr2_e, hbr2_len⟩
  -- Permute (b0 :: segBr1.nonStartVerts) to (b1 :: segBr1.reverse.nonStartVerts)
  have hperm_br1 : List.Perm (sp.b0 :: sp.segBr1.nonStartVerts) (sp.b1 :: sp.segBr1.reverse.nonStartVerts) := by
    have h1 : sp.b0 :: sp.segBr1.nonStartVerts = sp.segBr1.verts := by
      rw [sp.segBr1.verts_eq_cons_nonStartVerts, hbr1_s]
    have h2 : sp.b1 :: sp.segBr1.reverse.nonStartVerts = sp.segBr1.reverse.verts := by
      rw [sp.segBr1.reverse.verts_eq_cons_nonStartVerts]; simp [Seg.reverse, hbr1_e]
    rw [h1, h2, sp.segBr1.reverse_verts]
    exact (List.reverse_perm _).symm
  let L_all := s0.verts ++ sp.segBr1.reverse.nonStartVerts ++ sp.segBr2.nonStartVerts ++
    rest1.flatMap Seg.nonStartVerts ++ sp.segsP0.flatMap Seg.nonStartVerts ++ sp.segsP2.flatMap Seg.nonStartVerts
  have hperm_v : List.Perm (sp.b0 :: (sp.segBr1 :: sp.segBr2 :: (sp.segsP0 ++ sp.segsP1 ++ sp.segsP2)).flatMap Seg.nonStartVerts) L_all := by
    have h1 : sp.b0 :: (sp.segBr1 :: sp.segBr2 :: (sp.segsP0 ++ sp.segsP1 ++ sp.segsP2)).flatMap Seg.nonStartVerts =
        (sp.b0 :: sp.segBr1.nonStartVerts) ++
        (sp.segBr2.nonStartVerts ++ sp.segsP0.flatMap Seg.nonStartVerts ++
         sp.segsP1.flatMap Seg.nonStartVerts ++ sp.segsP2.flatMap Seg.nonStartVerts) := by
      simp [List.flatMap_cons, List.flatMap_append, List.cons_append, List.append_assoc]
    rw [h1]
    have h2 : List.Perm (sp.segsP1.flatMap Seg.nonStartVerts) (s0.nonStartVerts ++ rest1.flatMap Seg.nonStartVerts) := by
      simpa [List.flatMap_cons] using perm_flatMap hperm1 Seg.nonStartVerts
    have h3 : List.Perm ((sp.b0 :: sp.segBr1.nonStartVerts) ++
        (sp.segBr2.nonStartVerts ++ sp.segsP0.flatMap Seg.nonStartVerts ++
         sp.segsP1.flatMap Seg.nonStartVerts ++ sp.segsP2.flatMap Seg.nonStartVerts))
        ((sp.b1 :: sp.segBr1.reverse.nonStartVerts) ++
        (sp.segBr2.nonStartVerts ++ sp.segsP0.flatMap Seg.nonStartVerts ++
         (s0.nonStartVerts ++ rest1.flatMap Seg.nonStartVerts) ++ sp.segsP2.flatMap Seg.nonStartVerts)) :=
      hperm_br1.append (((h2.append_left _).append_right _))
    apply h3.trans
    have h4 : (sp.b1 :: sp.segBr1.reverse.nonStartVerts) ++
        (sp.segBr2.nonStartVerts ++ sp.segsP0.flatMap Seg.nonStartVerts ++
         (s0.nonStartVerts ++ rest1.flatMap Seg.nonStartVerts) ++ sp.segsP2.flatMap Seg.nonStartVerts) =
        sp.b1 :: (sp.segBr1.reverse.nonStartVerts ++ sp.segBr2.nonStartVerts ++
          sp.segsP0.flatMap Seg.nonStartVerts ++ s0.nonStartVerts ++
          rest1.flatMap Seg.nonStartVerts ++ sp.segsP2.flatMap Seg.nonStartVerts) := by
      simp [List.cons_append, List.append_assoc]
    rw [h4]
    have hL_eq : L_all = sp.b1 :: (s0.nonStartVerts ++ sp.segBr1.reverse.nonStartVerts ++
        sp.segBr2.nonStartVerts ++ rest1.flatMap Seg.nonStartVerts ++
        sp.segsP0.flatMap Seg.nonStartVerts ++ sp.segsP2.flatMap Seg.nonStartVerts) := by
      simp [L_all, s0.verts_eq_cons_nonStartVerts, hs0_start, List.cons_append, List.append_assoc]
    rw [hL_eq]
    apply List.Perm.cons sp.b1
    -- Rearrange the 6 appended blocks
    have pA : List.Perm
        ((sp.segBr1.reverse.nonStartVerts ++ sp.segBr2.nonStartVerts ++ sp.segsP0.flatMap Seg.nonStartVerts) ++ s0.nonStartVerts)
        (s0.nonStartVerts ++ (sp.segBr1.reverse.nonStartVerts ++ sp.segBr2.nonStartVerts ++ sp.segsP0.flatMap Seg.nonStartVerts)) :=
      List.perm_append_comm
    have pB : List.Perm
        (s0.nonStartVerts ++ sp.segBr1.reverse.nonStartVerts ++ sp.segBr2.nonStartVerts ++
          sp.segsP0.flatMap Seg.nonStartVerts ++ rest1.flatMap Seg.nonStartVerts)
        (s0.nonStartVerts ++ sp.segBr1.reverse.nonStartVerts ++ sp.segBr2.nonStartVerts ++
          rest1.flatMap Seg.nonStartVerts ++ sp.segsP0.flatMap Seg.nonStartVerts) := by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := sp.segsP0.flatMap Seg.nonStartVerts) (l₂ := rest1.flatMap Seg.nonStartVerts)).append_left
          (s0.nonStartVerts ++ sp.segBr1.reverse.nonStartVerts ++ sp.segBr2.nonStartVerts)
    exact (((pA.append_right _).trans (by simpa [List.append_assoc] using pB)).append_right _)
  have hL_nd : L_all.Nodup := hperm_v.nodup_iff.mp hall_nd
  have hL_mem : ∀ x, x ∈ L_all := fun x => hperm_v.mem_iff.mp (hall_mem x)
  let u0 := s0.endVert
  have htr : transmission sp.graph u0 = (L_all.map (graphDist sp.graph u0)).sum :=
    sum_map_eq_of_perm_finRange L_all (graphDist sp.graph u0) hL_nd hL_mem
  simp only [L_all, List.map_append, List.sum_append, sum_map_flatMap] at htr
  have hnd_5 := List.nodup_append.mp hL_nd
  have hnd_4 := List.nodup_append.mp hnd_5.1
  have hnd_3 := List.nodup_append.mp hnd_4.1
  have hnd_2 := List.nodup_append.mp hnd_3.1
  have hnd_1 := List.nodup_append.mp hnd_2.1
  -- Walk p_b1 : u0 → b1
  let p_b1 : Walk sp.graph u0 sp.b1 := s0.walk.reverse.castEnd hs0_start
  have hp1_nd : p_b1.verts.Nodup := by rw [Walk.castEnd_verts]; exact Walk.reverse_nodup _ s0.nodup
  have hp1_len : p_b1.len = s0.len := (Walk.castEnd_len _ _).trans s0.reverse_len
  have hp1_sub : ∀ z ∈ p_b1.verts, z ∈ s0.verts := by
    intro z hz; rw [Walk.castEnd_verts, Walk.reverse_verts, List.mem_reverse] at hz; exact hz
  -- Walk p_b0 : u0 → b0 via segBr1.reverse
  have hbr1r_s : sp.segBr1.reverse.startVert = sp.b1 := hbr1_e
  have hbr1r_e : sp.segBr1.reverse.endVert = sp.b0 := hbr1_s
  let p_b0 : Walk sp.graph u0 sp.b0 := p_b1.append (sp.segBr1.reverse.walk.castBoth hbr1r_s hbr1r_e)
  have hp0_nd : p_b0.verts.Nodup := by
    apply Walk.append_nodup p_b1 _ hp1_nd (by rw [Walk.castBoth_verts]; exact sp.segBr1.reverse.nodup)
    intro z hz1 hz2
    rw [Walk.castBoth_verts] at hz2
    by_cases hzb : z = sp.b1
    · exact hzb
    · exfalso
      change z ∈ sp.segBr1.reverse.verts at hz2
      rw [sp.segBr1.reverse.verts_eq_cons_nonStartVerts, hbr1r_s] at hz2
      exact hnd_1.2.2 z (hp1_sub z hz1) z ((List.mem_cons.mp hz2).resolve_left hzb) rfl
  have hp0_len : p_b0.len = s0.len + sp.L1 := by
    rw [Walk.append_len, hp1_len, walk_castBoth_len]
    change s0.len + sp.segBr1.reverse.len = s0.len + sp.L1
    rw [sp.segBr1.reverse_len, hbr1_len]
  have hp0_sub : ∀ z ∈ p_b0.verts, z ∈ s0.verts ++ sp.segBr1.reverse.nonStartVerts := by
    intro z hz
    rw [Walk.append_verts_eq, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact List.mem_append_left _ (hp1_sub z ((List.dropLast_sublist _).subset h1))
    · rw [Walk.castBoth_verts] at h2
      change z ∈ sp.segBr1.reverse.verts at h2
      rw [sp.segBr1.reverse.verts_eq_cons_nonStartVerts, hbr1r_s] at h2
      rcases List.mem_cons.mp h2 with rfl | hns
      · exact List.mem_append_left _ (hs0_start ▸ s0.walk.start_mem_verts)
      · exact List.mem_append_right _ hns
  -- Walk p_b2 : u0 → b2 via segBr2
  let p_b2 : Walk sp.graph u0 sp.b2 := p_b1.append (sp.segBr2.walk.castBoth hbr2_s hbr2_e)
  have hp2_nd : p_b2.verts.Nodup := by
    apply Walk.append_nodup p_b1 _ hp1_nd (by rw [Walk.castBoth_verts]; exact sp.segBr2.nodup)
    intro z hz1 hz2
    rw [Walk.castBoth_verts] at hz2
    by_cases hzb : z = sp.b1
    · exact hzb
    · exfalso
      change z ∈ sp.segBr2.verts at hz2
      rw [sp.segBr2.verts_eq_cons_nonStartVerts, hbr2_s] at hz2
      exact hnd_2.2.2 z (List.mem_append_left _ (hp1_sub z hz1)) z ((List.mem_cons.mp hz2).resolve_left hzb) rfl
  have hp2_len : p_b2.len = s0.len + sp.L2 := by
    rw [Walk.append_len, hp1_len, walk_castBoth_len]
    exact congrArg (s0.len + ·) hbr2_len
  have hp2_sub : ∀ z ∈ p_b2.verts, z ∈ s0.verts ++ sp.segBr1.reverse.nonStartVerts ++ sp.segBr2.nonStartVerts := by
    intro z hz
    rw [Walk.append_verts_eq, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact List.mem_append_left _ (List.mem_append_left _ (hp1_sub z ((List.dropLast_sublist _).subset h1)))
    · rw [Walk.castBoth_verts] at h2
      change z ∈ sp.segBr2.verts at h2
      rw [sp.segBr2.verts_eq_cons_nonStartVerts, hbr2_s] at h2
      rcases List.mem_cons.mp h2 with rfl | hns
      · exact List.mem_append_left _ (List.mem_append_left _ (hs0_start ▸ s0.walk.start_mem_verts))
      · exact List.mem_append_right _ hns
  -- Sums
  have hsum_s0 : (s0.verts.map (graphDist sp.graph u0)).sum = tri s0.len :=
    Walk.sum_verts_from_end s0.walk hT s0.nodup
  have hsum_br1 : (sp.segBr1.reverse.nonStartVerts.map (graphDist sp.graph u0)).sum = sp.L1 * s0.len + tri sp.L1 := by
    have := sum_seg_tail_from_prefix hT p_b1 hp1_nd sp.segBr1.reverse hbr1r_s s0.verts hp1_sub
      (fun z h1 h2 => hnd_1.2.2 z h1 z h2 rfl)
    rwa [hp1_len, sp.segBr1.reverse_len, hbr1_len] at this
  have hsum_br2 : (sp.segBr2.nonStartVerts.map (graphDist sp.graph u0)).sum = sp.L2 * s0.len + tri sp.L2 := by
    have := sum_seg_tail_from_prefix hT p_b1 hp1_nd sp.segBr2 hbr2_s s0.verts hp1_sub
      (fun z h1 h2 => hnd_2.2.2 z (List.mem_append_left _ h1) z h2 rfl)
    rwa [hp1_len, hbr2_len] at this
  have hsum_rest1 : (rest1.map (fun s => (s.nonStartVerts.map (graphDist sp.graph u0)).sum)).sum =
      (rest1.map Seg.len).sum * s0.len + (rest1.map (fun s => tri s.len)).sum := by
    have heach : rest1.map (fun s => (s.nonStartVerts.map (graphDist sp.graph u0)).sum) =
        rest1.map (fun s => s.len * s0.len + tri s.len) := by
      apply List.map_congr_left
      intro s hs
      have hstart := sp.segsP1_start s (hperm1.mem_iff.mpr (List.mem_cons_of_mem _ hs))
      have := sum_seg_tail_from_prefix hT p_b1 hp1_nd s hstart s0.verts hp1_sub
        (fun z h1 h2 => hnd_3.2.2 z (List.mem_append_left _ (List.mem_append_left _ h1)) z
          (List.mem_flatMap.mpr ⟨s, hs, h2⟩) rfl)
      rwa [hp1_len] at this
    rw [heach, sum_map_add, sum_map_mul_right]
  have hsum_P0 : (sp.segsP0.map (fun s => (s.nonStartVerts.map (graphDist sp.graph u0)).sum)).sum =
      (sp.segsP0.map Seg.len).sum * (s0.len + sp.L1) + (sp.segsP0.map (fun s => tri s.len)).sum := by
    have heach : sp.segsP0.map (fun s => (s.nonStartVerts.map (graphDist sp.graph u0)).sum) =
        sp.segsP0.map (fun s => s.len * (s0.len + sp.L1) + tri s.len) := by
      apply List.map_congr_left
      intro s hs
      have := sum_seg_tail_from_prefix hT p_b0 hp0_nd s (sp.segsP0_start s hs)
        (s0.verts ++ sp.segBr1.reverse.nonStartVerts) hp0_sub
        (fun z h1 h2 => hnd_4.2.2 z (List.mem_append_left _ (List.mem_append_left _ h1)) z
          (List.mem_flatMap.mpr ⟨s, hs, h2⟩) rfl)
      rwa [hp0_len] at this
    rw [heach, sum_map_add, sum_map_mul_right]
  have hsum_P2 : (sp.segsP2.map (fun s => (s.nonStartVerts.map (graphDist sp.graph u0)).sum)).sum =
      (sp.segsP2.map Seg.len).sum * (s0.len + sp.L2) + (sp.segsP2.map (fun s => tri s.len)).sum := by
    have heach : sp.segsP2.map (fun s => (s.nonStartVerts.map (graphDist sp.graph u0)).sum) =
        sp.segsP2.map (fun s => s.len * (s0.len + sp.L2) + tri s.len) := by
      apply List.map_congr_left
      intro s hs
      have := sum_seg_tail_from_prefix hT p_b2 hp2_nd s (sp.segsP2_start s hs)
        (s0.verts ++ sp.segBr1.reverse.nonStartVerts ++ sp.segBr2.nonStartVerts) hp2_sub
        (fun z h1 h2 => hnd_5.2.2 z (List.mem_append_left _ (List.mem_append_left _ h1)) z
          (List.mem_flatMap.mpr ⟨s, hs, h2⟩) rfl)
      rwa [hp2_len] at this
    rw [heach, sum_map_add, sum_map_mul_right]
  rw [hsum_s0, hsum_br1, hsum_br2, hsum_rest1, hsum_P0, hsum_P2] at htr
  have hP1_perm : List.Perm sp.P1 (s0.len :: rest1.map Seg.len) := by
    rw [← sp.segsP1_map_len]; exact hperm1.map Seg.len
  have hP1_sum : sp.P1.sum = s0.len + (rest1.map Seg.len).sum := by
    simpa using perm_sum_eq hP1_perm
  have hD_sum : D.sum = sp.L1 + sp.L2 + sp.P0.sum + sp.P1.sum + sp.P2.sum := by
    have := perm_sum_eq hPerm
    simp only [List.sum_cons, List.sum_append] at this
    omega
  have hD_const : segConst D =
      tri sp.L1 + tri sp.L2 + tri s0.len +
      (rest1.map (fun s => tri s.len)).sum +
      (sp.segsP0.map (fun s => tri s.len)).sum +
      (sp.segsP2.map (fun s => tri s.len)).sum := by
    have h1 := segConst_perm hPerm.symm
    have h2 := segConst_perm hP1_perm
    have h3 : segConst sp.P0 = (sp.segsP0.map (fun s => tri s.len)).sum := by
      rw [← sp.segsP0_map_len]; simp [segConst, List.map_map, Function.comp_def]
    have h4 : segConst sp.P2 = (sp.segsP2.map (fun s => tri s.len)).sum := by
      rw [← sp.segsP2_map_len]; simp [segConst, List.map_map, Function.comp_def]
    simp only [segConst, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
               List.map_map, Function.comp_def] at h1 h2 h3 h4 ⊢
    omega
  rw [sp.segsP0_map_len, sp.segsP2_map_len] at htr
  have hsub : D.sum - s0.len = sp.L1 + sp.L2 + sp.P0.sum + (rest1.map Seg.len).sum + sp.P2.sum := by omega
  rw [htr, hD_const, hsub]
  simp only [Nat.mul_add]
  have c1 : sp.L1 * s0.len = s0.len * sp.L1 := Nat.mul_comm _ _
  have c2 : sp.L2 * s0.len = s0.len * sp.L2 := Nat.mul_comm _ _
  have c3 : (rest1.map Seg.len).sum * s0.len = s0.len * (rest1.map Seg.len).sum := Nat.mul_comm _ _
  have c4 : sp.P0.sum * s0.len = s0.len * sp.P0.sum := Nat.mul_comm _ _
  have c5 : sp.P2.sum * s0.len = s0.len * sp.P2.sum := Nat.mul_comm _ _
  have c6 : sp.P0.sum * sp.L1 = sp.L1 * sp.P0.sum := Nat.mul_comm _ _
  have c7 : sp.P2.sum * sp.L2 = sp.L2 * sp.P2.sum := Nat.mul_comm _ _
  omega

/-- Exact transmission of any leaf on a pendant segment at `b₂`. -/
theorem transmission_leaf_P2 (sp : ThreeBranchSpec) (D : List Nat)
    (hPerm : List.Perm (sp.L1 :: sp.L2 :: (sp.P0 ++ sp.P1 ++ sp.P2)) D)
    {s0 : Seg sp.graph} (hs0 : s0 ∈ sp.segsP2) :
    transmission sp.graph s0.endVert =
      segConst D + sp.L2 * (sp.L1 + sp.P1.sum + sp.P0.sum) + sp.L1 * sp.P0.sum +
      s0.len * (D.sum - s0.len) := by
  have hT := sp.graph_isTree
  rcases sp.allVerts_nodup_and_mem with ⟨hall_nd, hall_mem⟩
  rcases List.get_of_mem hs0 with ⟨i0, hi0⟩
  let pref2 := sp.segsP2.take i0.val
  let suff2 := sp.segsP2.drop (i0.val + 1)
  let rest2 := pref2 ++ suff2
  have hperm2 : List.Perm sp.segsP2 (s0 :: rest2) := by
    have h1 := List.take_append_drop i0.val sp.segsP2
    have h2 : sp.segsP2.drop i0.val = s0 :: suff2 := by
      rw [List.drop_eq_getElem_cons i0.isLt]
      exact congrArg (· :: suff2) (by simpa [List.get_eq_getElem] using hi0)
    rw [h2] at h1; rw [← h1]; exact List.perm_middle
  have hs0_start : s0.startVert = sp.b2 := sp.segsP2_start s0 hs0
  rcases sp.segBr1_ends with ⟨hbr1_s, hbr1_e, hbr1_len⟩
  rcases sp.segBr2_ends with ⟨hbr2_s, hbr2_e, hbr2_len⟩
  have hperm_br1 : List.Perm (sp.b0 :: sp.segBr1.nonStartVerts) (sp.b1 :: sp.segBr1.reverse.nonStartVerts) := by
    have h1 : sp.b0 :: sp.segBr1.nonStartVerts = sp.segBr1.verts := by
      rw [sp.segBr1.verts_eq_cons_nonStartVerts, hbr1_s]
    have h2 : sp.b1 :: sp.segBr1.reverse.nonStartVerts = sp.segBr1.reverse.verts := by
      rw [sp.segBr1.reverse.verts_eq_cons_nonStartVerts]; simp [Seg.reverse, hbr1_e]
    rw [h1, h2, sp.segBr1.reverse_verts]
    exact (List.reverse_perm _).symm
  have hperm_br2 : List.Perm (sp.b1 :: sp.segBr2.nonStartVerts) (sp.b2 :: sp.segBr2.reverse.nonStartVerts) := by
    have h1 : sp.b1 :: sp.segBr2.nonStartVerts = sp.segBr2.verts := by
      rw [sp.segBr2.verts_eq_cons_nonStartVerts, hbr2_s]
    have h2 : sp.b2 :: sp.segBr2.reverse.nonStartVerts = sp.segBr2.reverse.verts := by
      rw [sp.segBr2.reverse.verts_eq_cons_nonStartVerts]; simp [Seg.reverse, hbr2_e]
    rw [h1, h2, sp.segBr2.reverse_verts]
    exact (List.reverse_perm _).symm
  -- Combined permutation: (b0 :: br1.ns ++ br2.ns) ~ (b2 :: br2.rev.ns ++ br1.rev.ns)
  have hperm_spine : List.Perm (sp.b0 :: (sp.segBr1.nonStartVerts ++ sp.segBr2.nonStartVerts))
      (sp.b2 :: (sp.segBr2.reverse.nonStartVerts ++ sp.segBr1.reverse.nonStartVerts)) := by
    have p1 : List.Perm ((sp.b0 :: sp.segBr1.nonStartVerts) ++ sp.segBr2.nonStartVerts)
        ((sp.b1 :: sp.segBr1.reverse.nonStartVerts) ++ sp.segBr2.nonStartVerts) :=
      hperm_br1.append_right _
    have p2 : List.Perm (sp.b1 :: (sp.segBr1.reverse.nonStartVerts ++ sp.segBr2.nonStartVerts))
        (sp.b1 :: (sp.segBr2.nonStartVerts ++ sp.segBr1.reverse.nonStartVerts)) :=
      List.perm_append_comm.cons sp.b1
    have p3 : List.Perm ((sp.b1 :: sp.segBr2.nonStartVerts) ++ sp.segBr1.reverse.nonStartVerts)
        ((sp.b2 :: sp.segBr2.reverse.nonStartVerts) ++ sp.segBr1.reverse.nonStartVerts) :=
      hperm_br2.append_right _
    simpa [List.cons_append] using (p1.trans (by simpa [List.cons_append] using p2)).trans p3
  let L_all := s0.verts ++ sp.segBr2.reverse.nonStartVerts ++ sp.segBr1.reverse.nonStartVerts ++
    rest2.flatMap Seg.nonStartVerts ++ sp.segsP1.flatMap Seg.nonStartVerts ++ sp.segsP0.flatMap Seg.nonStartVerts
  have hperm_v : List.Perm (sp.b0 :: (sp.segBr1 :: sp.segBr2 :: (sp.segsP0 ++ sp.segsP1 ++ sp.segsP2)).flatMap Seg.nonStartVerts) L_all := by
    have h1 : sp.b0 :: (sp.segBr1 :: sp.segBr2 :: (sp.segsP0 ++ sp.segsP1 ++ sp.segsP2)).flatMap Seg.nonStartVerts =
        (sp.b0 :: (sp.segBr1.nonStartVerts ++ sp.segBr2.nonStartVerts)) ++
        (sp.segsP0.flatMap Seg.nonStartVerts ++ sp.segsP1.flatMap Seg.nonStartVerts ++
         sp.segsP2.flatMap Seg.nonStartVerts) := by
      simp [List.flatMap_cons, List.flatMap_append, List.cons_append, List.append_assoc]
    rw [h1]
    have h2 : List.Perm (sp.segsP2.flatMap Seg.nonStartVerts) (s0.nonStartVerts ++ rest2.flatMap Seg.nonStartVerts) := by
      simpa [List.flatMap_cons] using perm_flatMap hperm2 Seg.nonStartVerts
    have h3 := hperm_spine.append (h2.append_left (sp.segsP0.flatMap Seg.nonStartVerts ++ sp.segsP1.flatMap Seg.nonStartVerts))
    apply h3.trans
    have h4 : (sp.b2 :: (sp.segBr2.reverse.nonStartVerts ++ sp.segBr1.reverse.nonStartVerts)) ++
        (sp.segsP0.flatMap Seg.nonStartVerts ++ sp.segsP1.flatMap Seg.nonStartVerts ++
         (s0.nonStartVerts ++ rest2.flatMap Seg.nonStartVerts)) =
        sp.b2 :: ((sp.segBr2.reverse.nonStartVerts ++ sp.segBr1.reverse.nonStartVerts) ++
          (sp.segsP0.flatMap Seg.nonStartVerts ++ sp.segsP1.flatMap Seg.nonStartVerts) ++
          s0.nonStartVerts ++ rest2.flatMap Seg.nonStartVerts) := by
      simp [List.cons_append, List.append_assoc]
    rw [h4]
    have hL_eq : L_all = sp.b2 :: (s0.nonStartVerts ++
        (sp.segBr2.reverse.nonStartVerts ++ sp.segBr1.reverse.nonStartVerts) ++
        rest2.flatMap Seg.nonStartVerts ++
        (sp.segsP1.flatMap Seg.nonStartVerts ++ sp.segsP0.flatMap Seg.nonStartVerts)) := by
      simp [L_all, s0.verts_eq_cons_nonStartVerts, hs0_start, List.cons_append, List.append_assoc]
    rw [hL_eq]
    apply List.Perm.cons sp.b2
    have pA : List.Perm
        (((sp.segBr2.reverse.nonStartVerts ++ sp.segBr1.reverse.nonStartVerts) ++
          (sp.segsP0.flatMap Seg.nonStartVerts ++ sp.segsP1.flatMap Seg.nonStartVerts)) ++ s0.nonStartVerts)
        (s0.nonStartVerts ++
         ((sp.segBr2.reverse.nonStartVerts ++ sp.segBr1.reverse.nonStartVerts) ++
          (sp.segsP0.flatMap Seg.nonStartVerts ++ sp.segsP1.flatMap Seg.nonStartVerts))) :=
      List.perm_append_comm
    have pB : List.Perm
        ((sp.segsP0.flatMap Seg.nonStartVerts ++ sp.segsP1.flatMap Seg.nonStartVerts) ++ rest2.flatMap Seg.nonStartVerts)
        (rest2.flatMap Seg.nonStartVerts ++ (sp.segsP1.flatMap Seg.nonStartVerts ++ sp.segsP0.flatMap Seg.nonStartVerts)) :=
      List.perm_append_comm.trans (List.perm_append_comm.append_left _)
    exact (pA.append_right _).trans (by
      simpa [List.append_assoc] using pB.append_left (s0.nonStartVerts ++ (sp.segBr2.reverse.nonStartVerts ++ sp.segBr1.reverse.nonStartVerts)))
  have hL_nd : L_all.Nodup := hperm_v.nodup_iff.mp hall_nd
  have hL_mem : ∀ x, x ∈ L_all := fun x => hperm_v.mem_iff.mp (hall_mem x)
  let u0 := s0.endVert
  have htr : transmission sp.graph u0 = (L_all.map (graphDist sp.graph u0)).sum :=
    sum_map_eq_of_perm_finRange L_all (graphDist sp.graph u0) hL_nd hL_mem
  simp only [L_all, List.map_append, List.sum_append, sum_map_flatMap] at htr
  have hnd_5 := List.nodup_append.mp hL_nd
  have hnd_4 := List.nodup_append.mp hnd_5.1
  have hnd_3 := List.nodup_append.mp hnd_4.1
  have hnd_2 := List.nodup_append.mp hnd_3.1
  have hnd_1 := List.nodup_append.mp hnd_2.1
  -- Walk p_b2 : u0 → b2
  let p_b2 : Walk sp.graph u0 sp.b2 := s0.walk.reverse.castEnd hs0_start
  have hp2_nd : p_b2.verts.Nodup := by rw [Walk.castEnd_verts]; exact Walk.reverse_nodup _ s0.nodup
  have hp2_len : p_b2.len = s0.len := (Walk.castEnd_len _ _).trans s0.reverse_len
  have hp2_sub : ∀ z ∈ p_b2.verts, z ∈ s0.verts := by
    intro z hz; rw [Walk.castEnd_verts, Walk.reverse_verts, List.mem_reverse] at hz; exact hz
  -- Walk p_b1 : u0 → b1 via segBr2.reverse
  have hbr2r_s : sp.segBr2.reverse.startVert = sp.b2 := hbr2_e
  have hbr2r_e : sp.segBr2.reverse.endVert = sp.b1 := hbr2_s
  let p_b1 : Walk sp.graph u0 sp.b1 := p_b2.append (sp.segBr2.reverse.walk.castBoth hbr2r_s hbr2r_e)
  have hp1_nd : p_b1.verts.Nodup := by
    apply Walk.append_nodup p_b2 _ hp2_nd (by rw [Walk.castBoth_verts]; exact sp.segBr2.reverse.nodup)
    intro z hz1 hz2
    rw [Walk.castBoth_verts] at hz2
    by_cases hzb : z = sp.b2
    · exact hzb
    · exfalso
      change z ∈ sp.segBr2.reverse.verts at hz2
      rw [sp.segBr2.reverse.verts_eq_cons_nonStartVerts, hbr2r_s] at hz2
      exact hnd_1.2.2 z (hp2_sub z hz1) z ((List.mem_cons.mp hz2).resolve_left hzb) rfl
  have hp1_len : p_b1.len = s0.len + sp.L2 := by
    rw [Walk.append_len, hp2_len, walk_castBoth_len]
    change s0.len + sp.segBr2.reverse.len = s0.len + sp.L2
    rw [sp.segBr2.reverse_len, hbr2_len]
  have hp1_sub : ∀ z ∈ p_b1.verts, z ∈ s0.verts ++ sp.segBr2.reverse.nonStartVerts := by
    intro z hz
    rw [Walk.append_verts_eq, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact List.mem_append_left _ (hp2_sub z ((List.dropLast_sublist _).subset h1))
    · rw [Walk.castBoth_verts] at h2
      change z ∈ sp.segBr2.reverse.verts at h2
      rw [sp.segBr2.reverse.verts_eq_cons_nonStartVerts, hbr2r_s] at h2
      rcases List.mem_cons.mp h2 with rfl | hns
      · exact List.mem_append_left _ (hs0_start ▸ s0.walk.start_mem_verts)
      · exact List.mem_append_right _ hns
  -- Walk p_b0 : u0 → b0 via segBr1.reverse
  have hbr1r_s : sp.segBr1.reverse.startVert = sp.b1 := hbr1_e
  have hbr1r_e : sp.segBr1.reverse.endVert = sp.b0 := hbr1_s
  let p_b0 : Walk sp.graph u0 sp.b0 := p_b1.append (sp.segBr1.reverse.walk.castBoth hbr1r_s hbr1r_e)
  have hp0_nd : p_b0.verts.Nodup := by
    apply Walk.append_nodup p_b1 _ hp1_nd (by rw [Walk.castBoth_verts]; exact sp.segBr1.reverse.nodup)
    intro z hz1 hz2
    rw [Walk.castBoth_verts] at hz2
    by_cases hzb : z = sp.b1
    · exact hzb
    · exfalso
      change z ∈ sp.segBr1.reverse.verts at hz2
      rw [sp.segBr1.reverse.verts_eq_cons_nonStartVerts, hbr1r_s] at hz2
      exact hnd_2.2.2 z (hp1_sub z hz1) z ((List.mem_cons.mp hz2).resolve_left hzb) rfl
  have hp0_len : p_b0.len = s0.len + sp.L2 + sp.L1 := by
    rw [Walk.append_len, hp1_len, walk_castBoth_len]
    change s0.len + sp.L2 + sp.segBr1.reverse.len = s0.len + sp.L2 + sp.L1
    rw [sp.segBr1.reverse_len, hbr1_len]
  have hp0_sub : ∀ z ∈ p_b0.verts, z ∈ s0.verts ++ sp.segBr2.reverse.nonStartVerts ++ sp.segBr1.reverse.nonStartVerts := by
    intro z hz
    rw [Walk.append_verts_eq, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact List.mem_append_left _ (hp1_sub z ((List.dropLast_sublist _).subset h1))
    · rw [Walk.castBoth_verts] at h2
      change z ∈ sp.segBr1.reverse.verts at h2
      rw [sp.segBr1.reverse.verts_eq_cons_nonStartVerts, hbr1r_s] at h2
      rcases List.mem_cons.mp h2 with rfl | hns
      · exact List.mem_append_left _ (List.mem_append_right _ (hbr2r_e ▸ sp.segBr2.reverse.end_mem_nonStartVerts))
      · exact List.mem_append_right _ hns
  -- Sums
  have hsum_s0 : (s0.verts.map (graphDist sp.graph u0)).sum = tri s0.len :=
    Walk.sum_verts_from_end s0.walk hT s0.nodup
  have hsum_br2 : (sp.segBr2.reverse.nonStartVerts.map (graphDist sp.graph u0)).sum = sp.L2 * s0.len + tri sp.L2 := by
    have := sum_seg_tail_from_prefix hT p_b2 hp2_nd sp.segBr2.reverse hbr2r_s s0.verts hp2_sub
      (fun z h1 h2 => hnd_1.2.2 z h1 z h2 rfl)
    rwa [hp2_len, sp.segBr2.reverse_len, hbr2_len] at this
  have hsum_br1 : (sp.segBr1.reverse.nonStartVerts.map (graphDist sp.graph u0)).sum =
      sp.L1 * (s0.len + sp.L2) + tri sp.L1 := by
    have := sum_seg_tail_from_prefix hT p_b1 hp1_nd sp.segBr1.reverse hbr1r_s
      (s0.verts ++ sp.segBr2.reverse.nonStartVerts) hp1_sub
      (fun z h1 h2 => hnd_2.2.2 z h1 z h2 rfl)
    rwa [hp1_len, sp.segBr1.reverse_len, hbr1_len] at this
  have hsum_rest2 : (rest2.map (fun s => (s.nonStartVerts.map (graphDist sp.graph u0)).sum)).sum =
      (rest2.map Seg.len).sum * s0.len + (rest2.map (fun s => tri s.len)).sum := by
    have heach : rest2.map (fun s => (s.nonStartVerts.map (graphDist sp.graph u0)).sum) =
        rest2.map (fun s => s.len * s0.len + tri s.len) := by
      apply List.map_congr_left
      intro s hs
      have hstart := sp.segsP2_start s (hperm2.mem_iff.mpr (List.mem_cons_of_mem _ hs))
      have := sum_seg_tail_from_prefix hT p_b2 hp2_nd s hstart s0.verts hp2_sub
        (fun z h1 h2 => hnd_3.2.2 z (List.mem_append_left _ (List.mem_append_left _ h1)) z
          (List.mem_flatMap.mpr ⟨s, hs, h2⟩) rfl)
      rwa [hp2_len] at this
    rw [heach, sum_map_add, sum_map_mul_right]
  have hsum_P1 : (sp.segsP1.map (fun s => (s.nonStartVerts.map (graphDist sp.graph u0)).sum)).sum =
      (sp.segsP1.map Seg.len).sum * (s0.len + sp.L2) + (sp.segsP1.map (fun s => tri s.len)).sum := by
    have heach : sp.segsP1.map (fun s => (s.nonStartVerts.map (graphDist sp.graph u0)).sum) =
        sp.segsP1.map (fun s => s.len * (s0.len + sp.L2) + tri s.len) := by
      apply List.map_congr_left
      intro s hs
      have := sum_seg_tail_from_prefix hT p_b1 hp1_nd s (sp.segsP1_start s hs)
        (s0.verts ++ sp.segBr2.reverse.nonStartVerts) hp1_sub
        (fun z h1 h2 => hnd_4.2.2 z (List.mem_append_left _ (List.mem_append_left _ h1)) z
          (List.mem_flatMap.mpr ⟨s, hs, h2⟩) rfl)
      rwa [hp1_len] at this
    rw [heach, sum_map_add, sum_map_mul_right]
  have hsum_P0 : (sp.segsP0.map (fun s => (s.nonStartVerts.map (graphDist sp.graph u0)).sum)).sum =
      (sp.segsP0.map Seg.len).sum * (s0.len + sp.L2 + sp.L1) + (sp.segsP0.map (fun s => tri s.len)).sum := by
    have heach : sp.segsP0.map (fun s => (s.nonStartVerts.map (graphDist sp.graph u0)).sum) =
        sp.segsP0.map (fun s => s.len * (s0.len + sp.L2 + sp.L1) + tri s.len) := by
      apply List.map_congr_left
      intro s hs
      have := sum_seg_tail_from_prefix hT p_b0 hp0_nd s (sp.segsP0_start s hs)
        (s0.verts ++ sp.segBr2.reverse.nonStartVerts ++ sp.segBr1.reverse.nonStartVerts) hp0_sub
        (fun z h1 h2 => hnd_5.2.2 z (List.mem_append_left _ (List.mem_append_left _ h1)) z
          (List.mem_flatMap.mpr ⟨s, hs, h2⟩) rfl)
      rwa [hp0_len] at this
    rw [heach, sum_map_add, sum_map_mul_right]
  rw [hsum_s0, hsum_br2, hsum_br1, hsum_rest2, hsum_P1, hsum_P0] at htr
  have hP2_perm : List.Perm sp.P2 (s0.len :: rest2.map Seg.len) := by
    rw [← sp.segsP2_map_len]; exact hperm2.map Seg.len
  have hP2_sum : sp.P2.sum = s0.len + (rest2.map Seg.len).sum := by
    simpa using perm_sum_eq hP2_perm
  have hD_sum : D.sum = sp.L1 + sp.L2 + sp.P0.sum + sp.P1.sum + sp.P2.sum := by
    have := perm_sum_eq hPerm
    simp only [List.sum_cons, List.sum_append] at this
    omega
  have hD_const : segConst D =
      tri sp.L1 + tri sp.L2 + tri s0.len +
      (rest2.map (fun s => tri s.len)).sum +
      (sp.segsP1.map (fun s => tri s.len)).sum +
      (sp.segsP0.map (fun s => tri s.len)).sum := by
    have h1 := segConst_perm hPerm.symm
    have h2 := segConst_perm hP2_perm
    have h3 : segConst sp.P0 = (sp.segsP0.map (fun s => tri s.len)).sum := by
      rw [← sp.segsP0_map_len]; simp [segConst, List.map_map, Function.comp_def]
    have h4 : segConst sp.P1 = (sp.segsP1.map (fun s => tri s.len)).sum := by
      rw [← sp.segsP1_map_len]; simp [segConst, List.map_map, Function.comp_def]
    simp only [segConst, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
               List.map_map, Function.comp_def] at h1 h2 h3 h4 ⊢
    omega
  rw [sp.segsP0_map_len, sp.segsP1_map_len] at htr
  have hsub : D.sum - s0.len = sp.L1 + sp.L2 + sp.P0.sum + sp.P1.sum + (rest2.map Seg.len).sum := by omega
  rw [htr, hD_const, hsub]
  simp only [Nat.mul_add]
  have c1 : sp.L1 * s0.len = s0.len * sp.L1 := Nat.mul_comm _ _
  have c2 : sp.L2 * s0.len = s0.len * sp.L2 := Nat.mul_comm _ _
  have c3 : (rest2.map Seg.len).sum * s0.len = s0.len * (rest2.map Seg.len).sum := Nat.mul_comm _ _
  have c4 : sp.P1.sum * s0.len = s0.len * sp.P1.sum := Nat.mul_comm _ _
  have c5 : sp.P0.sum * s0.len = s0.len * sp.P0.sum := Nat.mul_comm _ _
  have c6 : sp.L1 * sp.L2 = sp.L2 * sp.L1 := Nat.mul_comm _ _
  have c7 : sp.P1.sum * sp.L2 = sp.L2 * sp.P1.sum := Nat.mul_comm _ _
  have c8 : sp.P0.sum * sp.L2 = sp.L2 * sp.P0.sum := Nat.mul_comm _ _
  have c9 : sp.P0.sum * sp.L1 = sp.L1 * sp.P0.sum := Nat.mul_comm _ _
  omega

/-- Upper bound on `maxTransmission` of any 3-branch tree from the 3 leaf-class formulas. -/
theorem maxTransmission_le (sp : ThreeBranchSpec) (D : List Nat)
    (hPerm : List.Perm (sp.L1 :: sp.L2 :: (sp.P0 ++ sp.P1 ++ sp.P2)) D)
    (M : Nat)
    (h0 : ∀ p ∈ sp.P0, segConst D + sp.L1 * (sp.L2 + sp.P1.sum + sp.P2.sum) + sp.L2 * sp.P2.sum + p * (D.sum - p) ≤ M)
    (h1 : ∀ p ∈ sp.P1, segConst D + sp.L1 * sp.P0.sum + sp.L2 * sp.P2.sum + p * (D.sum - p) ≤ M)
    (h2 : ∀ p ∈ sp.P2, segConst D + sp.L2 * (sp.L1 + sp.P1.sum + sp.P0.sum) + sp.L1 * sp.P0.sum + p * (D.sum - p) ≤ M) :
    maxTransmission sp.graph ≤ M := by
  have hord2 : 2 ≤ sp.order := by unfold order; have := sp.hL1; omega
  apply maxTransmission_le_of_leaves sp.graph_isTree hord2 M
  intro v hleaf
  rcases sp.leaf_is_pendant_end v hleaf with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · rw [sp.transmission_leaf_P0 D hPerm hs]
    exact h0 s.len (sp.segsP0_map_len ▸ List.mem_map.mpr ⟨s, hs, rfl⟩)
  · rw [sp.transmission_leaf_P1 D hPerm hs]
    exact h1 s.len (sp.segsP1_map_len ▸ List.mem_map.mpr ⟨s, hs, rfl⟩)
  · rw [sp.transmission_leaf_P2 D hPerm hs]
    exact h2 s.len (sp.segsP2_map_len ▸ List.mem_map.mpr ⟨s, hs, rfl⟩)

/-- Matching lower bound from any pendant length at `b₀`, giving exact `maxTransmission`. -/
theorem maxTransmission_ge_P0 (sp : ThreeBranchSpec) (D : List Nat)
    (hPerm : List.Perm (sp.L1 :: sp.L2 :: (sp.P0 ++ sp.P1 ++ sp.P2)) D)
    {p : Nat} (hp : p ∈ sp.P0) :
    segConst D + sp.L1 * (sp.L2 + sp.P1.sum + sp.P2.sum) + sp.L2 * sp.P2.sum + p * (D.sum - p) ≤
      maxTransmission sp.graph := by
  rw [← sp.segsP0_map_len, List.mem_map] at hp
  rcases hp with ⟨s, hs, rfl⟩
  rw [← sp.transmission_leaf_P0 D hPerm hs]
  exact transmission_le_maxTransmission sp.graph s.endVert

/-- Matching lower bound from any pendant length at `b₂`, giving exact `maxTransmission`. -/
theorem maxTransmission_ge_P2 (sp : ThreeBranchSpec) (D : List Nat)
    (hPerm : List.Perm (sp.L1 :: sp.L2 :: (sp.P0 ++ sp.P1 ++ sp.P2)) D)
    {p : Nat} (hp : p ∈ sp.P2) :
    segConst D + sp.L2 * (sp.L1 + sp.P1.sum + sp.P0.sum) + sp.L1 * sp.P0.sum + p * (D.sum - p) ≤
      maxTransmission sp.graph := by
  rw [← sp.segsP2_map_len, List.mem_map] at hp
  rcases hp with ⟨s, hs, rfl⟩
  rw [← sp.transmission_leaf_P2 D hPerm hs]
  exact transmission_le_maxTransmission sp.graph s.endVert

end ThreeBranchSpec

end Remoteness
