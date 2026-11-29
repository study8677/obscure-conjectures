/-
  Remoteness/Graph.lean

  First-principles graph theory on `Fin n` (zero external dependencies):
  - `SimpleGraph n`, `Walk`, loop-erasure to simple paths
  - `IsConnected`, `IsAcyclic`, `IsTree`
  - Constructive shortest-path distance `graphDist` with full `IsDist` specification
  - Degrees, leaves, branch vertices, vertex transmission, max transmission, and remoteness
  - General tree lemmas: edge-transmission formula (Obs. 1) and `outpost_is_leaf` (Obs. 3)
-/

namespace Remoteness

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

inductive Walk {n : Nat} (G : SimpleGraph n) : Fin n → Fin n → Type where
  | nil (u : Fin n) : Walk G u u
  | cons {u v w : Fin n} (h : G.adj u v = true) (rest : Walk G v w) : Walk G u w

namespace Walk

def len {n : Nat} {G : SimpleGraph n} {u v : Fin n} : Walk G u v → Nat
  | nil _ => 0
  | cons _ rest => rest.len + 1

def verts {n : Nat} {G : SimpleGraph n} {u v : Fin n} : Walk G u v → List (Fin n)
  | nil u => [u]
  | cons (u := u) _ rest => u :: rest.verts

theorem verts_length {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v) :
    w.verts.length = w.len + 1 := by
  induction w with
  | nil _ => rfl
  | cons _ _ ih => simp [verts, len, ih]

theorem start_mem_verts {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v) :
    u ∈ w.verts := by
  cases w <;> simp [verts]

theorem end_mem_verts {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v) :
    v ∈ w.verts := by
  induction w with
  | nil _ => simp [verts]
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

def append {n : Nat} {G : SimpleGraph n} {u v w : Fin n} :
    Walk G u v → Walk G v w → Walk G u w
  | nil _, q => q
  | cons h rest, q => cons h (rest.append q)

theorem append_len {n : Nat} {G : SimpleGraph n} {u v w : Fin n}
    (p : Walk G u v) (q : Walk G v w) :
    (p.append q).len = p.len + q.len := by
  induction p with
  | nil _ => simp [append, len]
  | cons _ _ ih => simp [append, len, ih]; omega

def reverse {n : Nat} {G : SimpleGraph n} {u v : Fin n} : Walk G u v → Walk G v u
  | nil u => nil u
  | @cons _ _ a b _ h rest =>
    rest.reverse.append (cons (G.symm a b ▸ h) (nil a))

theorem reverse_len {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v) :
    w.reverse.len = w.len := by
  induction w with
  | nil _ => rfl
  | cons _ _ ih => simp [reverse, append_len, len, ih]

def dropUntil {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (w : Walk G u v) (x : Fin n) (hx : x ∈ w.verts) : Walk G x v :=
  match w with
  | nil u =>
    have h : u = x := (by simpa [verts] using hx : x = u).symm
    h ▸ nil u
  | @cons _ _ a _ _ h rest =>
    if heq : a = x then
      heq ▸ cons h rest
    else
      have hx' : x ∈ rest.verts := by
        simp [verts] at hx
        exact hx.resolve_left (Ne.symm heq)
      rest.dropUntil x hx'

theorem dropUntil_len_le {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (w : Walk G u v) (x : Fin n) (hx : x ∈ w.verts) :
    (w.dropUntil x hx).len ≤ w.len := by
  induction w with
  | nil u =>
    have h : u = x := (by simpa [verts] using hx : x = u).symm
    subst h
    simp [dropUntil, len]
  | @cons a _ _ h rest ih =>
    simp only [dropUntil]
    split
    · next heq => subst heq; exact Nat.le_refl _
    · next hne =>
      have hx' : x ∈ rest.verts := by
        simp [verts] at hx
        exact hx.resolve_left (Ne.symm hne)
      have := ih hx'
      simp [len]
      omega

theorem dropUntil_nodup {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (w : Walk G u v) (x : Fin n) (hx : x ∈ w.verts) (hnd : w.verts.Nodup) :
    (w.dropUntil x hx).verts.Nodup := by
  induction w with
  | nil u =>
    have h : u = x := (by simpa [verts] using hx : x = u).symm
    subst h
    exact hnd
  | @cons a _ _ h rest ih =>
    simp only [dropUntil]
    split
    · next heq => subst heq; exact hnd
    · next hne =>
      have hx' : x ∈ rest.verts := by
        simp [verts] at hx
        exact hx.resolve_left (Ne.symm hne)
      exact ih hx' (List.nodup_cons.mp hnd).2

def toSimple {n : Nat} {G : SimpleGraph n} {u v : Fin n} :
    Walk G u v → Walk G u v
  | nil u => nil u
  | @cons _ _ a _ _ h rest =>
    let r := rest.toSimple
    if ha : a ∈ r.verts then
      r.dropUntil a ha
    else
      cons h r

theorem toSimple_nodup {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v) :
    w.toSimple.verts.Nodup := by
  induction w with
  | nil u => simp [toSimple, verts]
  | @cons a _ _ h rest ih =>
    simp only [toSimple]
    split
    · next ha => exact dropUntil_nodup _ a ha ih
    · next ha => exact List.nodup_cons.mpr ⟨ha, ih⟩

theorem toSimple_len_le {n : Nat} {G : SimpleGraph n} {u v : Fin n} (w : Walk G u v) :
    w.toSimple.len ≤ w.len := by
  induction w with
  | nil u => simp [toSimple, len]
  | @cons a _ _ h rest ih =>
    simp only [toSimple]
    split
    · next ha =>
      have h1 := dropUntil_len_le rest.toSimple a ha
      simp [len]; omega
    · next ha =>
      simp [len]; omega

end Walk

theorem nodup_fin_length_le {n : Nat} (l : List (Fin n)) (h : l.Nodup) :
    l.length ≤ n := by
  have hsub : ∀ x ∈ l, x ∈ List.finRange n := fun x _ => List.mem_finRange x
  have hlen := List.Nodup.length_le_of_subset h hsub
  simpa [List.length_finRange] using hlen

theorem simple_walk_len_lt {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (w : Walk G u v) (hnd : w.verts.Nodup) :
    w.len < n := by
  have h1 := nodup_fin_length_le w.verts hnd
  rw [w.verts_length] at h1
  omega

def IsConnected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, Nonempty (Walk G u v)

/-- Uniqueness of simple paths between any two vertices (acyclic). -/
def IsAcyclic {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, ∀ p₁ p₂ : Walk G u v,
    p₁.verts.Nodup → p₂.verts.Nodup → p₁.verts = p₂.verts

/-- A finite tree on `Fin n` (connected and acyclic, i.e., unique simple paths).
    Intended for nonempty finite graphs (`n ≥ 1`); `Fin 0` is vacuously connected and acyclic.
    In the disproof theorems, `HasSegmentSequence G D` forces `n = 1 + D.sum ≥ 2`. -/
def IsTree {n : Nat} (G : SimpleGraph n) : Prop :=
  IsConnected G ∧ IsAcyclic G

/-- Exact shortest-path distance specification. -/
def IsDist {n : Nat} (G : SimpleGraph n) (u v : Fin n) (d : Nat) : Prop :=
  (∃ w : Walk G u v, w.len = d) ∧ (∀ w : Walk G u v, d ≤ w.len)

theorem IsDist.unique {n : Nat} {G : SimpleGraph n} {u v : Fin n} {d₁ d₂ : Nat}
    (h₁ : IsDist G u v d₁) (h₂ : IsDist G u v d₂) : d₁ = d₂ := by
  rcases h₁ with ⟨⟨w₁, hw₁⟩, hm₁⟩
  rcases h₂ with ⟨⟨w₂, hw₂⟩, hm₂⟩
  have hle1 : d₁ ≤ d₂ := hw₂ ▸ hm₁ w₂
  have hle2 : d₂ ≤ d₁ := hw₁ ▸ hm₂ w₁
  omega

theorem IsDist.symm {n : Nat} {G : SimpleGraph n} {u v : Fin n} {d : Nat}
    (h : IsDist G u v d) : IsDist G v u d := by
  rcases h with ⟨⟨w, hw⟩, hm⟩
  refine ⟨⟨w.reverse, by rw [w.reverse_len, hw]⟩, ?_⟩
  intro w'
  have := hm w'.reverse
  rwa [w'.reverse_len] at this

theorem IsDist.of_simple_walk_tree {n : Nat} {G : SimpleGraph n}
    (hA : IsAcyclic G) {u v : Fin n} (p : Walk G u v) (hnd : p.verts.Nodup) :
    IsDist G u v p.len := by
  refine ⟨⟨p, rfl⟩, ?_⟩
  intro w
  have heq := hA u v p w.toSimple hnd w.toSimple_nodup
  have hlen : p.len = w.toSimple.len := by
    have := congrArg List.length heq
    rw [p.verts_length, w.toSimple.verts_length] at this
    omega
  rw [hlen]
  exact w.toSimple_len_le

/-- Constructive shortest-path distance via iterative Bellman-Ford relaxation. -/
def distStep {n : Nat} (G : SimpleGraph n) (prev : Fin n → Nat) (v : Fin n) : Nat :=
  (List.finRange n).foldl
    (fun acc w => if G.adj w v then min acc (prev w + 1) else acc)
    (prev v)

def distIter {n : Nat} (G : SimpleGraph n) (u : Fin n) : Nat → Fin n → Nat
  | 0, v => if v = u then 0 else n
  | k + 1, v => distStep G (distIter G u k) v

def graphDist {n : Nat} (G : SimpleGraph n) (u v : Fin n) : Nat :=
  distIter G u n v

private theorem foldl_min_le_init {α : Type} (l : List α) (f : α → Nat → Nat)
    (hf : ∀ a acc, f a acc ≤ acc) (init : Nat) :
    l.foldl (fun acc a => f a acc) init ≤ init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.le_trans (ih (f x init)) (hf x init)

private theorem step_fn_le {n : Nat} (G : SimpleGraph n) (prev : Fin n → Nat)
    (v : Fin n) (y : Fin n) (acc : Nat) :
    (if G.adj y v then min acc (prev y + 1) else acc) ≤ acc := by
  split
  · exact Nat.min_le_left _ _
  · exact Nat.le_refl _

private theorem foldl_step_le_elem {n : Nat} (G : SimpleGraph n) (prev : Fin n → Nat)
    (v : Fin n) (l : List (Fin n)) (init : Nat)
    {w : Fin n} (hw : w ∈ l) (hadj : G.adj w v = true) :
    l.foldl (fun acc x => if G.adj x v then min acc (prev x + 1) else acc) init ≤ prev w + 1 := by
  induction l generalizing init with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hw with rfl | hmem
    · simp only [hadj, ↓reduceIte]
      have h1 : xs.foldl (fun acc y => if G.adj y v then min acc (prev y + 1) else acc)
          (min init (prev w + 1)) ≤ min init (prev w + 1) :=
        foldl_min_le_init xs
          (fun y acc => if G.adj y v then min acc (prev y + 1) else acc)
          (step_fn_le G prev v)
          _
      exact Nat.le_trans h1 (Nat.min_le_right _ _)
    · exact ih _ hmem

private theorem foldl_step_witness {n : Nat} (G : SimpleGraph n) (prev : Fin n → Nat)
    (v : Fin n) (l : List (Fin n)) (init : Nat) :
    let res := l.foldl (fun acc x => if G.adj x v then min acc (prev x + 1) else acc) init
    res = init ∨ ∃ w ∈ l, G.adj w v = true ∧ res = prev w + 1 := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (if G.adj x v then min init (prev x + 1) else init) with h | ⟨w, hw, hadj, heq⟩
    · by_cases hx : G.adj x v = true
      · simp only [hx, ↓reduceIte] at h ⊢
        by_cases hle : init ≤ prev x + 1
        · rw [Nat.min_eq_left hle] at h ⊢; exact Or.inl h
        · rw [Nat.min_eq_right (Nat.le_of_not_le hle)] at h ⊢
          exact Or.inr ⟨x, List.mem_cons_self, hx, h⟩
      · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact Or.inl h
    · exact Or.inr ⟨w, List.mem_cons_of_mem x hw, hadj, heq⟩

theorem distStep_le_prev {n : Nat} (G : SimpleGraph n) (prev : Fin n → Nat) (v : Fin n) :
    distStep G prev v ≤ prev v :=
  foldl_min_le_init (List.finRange n)
    (fun y acc => if G.adj y v then min acc (prev y + 1) else acc)
    (step_fn_le G prev v)
    (prev v)

theorem distStep_le_adj {n : Nat} (G : SimpleGraph n) (prev : Fin n → Nat)
    {w v : Fin n} (hadj : G.adj w v = true) :
    distStep G prev v ≤ prev w + 1 :=
  foldl_step_le_elem G prev v (List.finRange n) (prev v) (List.mem_finRange w) hadj

theorem distIter_mono {n : Nat} (G : SimpleGraph n) (u v : Fin n) {k₁ k₂ : Nat}
    (h : k₁ ≤ k₂) : distIter G u k₂ v ≤ distIter G u k₁ v := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (distStep_le_prev G _ v) ih

theorem distIter_le_walk_rev {n : Nat} (G : SimpleGraph n) {v u : Fin n}
    (w : Walk G v u) : ∀ k, w.len ≤ k → distIter G u k v ≤ w.len := by
  induction w with
  | nil u =>
    intro k _
    have h0 : distIter G u 0 u = 0 := by simp [distIter]
    have hm := distIter_mono G u u (Nat.zero_le k)
    simp [Walk.len]
    omega
  | @cons a b c h rest ih =>
    intro k hk
    cases k with
    | zero => simp [Walk.len] at hk
    | succ k' =>
      have hk' : rest.len ≤ k' := by simp [Walk.len] at hk; omega
      have h1 : distIter G c (k' + 1) a ≤ distIter G c k' b + 1 :=
        distStep_le_adj G (distIter G c k') (G.symm a b ▸ h)
      have h2 := ih k' hk'
      simp [Walk.len]
      omega

theorem distIter_le_walk {n : Nat} (G : SimpleGraph n) {u v : Fin n}
    (w : Walk G u v) {k : Nat} (hk : w.len ≤ k) : distIter G u k v ≤ w.len := by
  have hr := distIter_le_walk_rev G w.reverse k (by rw [w.reverse_len]; exact hk)
  rwa [w.reverse_len] at hr

theorem distIter_exists_walk {n : Nat} (G : SimpleGraph n) (u : Fin n) :
    ∀ k v, distIter G u k v < n → ∃ w : Walk G u v, w.len = distIter G u k v := by
  intro k
  induction k with
  | zero =>
    intro v hlt
    simp only [distIter] at hlt ⊢
    by_cases hv : v = u
    · subst hv; simp; exact ⟨Walk.nil v, rfl⟩
    · simp [hv] at hlt
  | succ k ih =>
    intro v hlt
    simp only [distIter] at hlt ⊢
    unfold distStep at hlt ⊢
    rcases foldl_step_witness G (distIter G u k) v (List.finRange n) (distIter G u k v) with h | ⟨w, _, hadj, heq⟩
    · rw [h] at hlt ⊢
      exact ih v hlt
    · rw [heq] at hlt ⊢
      have hlt' : distIter G u k w < n := by omega
      rcases ih w hlt' with ⟨p, hp⟩
      exact ⟨p.append (Walk.cons hadj (Walk.nil v)), by rw [p.append_len, hp]; rfl⟩

/-- `graphDist` is the exact shortest-path distance in any connected graph. -/
theorem graphDist_isDist {n : Nat} (G : SimpleGraph n) (hConn : IsConnected G) (u v : Fin n) :
    IsDist G u v (graphDist G u v) := by
  rcases hConn u v with ⟨w0⟩
  have hlt0 : w0.toSimple.len < n := simple_walk_len_lt w0.toSimple w0.toSimple_nodup
  have hle0 : graphDist G u v ≤ w0.toSimple.len :=
    distIter_le_walk G w0.toSimple (Nat.le_of_lt hlt0)
  have hlt : graphDist G u v < n := Nat.lt_of_le_of_lt hle0 hlt0
  refine ⟨distIter_exists_walk G u n v hlt, ?_⟩
  intro w
  have h1 : graphDist G u v ≤ w.toSimple.len :=
    distIter_le_walk G w.toSimple (Nat.le_of_lt (simple_walk_len_lt w.toSimple w.toSimple_nodup))
  exact Nat.le_trans h1 w.toSimple_len_le

theorem graphDist_self {n : Nat} (G : SimpleGraph n) (hConn : IsConnected G) (u : Fin n) :
    graphDist G u u = 0 := by
  have h := (graphDist_isDist G hConn u u).2 (Walk.nil u)
  simp [Walk.len] at h
  exact h

theorem graphDist_symm {n : Nat} (G : SimpleGraph n) (hConn : IsConnected G) (u v : Fin n) :
    graphDist G u v = graphDist G v u :=
  (graphDist_isDist G hConn u v).unique (graphDist_isDist G hConn v u).symm

theorem graphDist_eq_simple_walk_len {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (p : Walk G u v) (hnd : p.verts.Nodup) :
    graphDist G u v = p.len :=
  (graphDist_isDist G hT.1 u v).unique (IsDist.of_simple_walk_tree hT.2 p hnd)

/-- Degree, leaves, and branch vertices. -/
def neighbors {n : Nat} (G : SimpleGraph n) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun u => G.adj v u)

def deg {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  (neighbors G v).length

def IsLeaf {n : Nat} (G : SimpleGraph n) (v : Fin n) : Prop :=
  deg G v = 1

def IsBranch {n : Nat} (G : SimpleGraph n) (v : Fin n) : Prop :=
  deg G v ≥ 3

def branchVertices {n : Nat} (G : SimpleGraph n) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (deg G v ≥ 3))

def numBranchVertices {n : Nat} (G : SimpleGraph n) : Nat :=
  (branchVertices G).length

theorem mem_neighbors_iff {n : Nat} (G : SimpleGraph n) (v u : Fin n) :
    u ∈ neighbors G v ↔ G.adj v u = true := by
  simp [neighbors, List.mem_finRange]

theorem neighbors_nodup {n : Nat} (G : SimpleGraph n) (v : Fin n) :
    (neighbors G v).Nodup :=
  (List.nodup_finRange n).filter _

/-- Transmission (total distance) of a vertex `v`, and maximum transmission of `G`. -/
def transmission {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  ((List.finRange n).map (fun u => graphDist G v u)).sum

def maxTransmission {n : Nat} (G : SimpleGraph n) : Nat :=
  ((List.finRange n).map (transmission G)).foldl max 0

/-- Exact rational comparison for normalized remoteness `ρ(G) = maxTransmission G / (n - 1)`
    on graphs of order `n₁, n₂ ≥ 2`:
    `ρ(G₁) < ρ(G₂)` iff `maxTransmission G₁ * (n₂ - 1) < maxTransmission G₂ * (n₁ - 1)`.
    In our disproof theorems, the fixed segment sequence forces `n₁ = n₂ ∈ {125, 211, 580}`. -/
def RemotenessLt {n₁ n₂ : Nat} (G₁ : SimpleGraph n₁) (G₂ : SimpleGraph n₂) : Prop :=
  maxTransmission G₁ * (n₂ - 1) < maxTransmission G₂ * (n₁ - 1)

private theorem foldl_max_ge_init {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    init ≤ (l.map f).foldl max init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih (max init (f x)))

private theorem foldl_max_ge_mem {α : Type} (l : List α) (f : α → Nat) (init : Nat)
    {x : α} (hx : x ∈ l) : f x ≤ (l.map f).foldl max init := by
  induction l generalizing init with
  | nil => contradiction
  | cons y ys ih =>
    simp only [List.map_cons, List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init ys f _)
    · exact ih _ hmem

private theorem foldl_max_le {α : Type} (l : List α) (f : α → Nat) (init M : Nat)
    (hinit : init ≤ M) (hmem : ∀ x ∈ l, f x ≤ M) :
    (l.map f).foldl max init ≤ M := by
  induction l generalizing init with
  | nil => exact hinit
  | cons y ys ih =>
    simp only [List.map_cons, List.foldl_cons]
    apply ih
    · exact Nat.max_le.mpr ⟨hinit, hmem y List.mem_cons_self⟩
    · intro x hx; exact hmem x (List.mem_cons_of_mem y hx)

private theorem foldl_max_exists {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    (l.map f).foldl max init = init ∨ ∃ x ∈ l, (l.map f).foldl max init = f x := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.foldl_cons]
    rcases ih (max init (f y)) with h | ⟨x, hx, heq⟩
    · by_cases hle : init ≤ f y
      · rw [Nat.max_eq_right hle] at h ⊢
        exact Or.inr ⟨y, List.mem_cons_self, h⟩
      · rw [Nat.max_eq_left (Nat.le_of_not_le hle)] at h ⊢
        exact Or.inl h
    · exact Or.inr ⟨x, List.mem_cons_of_mem y hx, heq⟩

theorem transmission_le_maxTransmission {n : Nat} (G : SimpleGraph n) (v : Fin n) :
    transmission G v ≤ maxTransmission G :=
  foldl_max_ge_mem (List.finRange n) (transmission G) 0 (List.mem_finRange v)

theorem maxTransmission_le_of_forall {n : Nat} (G : SimpleGraph n) (M : Nat)
    (h : ∀ v : Fin n, transmission G v ≤ M) : maxTransmission G ≤ M :=
  foldl_max_le (List.finRange n) (transmission G) 0 M (Nat.zero_le M) (fun v _ => h v)

theorem exists_outpost {n : Nat} (G : SimpleGraph n) (hn : 0 < n) :
    ∃ v : Fin n, transmission G v = maxTransmission G := by
  rcases foldl_max_exists (List.finRange n) (transmission G) 0 with h | ⟨v, _, hv⟩
  · refine ⟨⟨0, hn⟩, ?_⟩
    have hle := transmission_le_maxTransmission G ⟨0, hn⟩
    unfold maxTransmission at hle ⊢
    omega
  · exact ⟨v, hv.symm⟩

/-! ### Tree Edge-Distance Dichotomy & Outpost-Is-Leaf (Observations 1 & 3) -/

private theorem length_filter_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp] <;> omega

/-- In a tree, for any edge `(u, v)` and any vertex `x`, either `d(v, x) = d(u, x) + 1`
    or `d(u, x) = d(v, x) + 1`. -/
theorem tree_edge_dist_dichotomy {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (hadj : G.adj u v = true) (x : Fin n) :
    graphDist G v x = graphDist G u x + 1 ∨ graphDist G u x = graphDist G v x + 1 := by
  rcases hT.1 u x with ⟨w⟩
  have hpnd : w.toSimple.verts.Nodup := w.toSimple_nodup
  have hdu : graphDist G u x = w.toSimple.len := graphDist_eq_simple_walk_len hT w.toSimple hpnd
  generalize hp : w.toSimple = p at hpnd hdu
  cases p with
  | nil _ =>
    have hdv : graphDist G v u = 1 :=
      graphDist_eq_simple_walk_len hT
        (Walk.cons (G.symm u v ▸ hadj) (Walk.nil u))
        (by
          simp [Walk.verts]
          intro hvu; subst hvu
          rw [G.loopless] at hadj; cases hadj)
    left
    rw [hdv, hdu]; rfl
  | @cons _ y _ h1 rest =>
    by_cases hyv : y = v
    · subst hyv
      have hrnd : rest.verts.Nodup := (List.nodup_cons.mp hpnd).2
      have hdv : graphDist G y x = rest.len := graphDist_eq_simple_walk_len hT rest hrnd
      right
      rw [hdu, hdv]; rfl
    · have hv_not : v ∉ (Walk.cons h1 rest).verts := by
        intro hmem
        simp only [Walk.verts, List.mem_cons] at hmem
        rcases hmem with rfl | hmem_rest
        · rw [G.loopless] at hadj; cases hadj
        · have hvu_ne : u ≠ v := by
            intro heq; subst heq; rw [G.loopless] at hadj; cases hadj
          have hex : ∃ q : Walk G y v, q.verts.Nodup ∧ ∀ z ∈ q.verts, z ∈ rest.verts := by
            have hrnd : rest.verts.Nodup := (List.nodup_cons.mp hpnd).2
            clear hdu hadj hvu_ne hyv h1 hpnd w hp
            induction rest with
            | nil _ =>
              simp only [Walk.verts, List.mem_singleton] at hmem_rest
              subst hmem_rest
              exact ⟨Walk.nil _, by simp [Walk.verts], fun _ hz => hz⟩
            | @cons a b _ hab r ih =>
              by_cases hav : a = v
              · subst hav
                exact ⟨Walk.nil a, by simp [Walk.verts], fun z hz => by
                  simp [Walk.verts] at hz ⊢; exact Or.inl hz⟩
              · have hmem' : v ∈ r.verts := by
                  simp [Walk.verts] at hmem_rest
                  exact hmem_rest.resolve_left (Ne.symm hav)
                rcases ih hmem' (List.nodup_cons.mp hrnd).2 with ⟨q, hqnd, hqsub⟩
                have ha_not : a ∉ q.verts := fun h => (List.nodup_cons.mp hrnd).1 (hqsub a h)
                exact ⟨Walk.cons hab q, List.nodup_cons.mpr ⟨ha_not, hqnd⟩, fun z hz => by
                  simp [Walk.verts] at hz ⊢
                  rcases hz with rfl | hz'
                  · exact Or.inl rfl
                  · exact Or.inr (hqsub z hz')⟩
          rcases hex with ⟨q, hqnd, hqsub⟩
          have huq : u ∉ q.verts := fun h => (List.nodup_cons.mp hpnd).1 (hqsub u h)
          have hnd2 : (Walk.cons h1 q).verts.Nodup := List.nodup_cons.mpr ⟨huq, hqnd⟩
          have hnd1 : (Walk.cons hadj (Walk.nil v)).verts.Nodup := by
            simp [Walk.verts, hvu_ne]
          have heq := hT.2 u v (Walk.cons h1 q) (Walk.cons hadj (Walk.nil v)) hnd2 hnd1
          cases q with
          | nil _ => exact hyv rfl
          | cons _ _ =>
            simp [Walk.verts] at heq
            exact hyv heq.1
      have hnd_v : (Walk.cons (G.symm u v ▸ hadj) (Walk.cons h1 rest)).verts.Nodup :=
        List.nodup_cons.mpr ⟨hv_not, hpnd⟩
      have hdv := graphDist_eq_simple_walk_len hT
        (Walk.cons (G.symm u v ▸ hadj) (Walk.cons h1 rest)) hnd_v
      left
      rw [hdv, hdu]; rfl

private theorem filter_eq_length_one {α : Type} [DecidableEq α] (l : List α) (v : α)
    (hnd : l.Nodup) (hmem : v ∈ l) :
    (l.filter (fun x => decide (x = v))).length = 1 := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
    by_cases hxv : x = v
    · subst hxv
      have hzero : (xs.filter (fun y => decide (y = x))).length = 0 := by
        have : xs.filter (fun y => decide (y = x)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          simp only [decide_eq_true_eq]
          intro hyx; subst hyx; exact hnot hy
        rw [this]; rfl
      simp [hzero]
    · have hmem' : v ∈ xs := (List.mem_cons.mp hmem).resolve_left (Ne.symm hxv)
      simp [hxv, ih hnd' hmem']

private theorem sum_dichotomy {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, g x = f x + 1 ∨ f x = g x + 1) :
    (l.map g).sum + (l.filter (fun x => decide (f x = g x + 1))).length =
    (l.map f).sum + (l.filter (fun x => decide (g x = f x + 1))).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rcases h x List.mem_cons_self with hx | hx
    · have hne : ¬ (f x = g x + 1) := by omega
      simp only [List.map_cons, List.sum_cons, List.filter_cons,
                 decide_eq_true hx, decide_eq_false hne, ↓reduceIte, Bool.false_eq_true, List.length_cons]
      omega
    · have hne : ¬ (g x = f x + 1) := by omega
      simp only [List.map_cons, List.sum_cons, List.filter_cons,
                 decide_eq_true hx, decide_eq_false hne, ↓reduceIte, Bool.false_eq_true, List.length_cons]
      omega

/-- Observation 1: for any adjacent `u, v` in a tree `G`,
    `σ(v) + |{x | d(u,x) = d(v,x) + 1}| = σ(u) + |{x | d(v,x) = d(u,x) + 1}|`. -/
theorem tree_edge_transmission_diff {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {u v : Fin n} (hadj : G.adj u v = true) :
    transmission G v + ((List.finRange n).filter (fun x => decide (graphDist G u x = graphDist G v x + 1))).length =
    transmission G u + ((List.finRange n).filter (fun x => decide (graphDist G v x = graphDist G u x + 1))).length := by
  unfold transmission
  exact sum_dichotomy (List.finRange n) (graphDist G u) (graphDist G v)
    (fun x _ => tree_edge_dist_dichotomy hT hadj x)

private theorem filter_disjoint_length_le {α : Type} (l : List α) (p q : α → Bool)
    (hdisj : ∀ x ∈ l, ¬(p x = true ∧ q x = true)) :
    (l.filter p).length + (l.filter q).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hxs := ih (fun y hy => hdisj y (List.mem_cons_of_mem x hy))
    have hx := hdisj x List.mem_cons_self
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

theorem tree_two_neighbors_disjoint {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    {v u₁ u₂ : Fin n} (h₁ : G.adj v u₁ = true) (h₂ : G.adj v u₂ = true) (hne : u₁ ≠ u₂)
    (x : Fin n) :
    ¬ (graphDist G v x = graphDist G u₁ x + 1 ∧ graphDist G v x = graphDist G u₂ x + 1) := by
  intro ⟨hd1, hd2⟩
  rcases hT.1 u₁ x with ⟨w1⟩
  rcases hT.1 u₂ x with ⟨w2⟩
  let p1 := w1.toSimple
  let p2 := w2.toSimple
  have hp1 : graphDist G u₁ x = p1.len := graphDist_eq_simple_walk_len hT p1 w1.toSimple_nodup
  have hp2 : graphDist G u₂ x = p2.len := graphDist_eq_simple_walk_len hT p2 w2.toSimple_nodup
  have hv_not1 : v ∉ p1.verts := by
    intro hmem
    have hle := Walk.dropUntil_len_le p1 v hmem
    have hdv : graphDist G v x ≤ (p1.dropUntil v hmem).len :=
      (graphDist_isDist G hT.1 v x).2 (p1.dropUntil v hmem)
    omega
  have hv_not2 : v ∉ p2.verts := by
    intro hmem
    have hle := Walk.dropUntil_len_le p2 v hmem
    have hdv : graphDist G v x ≤ (p2.dropUntil v hmem).len :=
      (graphDist_isDist G hT.1 v x).2 (p2.dropUntil v hmem)
    omega
  have hnd1 : (Walk.cons h₁ p1).verts.Nodup := List.nodup_cons.mpr ⟨hv_not1, w1.toSimple_nodup⟩
  have hnd2 : (Walk.cons h₂ p2).verts.Nodup := List.nodup_cons.mpr ⟨hv_not2, w2.toSimple_nodup⟩
  have heq := hT.2 v x (Walk.cons h₁ p1) (Walk.cons h₂ p2) hnd1 hnd2
  have h1s : (Walk.cons h₁ p1).verts = v :: u₁ :: p1.verts.tail := by
    cases p1 <;> rfl
  have h2s : (Walk.cons h₂ p2).verts = v :: u₂ :: p2.verts.tail := by
    cases p2 <;> rfl
  rw [h1s, h2s] at heq
  injection heq with _ heq2
  injection heq2 with hu _
  exact hne hu

/-- Observation 3 (Outpost is a leaf): In any tree `G`, every vertex of degree `≥ 2`
    has a neighbor with strictly larger transmission. -/
theorem tree_nonleaf_not_max {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (v : Fin n) (hdeg : deg G v ≥ 2) :
    ∃ u : Fin n, transmission G v < transmission G u := by
  have hlen : (neighbors G v).length ≥ 2 := hdeg
  cases hnbs : neighbors G v with
  | nil => rw [hnbs] at hlen; simp at hlen
  | cons u₁ rest =>
    cases rest with
    | nil => rw [hnbs] at hlen; simp at hlen
    | cons u₂ rest' =>
      have hnd := neighbors_nodup G v
      rw [hnbs] at hnd
      have hne : u₁ ≠ u₂ := by
        intro heq; subst heq
        exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
      have hadj1 : G.adj v u₁ = true := (mem_neighbors_iff G v u₁).mp (by rw [hnbs]; simp)
      have hadj2 : G.adj v u₂ = true := (mem_neighbors_iff G v u₂).mp (by rw [hnbs]; simp)
      let p1 : Fin n → Bool := fun x => decide (graphDist G v x = graphDist G u₁ x + 1)
      let p2 : Fin n → Bool := fun x => decide (graphDist G v x = graphDist G u₂ x + 1)
      have hv_ne_p1 : p1 v = false := by
        simp only [p1, decide_eq_false_iff_not]
        rw [graphDist_self G hT.1 v]; omega
      have hv_ne_p2 : p2 v = false := by
        simp only [p2, decide_eq_false_iff_not]
        rw [graphDist_self G hT.1 v]; omega
      let l_no_v := (List.finRange n).filter (fun x => !decide (x = v))
      have hlen_no_v : l_no_v.length + 1 = n := by
        have hpart := length_filter_add_not (List.finRange n) (fun x => decide (x = v))
        rw [List.length_finRange] at hpart
        have hcount1 : ((List.finRange n).filter (fun x => decide (x = v))).length = 1 :=
          filter_eq_length_one (List.finRange n) v (List.nodup_finRange n) (List.mem_finRange v)
        change ((List.finRange n).filter (fun x => !decide (x = v))).length + 1 = n
        omega
      have hfilt1 : (l_no_v.filter p1).length = ((List.finRange n).filter p1).length := by
        have : l_no_v.filter p1 = (List.finRange n).filter p1 := by
          simp only [l_no_v, List.filter_filter]
          congr 1; funext x
          by_cases hxv : x = v
          · subst hxv; simp [hv_ne_p1]
          · simp [hxv]
        rw [this]
      have hfilt2 : (l_no_v.filter p2).length = ((List.finRange n).filter p2).length := by
        have : l_no_v.filter p2 = (List.finRange n).filter p2 := by
          simp only [l_no_v, List.filter_filter]
          congr 1; funext x
          by_cases hxv : x = v
          · subst hxv; simp [hv_ne_p2]
          · simp [hxv]
        rw [this]
      have hdisj : ((List.finRange n).filter p1).length + ((List.finRange n).filter p2).length ≤ n - 1 := by
        rw [← hfilt1, ← hfilt2]
        have hle := filter_disjoint_length_le l_no_v p1 p2 (fun x _ ⟨h1, h2⟩ => by
          simp only [p1, p2, decide_eq_true_eq] at h1 h2
          exact tree_two_neighbors_disjoint hT hadj1 hadj2 hne x ⟨h1, h2⟩)
        omega
      let q1 : Fin n → Bool := fun x => decide (graphDist G u₁ x = graphDist G v x + 1)
      let q2 : Fin n → Bool := fun x => decide (graphDist G u₂ x = graphDist G v x + 1)
      have hsum1 : ((List.finRange n).filter p1).length + ((List.finRange n).filter q1).length = n := by
        have hcomp : (List.finRange n).filter q1 = (List.finRange n).filter (fun x => !p1 x) := by
          congr 1; funext x
          rcases tree_edge_dist_dichotomy hT hadj1 x with h | h
          · simp [p1, q1, h]; omega
          · simp [p1, q1, h]; omega
        rw [hcomp]
        simpa [List.length_finRange] using length_filter_add_not (List.finRange n) p1
      have hsum2 : ((List.finRange n).filter p2).length + ((List.finRange n).filter q2).length = n := by
        have hcomp : (List.finRange n).filter q2 = (List.finRange n).filter (fun x => !p2 x) := by
          congr 1; funext x
          rcases tree_edge_dist_dichotomy hT hadj2 x with h | h
          · simp [p2, q2, h]; omega
          · simp [p2, q2, h]; omega
        rw [hcomp]
        simpa [List.length_finRange] using length_filter_add_not (List.finRange n) p2
      have hdiff1 : transmission G u₁ + ((List.finRange n).filter p1).length =
                    transmission G v + ((List.finRange n).filter q1).length :=
        tree_edge_transmission_diff hT hadj1
      have hdiff2 : transmission G u₂ + ((List.finRange n).filter p2).length =
                    transmission G v + ((List.finRange n).filter q2).length :=
        tree_edge_transmission_diff hT hadj2
      by_cases h1lt : ((List.finRange n).filter p1).length < ((List.finRange n).filter q1).length
      · exact ⟨u₁, by omega⟩
      · exact ⟨u₂, by omega⟩

/-- Every tree with `n ≥ 2` attains its maximum transmission at a leaf (`deg G v = 1`). -/
theorem maxTransmission_le_of_leaves {n : Nat} {G : SimpleGraph n} (hT : IsTree G)
    (hn : 2 ≤ n) (M : Nat) (hleaves : ∀ v : Fin n, IsLeaf G v → transmission G v ≤ M) :
    maxTransmission G ≤ M := by
  rcases exists_outpost G (by omega) with ⟨v, hv⟩
  rw [← hv]
  by_cases h0 : deg G v = 0
  · have hother : ∃ w : Fin n, w ≠ v := by
      by_cases hv0 : v.val = 0
      · exact ⟨⟨1, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this; omega⟩
    rcases hother with ⟨w, hne⟩
    rcases hT.1 v w with ⟨walk⟩
    cases walk with
    | nil _ => exact absurd rfl hne
    | @cons _ nb _ hadj _ =>
      have hmem : nb ∈ neighbors G v := (mem_neighbors_iff G v nb).mpr hadj
      have hpos : 0 < deg G v := List.length_pos_of_mem hmem
      omega
  · by_cases h1 : deg G v = 1
    · exact hleaves v h1
    · have hge2 : deg G v ≥ 2 := by omega
      rcases tree_nonleaf_not_max hT v hge2 with ⟨u, hu⟩
      have hle := transmission_le_maxTransmission G u
      omega

end Remoteness
