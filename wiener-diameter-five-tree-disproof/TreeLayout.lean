import TreeCenter

namespace WienerDiameter

structure Layout (A : Adj) (D : Metric) where
  c : V
  d : V
  side : V→Bool
  b : V→V
  cut : Cut A c d side
  edge : A c d=true
  depthBound : ∀ x,D x (if side x then d else c)≤2
  depthLeft : ∃ x,side x=false ∧ D x c=2
  depthRight : ∃ x,side x=true ∧ D x d=2
  near : ∀ x,D x (if side x then d else c)≤1 → b x=x
  far : ∀ x,D x (if side x then d else c)=2 →
    side (b x)=side x ∧ A x (b x)=true ∧ D (b x) (if side x then d else c)=1

namespace Layout
def root {A D} (L : Layout A D) (x : V) : V := if L.side x then L.d else L.c
def h {A D} (L : Layout A D) (x : V) : Nat := D x (L.root x)
def nonroot {A D} (L : Layout A D) (x : V) : Prop := 0<L.h x
def isLeaf {A D} (L : Layout A D) (x : V) : Prop := L.h x=2
def child {A D} (L : Layout A D) (a : V) : Prop := L.h a=1
def inBranch {A D} (L : Layout A D) (a x : V) : Prop := L.nonroot x ∧ L.b x=a

theorem depth_limit {A D} (L : Layout A D) (x : V) : L.h x≤2 := L.depthBound x

theorem branch_side {A D} (L : Layout A D) (x : V) : L.side (L.b x)=L.side x := by
  by_cases H : L.h x=2
  · exact (L.far x H).1
  · have B := L.depth_limit x
    have E := L.near x (show L.h x≤1 by omega)
    rw [E]

theorem child_of_nonroot {A D} (L : Layout A D) (x : V) (h : L.nonroot x) :
    L.child (L.b x) := by
  have H := L.depth_limit x
  unfold nonroot at h
  by_cases E : L.h x=2
  · have Q := (L.far x E).2.2
    unfold child WienerDiameter.Layout.h root
    rw [L.branch_side x]
    exact Q
  · have B := L.near x (show L.h x≤1 by omega)
    rw [B]
    unfold child
    omega

theorem child_in_branch {A D} (L : Layout A D) (x : V) (hx : L.child x) :
    L.inBranch x x := by
  change L.h x=1 at hx
  exact ⟨by unfold nonroot; omega,L.near x (by omega : L.h x≤1)⟩

theorem branch_length {A D} (L : Layout A D) (x : V) (H : L.nonroot x) :
    Walk A (L.h x-1) x (L.b x) := by
  have U := L.depth_limit x
  unfold nonroot at H
  by_cases E : L.h x=2
  · rw [E]
    exact walk_edge A (L.far x E).2.1
  · have Q : L.h x=1 := by omega
    rw [L.near x (by omega : L.h x≤1),Q]
    exact Walk.nil _

theorem only_bridge {A D} (L : Layout A D) (S : Simple A) {x y}
    (ed : A x y=true) (sd : L.side x≠L.side y) :
    (x=L.c ∧ y=L.d) ∨ (x=L.d ∧ y=L.c) := by
  cases U : L.side x <;> cases V : L.side y
  · exact False.elim (sd (U.trans V.symm))
  · exact Or.inl (L.cut.unique x y ed U V)
  · have E : A y x=true := (S.symm y x).trans ed
    obtain ⟨a,b⟩ := L.cut.unique y x E V U
    exact Or.inr ⟨b,a⟩
  · exact False.elim (sd (U.trans V.symm))

theorem route {A D} (L : Layout A D) (S : Simple A) (E : Exact A D) (x y : V) :
    D x y≤L.h x+L.h y+(if L.side x=L.side y then 0 else 1) := by
  have X : Walk A (L.h x) x (L.root x) := E.attains _ _
  have Y : Walk A (L.h y) (L.root y) y := walk_reverse A S _ _ _ (E.attains _ _)
  by_cases Q : L.side x=L.side y
  · have e : L.root x=L.root y := by unfold root;rw [Q]
    rw [e] at X
    rw [ite_eq_left Q,Nat.add_zero]
    exact E.minimal x y _ (walk_append A _ _ _ _ _ X Y)
  · have H : A (L.root x) (L.root y)=true := by
      unfold root
      cases aa : L.side x <;> cases bb : L.side y
      · exact False.elim (Q (aa.trans bb.symm))
      · simp [L.edge]
      · simp [S.symm L.d L.c,L.edge]
      · exact False.elim (Q (aa.trans bb.symm))
    have P := walk_append A _ _ _ _ _ X (walk_edge A H)
    have G := E.minimal x y _ (walk_append A _ _ _ _ _ P Y)
    rw [ite_eq_right Q]
    omega

theorem short_route {A D} (L : Layout A D) (S : Simple A) (E : Exact A D)
    (x y : V) (hx : L.nonroot x) (hy : L.nonroot y) (hB : L.b x=L.b y) :
    D x y≤L.h x+L.h y-2 := by
  have p := L.branch_length x hx
  have r := walk_reverse A S _ _ _ (L.branch_length y hy)
  rw [hB] at p
  have d := E.minimal x y _ (walk_append A _ _ _ _ _ p r)
  unfold nonroot at hx hy
  omega

end Layout

theorem obtain_layout (A : Adj) (D : Metric) (S : Simple A) (E : Exact A D)
    (T : Tree A) (diam : DiameterFive D) : Nonempty (Layout A D) := by
  classical
  obtain ⟨c,d,side,H⟩ := tree_center A D S E T diam
  let r : V→V := fun x=>if side x then d else c
  have rs (x : V) : side (r x)=side x := by
    unfold r
    cases b : side x
    · simp [H.cut.c_side]
    · simp [H.cut.d_side]
  have bd (x : V) : D x (r x)≤2 := by
    unfold r
    cases b : side x
    · simpa [b] using H.leftDepth x b
    · simpa [b] using H.rightDepth x b
  have nbr (x : V) (e : D x (r x)=2) : ∃ y,side y=side x ∧ A x y=true ∧ D y (r x)=1 := by
    have W : Walk A 2 x (r x) := e ▸ E.attains x (r x)
    obtain ⟨y,Y,Z⟩ := walk_split A 1 1 x (r x) W
    have xy := walk_one A Y
    have yr := walk_one A Z
    have distinct : x≠r x := fun f=>by
      have z := (distance_zero A D E x (r x)).mpr f
      omega
    have notsame : y≠r x := fun f=>by rw [f,S.irreflexive] at yr;contradiction
    have ys : side y=side x := by
      cases sx : side x <;> cases sy : side y
      · rfl
      · have a := H.cut.unique x y xy sx sy
        have e₀ : r x=c := by unfold r; simp [sx]
        exact False.elim (distinct (a.1.trans e₀.symm))
      · have h : A y x=true := (S.symm y x).trans xy
        have a := H.cut.unique y x h sy sx
        have e₀ : r x=d := by unfold r; simp [sx]
        exact False.elim (distinct (a.2.trans e₀.symm))
      · rfl
    have low := E.minimal y (r x) 1 Z
    have notz : D y (r x)≠0 := fun d=>notsame ((distance_zero A D E _ _).mp d)
    exact ⟨y,ys,xy,by omega⟩
  let b (x : V) := if e : D x (r x)=2 then Classical.choose (nbr x e) else x
  refine ⟨⟨c,d,side,b,H.cut,H.edge,bd,H.leftWitness,H.rightWitness,?_,?_⟩⟩
  · intro x low
    change D x (r x)≤1 at low
    unfold b
    rw [dite_eq_right (by omega)]
  · intro x e
    change D x (r x)=2 at e
    unfold b
    rw [dite_eq_left e]
    exact Classical.choose_spec (nbr x e)

end WienerDiameter
