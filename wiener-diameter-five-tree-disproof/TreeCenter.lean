import GraphDistance

namespace WienerDiameter

theorem walk_one (A : Adj) {a b : V} (W : Walk A 1 a b) : A a b=true := by
  cases W with
  | cons h t => cases t; exact h

theorem walk_split (A : Adj) (i j : Nat) (x y : V) (h : Walk A (i+j) x y) :
    ∃ z,Walk A i x z ∧ Walk A j z y := by
  induction i generalizing x with
  | zero => exact ⟨x,Walk.nil x,by simpa using h⟩
  | succ i ih =>
    have H : Walk A (i+j+1) x y := by rwa [show i+j+1=i+1+j by omega]
    cases H with
    | @cons _ a b c ed rest =>
      obtain ⟨z,L,R⟩ := ih b rest
      exact ⟨z,Walk.cons ed L,R⟩

theorem distance_zero (A : Adj) (D : Metric) (h : Exact A D) (x y : V) :
    D x y=0 ↔ x=y := by
  constructor
  · intro d
    have W := h.attains x y
    rw [d] at W
    cases W
    rfl
  · rintro rfl
    exact Nat.eq_zero_of_le_zero (h.minimal x x 0 (Walk.nil x))

theorem distance_symm (A : Adj) (D : Metric) (S : Simple A) (h : Exact A D) (x y : V) :
    D x y=D y x := by
  exact Nat.le_antisymm (h.minimal x y _ (walk_reverse A S _ _ _ (h.attains y x)))
    (h.minimal y x _ (walk_reverse A S _ _ _ (h.attains x y)))

/-- An edge cut has one and only one transition from the false side
to the true side. Connected simple graphs in which every edge has
such a cut are exactly the trees. -/
structure Cut (A : Adj) (c d : V) (side : V→Bool) : Prop where
  c_side : side c=false
  d_side : side d=true
  unique : ∀ x y,A x y=true → side x=false → side y=true → x=c ∧ y=d

def Tree (A : Adj) : Prop :=
  (∀ x y,∃ k,Walk A k x y) ∧
  ∀ x y,A x y=true → ∃ side,Cut A x y side

theorem walk_cross (A : Adj) {c d : V} {side : V→Bool} (C : Cut A c d side)
    (k : Nat) (x y : V) (W : Walk A k x y) (hx : side x=false) (hy : side y=true) :
    ∃ i j, i+1+j=k ∧ Walk A i x c ∧ Walk A j d y := by
  induction W with
  | nil a => rw [hx] at hy; contradiction
  | @cons j a b f E R ih =>
    cases hb : side b
    · obtain ⟨u,v,eq,L,M⟩ := ih hb hy
      exact ⟨u+1,v,by omega,Walk.cons E L,M⟩
    · obtain ⟨F,G⟩ := C.unique a b E hx hb
      subst a
      subst b
      exact ⟨0,j,by omega,Walk.nil c,R⟩

structure Center (A : Adj) (D : Metric) (c d : V) (side : V→Bool) : Prop where
  cut : Cut A c d side
  edge : A c d=true
  leftDepth : ∀ x,side x=false → D x c≤2
  rightDepth : ∀ x,side x=true → D x d≤2
  leftWitness : ∃ x,side x=false ∧ D x c=2
  rightWitness : ∃ x,side x=true ∧ D x d=2

theorem tree_center (A : Adj) (D : Metric) (S : Simple A) (E : Exact A D)
    (T : Tree A) (diam : DiameterFive D) : ∃ c d side,Center A D c d side := by
  obtain ⟨x,y,XY⟩ := diam.2
  have W : Walk A 5 x y := XY ▸ E.attains x y
  obtain ⟨c,L,R⟩ := walk_split A 2 3 x y W
  obtain ⟨d,J,Z⟩ := walk_split A 1 2 c y R
  have cd := walk_one A J
  obtain ⟨side,H⟩ := T.2 c d cd
  have xL : side x=false := by
    cases e : side x
    · rfl
    · obtain ⟨i,j,f,_,rev⟩ := walk_cross A H 2 c x (walk_reverse A S _ _ _ L) H.c_side e
      have path := walk_append A j 2 x d y (walk_reverse A S _ _ _ rev) Z
      have min := E.minimal x y _ path
      omega
  have yR : side y=true := by
    cases e : side y
    · obtain ⟨i,j,f,w,_⟩ := walk_cross A H 2 y d (walk_reverse A S _ _ _ Z) e H.d_side
      have p := walk_append A 2 i x c y L (walk_reverse A S _ _ _ w)
      have min := E.minimal x y _ p
      omega
    · rfl
  have l2 : D x c=2 := by
    have lo := E.minimal x c _ L
    have path := walk_append A (D x c) 3 x c y (E.attains x c) R
    have hi := E.minimal x y _ path
    omega
  have r2 : D d y=2 := by
    have lo := E.minimal d y _ Z
    have X := walk_append A 2 1 x c d L J
    have path := walk_append A 3 (D d y) x d y X (E.attains d y)
    have hi := E.minimal x y _ path
    omega
  refine ⟨c,d,side,⟨H,cd,?_,?_,⟨x,xL,l2⟩,⟨y,yR,?_⟩⟩⟩
  · intro v vL
    obtain ⟨i,j,eq,p,q⟩ := walk_cross A H _ v y (E.attains v y) vL yR
    have P := E.minimal v c _ p
    have Q := E.minimal d y _ q
    have R := diam.1 v y
    omega
  · intro v vR
    obtain ⟨i,j,eq,p,q⟩ := walk_cross A H _ x v (E.attains x v) xL vR
    have P := E.minimal x c _ p
    have Q := E.minimal v d _ (walk_reverse A S _ _ _ q)
    have R := diam.1 x v
    omega
  · exact (distance_symm A D S E y d).trans r2

end WienerDiameter
