import CapTopoIso

namespace A359009.CapArrangementIso
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing
open CapConnected CapArrangement CapLiteral235 CapTopoIso

abbrev Pt := ComplexPair Completion

structure ArrangementIso (P : Nat→Pt) (g : Pt→Pt) (f : Label→Label) : Prop where
  topo : TopoIso g
  metric : ∀ x y,norm (g y-g x)=norm (y-x)
  valid : ∀ k,k∈labels→f k∈labels
  labelSurj : ∀ k,k∈labels→∃ l,l∈labels∧f l=k
  labelInj : ∀ k l,k∈labels→l∈labels→f k=f l→k=l
  power : ∀ k,k∈labels→∀ p,pw P (f k) (g p)=pw P k p

theorem away_labels (P : Nat→Pt) (p : Pt) :
    Away P p↔∀ k∈labels,pw P k p≠0 := by
  constructor
  · rintro A ⟨i,j⟩ K
    have ⟨X,Y⟩ := (label_iff i j).mp K
    exact A i j X Y
  · intro A i j X Y
    exact A (i,j) ((label_iff i j).mpr ⟨X,Y⟩)

theorem away_at {P : Nat→Pt} {g : Pt→Pt} {f : Label→Label}
    (A : ArrangementIso P g f) (p : Pt) : Away P (g p)↔Away P p := by
  rw [away_labels,away_labels]
  constructor
  · intro H k K
    have E := H (f k) (A.valid k K)
    rwa [A.power k K] at E
  · intro H k K
    obtain ⟨l,L,E⟩ := A.labelSurj k K
    rw [←E,A.power l L]
    exact H l L

theorem regular_at {P : Nat→Pt} {g : Pt→Pt} {f : Label→Label}
    (A : ArrangementIso P g f) (p : Pt) : Regular P (g p)↔Regular P p := by
  constructor
  · rintro ⟨j,J,W,T⟩
    obtain ⟨k,K,D⟩ := A.labelSurj j J
    refine ⟨k,K,?_,?_⟩
    · rwa [←A.power k K p,D]
    · intro l L N
      rw [←A.power l L p]
      apply T (f l) (A.valid l L)
      intro E
      apply N
      exact A.labelInj l k L K (E.trans D.symm)
  · rintro ⟨j,J,W,T⟩
    refine ⟨f j,A.valid j J,by rwa [A.power j J],?_⟩
    intro l L N
    obtain ⟨k,K,D⟩ := A.labelSurj l L
    rw [←D,A.power k K]
    apply T k K
    intro E
    exact N (D.symm.trans (congrArg f E))

theorem away_image {P : Nat→Pt} {g : Pt→Pt} {f : Label→Label} (A : ArrangementIso P g f) :
    Image g (Away P)=Away P := by
  funext y
  obtain ⟨p,rfl⟩ := A.topo.surj y
  exact propext ((image_at A.topo _ p).trans (away_at A p).symm)

theorem regular_image {P : Nat→Pt} {g : Pt→Pt} {f : Label→Label} (A : ArrangementIso P g f) :
    Image g (Regular P)=Regular P := by
  funext y
  obtain ⟨p,rfl⟩ := A.topo.surj y
  exact propext ((image_at A.topo _ p).trans (regular_at A p).symm)

theorem edge_image {P : Nat→Pt} {g : Pt→Pt} {f : Label→Label}
    (A : ArrangementIso P g f) (E : Pt→Prop) : EdgeOf P (Image g E)↔EdgeOf P E := by
  have F (x y : Pt) : Component (Regular P) (g x) (g y)↔Component (Regular P) x y := by
    have W := component_image A.topo (Regular P) x y
    rwa [regular_image A] at W
  constructor
  · rintro ⟨a,R,H⟩
    obtain ⟨x,rfl⟩ := A.topo.surj a
    exact ⟨x,(regular_at A x).mp R,fun y=>(image_at A.topo E y).symm.trans ((H (g y)).trans (F x y))⟩
  · rintro ⟨a,R,H⟩
    refine ⟨g a,(regular_at A a).mpr R,?_⟩
    intro y
    obtain ⟨x,rfl⟩ := A.topo.surj y
    exact (image_at A.topo E x).trans ((H x).trans (F a x).symm)

def Boundary (S : Pt→Prop) (p : Pt) : Prop := Closure S p∧¬S p

theorem boundary_image {g : Pt→Pt} (A : TopoIso g) (S : Pt→Prop) (p : Pt) :
    Boundary (Image g S) (g p)↔Boundary S p := by
  unfold Boundary
  rw [closure_image A,image_at A]

theorem edge_boundary_image {g : Pt→Pt} (A : TopoIso g) (S E : Pt→Prop) :
    (∀ p,Image g E p→Boundary (Image g S) p)↔(∀ p,E p→Boundary S p) := by
  constructor
  · intro H x X
    exact (boundary_image A S x).mp (H (g x) ((image_at A E x).mpr X))
  · rintro H _ ⟨x,X,rfl⟩
    exact (boundary_image A S x).mpr (H x X)

def LiteralFace (P : Nat→Pt) (S : Pt→Prop) : Prop :=
  (∃ a,Away P a∧∀ p,S p↔Component (Away P) a p) ∧
    ∃ U V : Pt→Prop,U≠V∧
      ∀ E : Pt→Prop,(EdgeOf P E∧(∀ p,E p→Boundary S p))↔E=U∨E=V

theorem image_literal {P : Nat→Pt} {g : Pt→Pt} {f : Label→Label}
    (A : ArrangementIso P g f) (S : Pt→Prop) (H : LiteralFace P S) : LiteralFace P (Image g S) := by
  obtain ⟨⟨a,B,C⟩,U,V,N,E⟩ := H
  refine ⟨⟨g a,(away_at A a).mpr B,?_⟩,Image g U,Image g V,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := A.topo.surj y
    rw [image_at A.topo]
    have K := component_image A.topo (Away P) a x
    rw [away_image A] at K
    exact (C x).trans K.symm
  · intro H
    exact N (image_injective A.topo U V H)
  · intro W
    let K := fun x=>W (g x)
    have H : Image g K=W := image_pull A.topo W
    rw [←H,edge_image A,edge_boundary_image A.topo,E]
    constructor
    · rintro (L|L)
      · exact Or.inl (congrArg (Image g) L)
      · exact Or.inr (congrArg (Image g) L)
    · rintro (L|L)
      · exact Or.inl (image_injective A.topo _ _ L)
      · exact Or.inr (image_injective A.topo _ _ L)

theorem literal_cap {P : Nat→Pt}
    (M : ∀ i<235,FixedPairReplay.Covers Vertices235.s (CanonicalRowReplay.boxAt Vertices235.boxes i) (P i)) :
    LiteralFace P (OpenCap P) := by
  obtain ⟨C,_,E⟩ := face_at_cap M
  exact ⟨C,E⟩

end A359009.CapArrangementIso
