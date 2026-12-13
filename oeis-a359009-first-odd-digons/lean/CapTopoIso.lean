import CapLiteral235

namespace A359009.CapTopoIso
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapIntervalConnected CapLocalContinuity CapConnected CapArrangement CapLiteral235
open Field.IsOrdered

abbrev Pt := ComplexPair Completion

structure TopoIso (g : Pt→Pt) : Prop where
  surj : ∀ y,∃ x,g x=y
  inj : ∀ x y,g x=g y→x=y
  forward : ∀ x ε,0<ε→∃ d,0<d∧∀ y,Near d x y→Near ε (g x) (g y)
  backwards : ∀ x ε,0<ε→∃ d,0<d∧∀ y,Near d (g x) (g y)→Near ε x y

def Image (g : Pt→Pt) (S : Pt→Prop) (y : Pt) : Prop := ∃ x,S x∧g x=y

theorem image_at {g : Pt→Pt} (G : TopoIso g) (S : Pt→Prop) (x : Pt) :
    Image g S (g x)↔S x := by
  constructor
  · rintro ⟨y,A,E⟩
    exact (G.inj y x E) ▸ A
  · intro A
    exact ⟨x,A,rfl⟩

theorem image_pull {g : Pt→Pt} (G : TopoIso g) (S : Pt→Prop) :
    Image g (fun x=>S (g x))=S := by
  funext y
  obtain ⟨x,rfl⟩ := G.surj y
  exact propext (image_at G _ x)

theorem image_injective {g : Pt→Pt} (G : TopoIso g) (S T : Pt→Prop)
    (H : Image g S=Image g T) : S=T := by
  funext x
  apply propext
  rw [←image_at G S x,←image_at G T x,H]

theorem open_pull {g : Pt→Pt} (G : TopoIso g) (S U : Pt→Prop)
    (O : OpenIn (Image g S) U) : OpenIn S (fun p=>U (g p)) := by
  intro x A B
  obtain ⟨ε,e,W⟩ := O (g x) ((image_at G S x).mpr A) B
  obtain ⟨d,D,H⟩ := G.forward x ε e
  exact ⟨d,D,fun y Y N=>W (g y) ((image_at G S y).mpr Y) (H y N)⟩

theorem open_push {g : Pt→Pt} (G : TopoIso g) (S U : Pt→Prop)
    (O : OpenIn S U) : OpenIn (Image g S) (Image g U) := by
  rintro _ ⟨x,A,rfl⟩ B
  obtain ⟨ε,e,W⟩ := O x A ((image_at G U x).mp B)
  obtain ⟨d,D,H⟩ := G.backwards x ε e
  refine ⟨d,D,?_⟩
  rintro _ ⟨y,Y,rfl⟩ N
  exact (image_at G U y).mpr (W y Y (H y N))

theorem connected_image {g : Pt→Pt} (G : TopoIso g) (S : Pt→Prop) :
    Connected (Image g S)↔Connected S := by
  constructor
  · intro C U V OU OV cov disj a b A B UA VB
    apply C (Image g U) (Image g V) (open_push G _ _ OU) (open_push G _ _ OV)
    · rintro _ ⟨x,X,rfl⟩
      rcases cov x X with W|W
      · exact Or.inl ((image_at G U x).mpr W)
      · exact Or.inr ((image_at G V x).mpr W)
    · rintro _ ⟨x,X,rfl⟩ A B
      exact disj x X ((image_at G U x).mp A) ((image_at G V x).mp B)
    · exact (image_at G S a).mpr A
    · exact (image_at G S b).mpr B
    · exact (image_at G U a).mpr UA
    · exact (image_at G V b).mpr VB
  · intro C U V OU OV cov disj _ _ Sa Sb Ua Vb
    obtain ⟨a,A,rfl⟩ := Sa
    obtain ⟨b,B,rfl⟩ := Sb
    exact C _ _ (open_pull G _ _ OU) (open_pull G _ _ OV)
      (fun x X=>cov (g x) ((image_at G S x).mpr X))
      (fun x X=>disj (g x) ((image_at G S x).mpr X)) a b A B Ua Vb

theorem component_image {g : Pt→Pt} (G : TopoIso g) (S : Pt→Prop) (a p : Pt) :
    Component (Image g S) (g a) (g p)↔Component S a p := by
  constructor
  · rintro ⟨T,A,B,V,C⟩
    refine ⟨fun x=>T (g x),A,B,fun x X=>(image_at G S x).mp (V (g x) X),?_⟩
    apply (connected_image G _).mp
    rwa [image_pull G]
  · rintro ⟨T,A,B,V,C⟩
    refine ⟨Image g T,(image_at G T a).mpr A,(image_at G T p).mpr B,?_,(connected_image G T).mpr C⟩
    rintro _ ⟨x,X,rfl⟩
    exact (image_at G S x).mpr (V x X)

theorem closure_image {g : Pt→Pt} (G : TopoIso g) (S : Pt→Prop) (x : Pt) :
    Closure (Image g S) (g x)↔Closure S x := by
  constructor
  · intro C ε e
    obtain ⟨d,D,V⟩ := G.backwards x ε e
    obtain ⟨_,⟨y,Y,rfl⟩,N⟩ := C d D
    exact ⟨y,Y,V y N⟩
  · intro C ε e
    obtain ⟨d,D,V⟩ := G.forward x ε e
    obtain ⟨y,Y,N⟩ := C d D
    exact ⟨g y,(image_at G S y).mpr Y,V y N⟩

theorem square_small (d x : Completion) (_D : 0<d) (H : Close d x) : x*x<d*d := by
  unfold Close at H
  have T : 0<(d-x)*(d+x) := mul_pos (by grind) (by grind)
  grind

theorem small_square (d x : Completion) (D : 0<d) (H : x*x<d*d) : Close d x := by
  unfold Close
  constructor
  · by_cases K : -d<x
    · exact K
    · have M : 0≤(-x-d)*(-x+d) := mul_nonneg (by grind) (by grind)
      grind
  · by_cases K : x<d
    · exact K
    · have M : 0≤(x-d)*(x+d) := mul_nonneg (by grind) (by grind)
      grind

theorem near_square_half (e : Completion) (E : 0<e) (p q : Pt)
    (H : Near (e/2) p q) : norm (q-p)<e*e := by
  have P := square_small (e/2) _ (by grind) H.1
  have Q := square_small (e/2) _ (by grind) H.2
  have V := mul_pos E E
  unfold norm OrderedCircle.normSq
  rw [re_sub,im_sub]
  grind

theorem square_near (e : Completion) (E : 0<e) (p q : Pt) (H : norm (q-p)<e*e) :
    Near e p q := by
  unfold norm OrderedCircle.normSq at H
  rw [re_sub,im_sub] at H
  have U := sq_nonneg (a:=q.re-p.re)
  have V := sq_nonneg (a:=q.im-p.im)
  rw [Semiring.pow_two] at U V
  exact ⟨small_square e _ E (by grind),small_square e _ E (by grind)⟩

theorem isometric_topo (g : Pt→Pt)
    (S : ∀ y,∃ x,g x=y) (I : ∀ x y,g x=g y→x=y)
    (N : ∀ x y,norm (g y-g x)=norm (y-x)) : TopoIso g := by
  refine ⟨S,I,?_,?_⟩
  · intro x e E
    refine ⟨e/2,by grind,?_⟩
    intro y R
    apply square_near e E
    rw [N]
    exact near_square_half e E x y R
  · intro x e E
    refine ⟨e/2,by grind,?_⟩
    intro y R
    apply square_near e E
    rw [←N]
    exact near_square_half e E (g x) (g y) R

end A359009.CapTopoIso
