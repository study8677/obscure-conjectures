import AllOrderDigonFiniteArrangement

namespace A359AllOrder
open Lean.Grind IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion

def regularBoundary (L : List Carrier) (M : List (Point R)) (anchor : Point R) : PlaneSet :=
  fun p=>regular L M p∧onFrontier (ConnectedComponent (away L) anchor) p

def boundaryEdgeOf (B E : PlaneSet) : Prop :=
  ∃ p,B p ∧ ∀ q,E q ↔ ConnectedComponent B p q

def twoBoundaryEdges (B : PlaneSet) : Prop :=
  ∃ E F : PlaneSet, E≠F ∧ boundaryEdgeOf B E ∧ boundaryEdgeOf B F ∧
    ∀ G : PlaneSet,boundaryEdgeOf B G→G=E∨G=F

theorem regular_unique {L : List Carrier} {M : List (Point R)} {p : Point R}
    (h : regular L M p) {a b : Carrier} (am : a∈L) (bm : b∈L)
    (ap : a.has p) (bp : b.has p) : a=b := by
  obtain ⟨_,c,_,_,unique⟩ := h
  exact (unique a am ap).trans (unique b bm bp).symm

theorem carrier_open_in_regular (L : List Carrier) (M : List (Point R))
    (A : PlaneSet) (reg : ∀ p,A p→regular L M p) (a : Carrier) (am : a∈L) :
    BoxOpenIn A a.has := by
  classical
  let O := L.filter (fun b=>decide (b≠a))
  intro p hp has
  have hO : away O p := by
    rintro ⟨b,bm,bp⟩
    have k : b∈L ∧ b≠a := by
      have v := List.mem_filter.mp bm
      exact ⟨v.1,of_decide_eq_true v.2⟩
    exact k.2 (regular_unique (reg p hp) k.1 am bp has)
  obtain ⟨e,he,N⟩ := graph_complement_open O p trivial hO
  refine ⟨e,he,fun q hq near=>?_⟩
  obtain ⟨_,b,bm,bh,_⟩ := reg q hq
  by_cases k : b=a
  · simpa only [k] using bh
  · exfalso
    exact N q trivial near ⟨b,List.mem_filter.mpr ⟨bm,decide_eq_true k⟩,bh⟩

theorem carrier_constant_on_regular_component (L : List Carrier) (M : List (Point R))
    (A : PlaneSet) (reg : ∀ p,A p→regular L M p)
    (a : Carrier) (am : a∈L) (p q : Point R)
    (c : ConnectedComponent A p q) (ph : a.has p) : a.has q := by
  classical
  by_cases e : a.has q
  · exact e
  · obtain ⟨K,conn,sub,pa,qa⟩ := c
    have hpos := carrier_open_in_regular L M K (fun p h=>reg p (sub p h)) a am
    have nh := circle_complement_open a
    have hneg : BoxOpenIn K (fun p=>¬a.has p) := by
      intro p _ h
      obtain ⟨r,hr,H⟩ := nh p trivial h
      exact ⟨r,hr,fun q _ nq=>H q trivial nq⟩
    exact False.elim (conn _ _ ((relOpen_iff_boxOpenIn _ _).mpr hpos) ((relOpen_iff_boxOpenIn _ _).mpr hneg)
      (fun p _=>Classical.em (a.has p)) (fun _ _ u v=>v u) p q pa qa ph e)

theorem component_own_point (B : PlaneSet) (p : Point R) (h : B p) :
    ConnectedComponent B p p := by
  let C : PlaneSet := fun q=>q=p
  have connected : Connected C := by
    intro U V hu hv cover disj a b ha hb ua vb
    have e : a=b := ha.trans hb.symm
    exact disj a ha ua (e.symm ▸ vb)
  exact ⟨C,connected,fun q e=>e.symm ▸ h,rfl,rfl⟩

theorem edge_has_unique_carrier (L : List Carrier) (M : List (Point R)) (anchor : Point R)
    (E : PlaneSet) (h : boundaryEdgeOf (regularBoundary L M anchor) E) :
    ∃ a,a∈L ∧ (∀ p,E p→a.has p) ∧ ∃ p,E p ∧ regularBoundary L M anchor p := by
  obtain ⟨p,hp,H⟩ := h
  obtain ⟨_,a,am,ap,_⟩ := hp.1
  exact ⟨a,am,fun q hq=>carrier_constant_on_regular_component L M _
    (fun _ z=>z.1) a am p q ((H q).mp hq) ap,p,(H p).mpr (component_own_point _ p hp),hp⟩

def supports (L : List Carrier) (M : List (Point R)) (anchor : Point R) (a : Carrier) : Prop :=
  a∈L ∧ ∃ p,regularBoundary L M anchor p∧a.has p

theorem two_edges_controls_supports (L : List Carrier) (M : List (Point R)) (anchor : Point R)
    (h : twoBoundaryEdges (regularBoundary L M anchor)) :
    ∃ a b, supports L M anchor a ∧ supports L M anchor b ∧
      (∀ c,supports L M anchor c→c=a∨c=b) ∧
      (∀ p,onFrontier (ConnectedComponent (away L) anchor) p→a.has p∨b.has p) := by
  obtain ⟨E,F,_,he,hf,H⟩ := h
  obtain ⟨a,am,aAll,p,pe,pb⟩ := edge_has_unique_carrier L M anchor E he
  obtain ⟨b,bm,bAll,q,qf,qb⟩ := edge_has_unique_carrier L M anchor F hf
  have regCover : ∀ x,regularBoundary L M anchor x→a.has x∨b.has x := by
    intro x xr
    let D := ConnectedComponent (regularBoundary L M anchor) x
    have edge : boundaryEdgeOf (regularBoundary L M anchor) D := ⟨x,xr,fun _=>Iff.rfl⟩
    have hx : D x := component_own_point _ x xr
    rcases H D edge with ee|ff
    · exact Or.inl (aAll x (ee ▸ hx))
    · exact Or.inr (bAll x (ff ▸ hx))
  refine ⟨a,b,⟨am,p,pb,aAll p pe⟩,⟨bm,q,qb,bAll q qf⟩,?_,?_⟩
  · rintro c ⟨cm,x,xr,ch⟩
    exact (regCover x xr).elim
      (fun za=>Or.inl (regular_unique xr.1 cm am ch za))
      (fun zb=>Or.inr (regular_unique xr.1 cm bm ch zb))
  · have closed : BoxOpenIn (fun _=>True) (fun p=>¬(a.has p∨b.has p)) := by
      intro x _ nx
      obtain ⟨u,up,U⟩ := circle_complement_open a x trivial (fun h=>nx (Or.inl h))
      obtain ⟨v,vp,V⟩ := circle_complement_open b x trivial (fun h=>nx (Or.inr h))
      obtain ⟨w,wp,wu,wv⟩ := radius_refine u v up vp
      exact ⟨w,wp,fun q _ near hq=>hq.elim (U q trivial (by unfold Near at *;grind))
        (V q trivial (by unfold Near at *;grind))⟩
    exact closed_contains_frontier _ _ _
      (circle_face_dense_regular L M anchor) closed (fun p r f=>regCover p ⟨r,f⟩)

#print axioms two_edges_controls_supports
end A359AllOrder
