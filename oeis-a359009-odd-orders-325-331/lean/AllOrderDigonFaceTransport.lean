import AllOrderDigonAction

namespace A359AllOrder
open Lean.Grind AwgnCompletion IntCap A359Topology
local notation "R" => RatCompletion

def turnImage (u : Point R) (S : PlaneSet) : PlaneSet := fun q=>S (turn (conj u) q)

theorem turnImage_at (u p : Point R) (S : PlaneSet) (h : u.normSq=1) :
    turnImage u S (turn u p) ↔ S p := by unfold turnImage; rw [turn_undo u p h]

theorem turnImage_cancel (u : Point R) (h : u.normSq=1) (S : PlaneSet) :
    turnImage u (turnImage (conj u) S)=S := by
  funext p
  unfold turnImage
  rw [conj_twice,turn_surj u p h]

theorem turnImage_injective (u : Point R) (h : u.normSq=1) : Function.Injective (turnImage u) := by
  intro A B e
  have E := congrArg (turnImage (conj u)) e
  have cA := turnImage_cancel (conj u) (by rw [conj_norm,h]) A
  have cB := turnImage_cancel (conj u) (by rw [conj_norm,h]) B
  rw [conj_twice] at cA cB
  rwa [cA,cB] at E

theorem between_component_forward (A B : PlaneSet) (u : Point R) (hu : u.normSq=1)
    (h : ∀ p,B (turn u p)↔A p) (p q : Point R) (e : ConnectedComponent A p q) :
    ConnectedComponent B (turn u p) (turn u q) := by
  obtain ⟨S,sc,sa,sp,sq⟩ := e
  refine ⟨turnImage u S,turn_connected S u hu sc,?_,(turnImage_at u p S hu).mpr sp,(turnImage_at u q S hu).mpr sq⟩
  intro x sx
  have z := (h (turn (conj u) x)).mpr (sa _ sx)
  rwa [turn_surj u x hu] at z

theorem between_component_iff (A B : PlaneSet) (u : Point R) (hu : u.normSq=1)
    (h : ∀ p,B (turn u p)↔A p) (p q : Point R) :
    ConnectedComponent B (turn u p) (turn u q) ↔ ConnectedComponent A p q := by
  refine ⟨?_,between_component_forward A B u hu h p q⟩
  intro d
  have rev (x : Point R) : A (turn (conj u) x)↔B x := by
    have e := h (turn (conj u) x)
    rw [turn_surj u x hu] at e
    exact e.symm
  have z := between_component_forward B A (conj u) (by rw [conj_norm,hu]) rev _ _ d
  rwa [turn_undo u p hu,turn_undo u q hu] at z

theorem RotationOf.frontier_image {L M u} (h : RotationOf L M u) (anchor p : Point R)
    (f : onFrontier (ConnectedComponent (away L) anchor) p) :
    onFrontier (ConnectedComponent (away L) (turn u anchor)) (turn u p) := by
  have e : (fun q=>ConnectedComponent (away L) anchor (turn (conj u) q)) =
      ConnectedComponent (away L) (turn u anchor) := by
    funext q
    apply propext
    have E := turn_component_iff (away L) u h.unit h.away_iff anchor (turn (conj u) q)
    rw [turn_surj u q h.unit] at E
    exact E.symm
  have fc := turn_closure _ u p h.unit f.1
  rw [e] at fc
  exact ⟨fc,fun q=>f.2 ((turn_component_iff _ _ h.unit h.away_iff _ _).mp q)⟩

theorem RotationOf.boundary_image_iff {L M u} (h : RotationOf L M u) (anchor p : Point R) :
    regularBoundary L M (turn u anchor) (turn u p)↔regularBoundary L M anchor p := by
  constructor
  · rintro ⟨regp,F⟩
    have a := h.reverse.regular_forward _ regp
    have b := h.reverse.frontier_image _ _ F
    rw [turn_undo u p h.unit,turn_undo u anchor h.unit] at b
    rw [turn_undo u p h.unit] at a
    exact ⟨a,b⟩
  · rintro ⟨regp,F⟩
    exact ⟨h.regular_forward p regp,h.frontier_image anchor p F⟩

theorem edge_turn_image (A B : PlaneSet) (u : Point R) (hu : u.normSq=1)
    (h : ∀ p,B (turn u p)↔A p) (E : PlaneSet) (e : boundaryEdgeOf A E) :
    boundaryEdgeOf B (turnImage u E) := by
  obtain ⟨p,pa,H⟩ := e
  refine ⟨turn u p,(h p).mpr pa,?_⟩
  intro q
  have Z := between_component_iff A B u hu h p (turn (conj u) q)
  rw [turn_surj u q hu] at Z
  exact (H _).trans Z.symm

theorem two_edges_turn_image (A B : PlaneSet) (u : Point R) (hu : u.normSq=1)
    (h : ∀ p,B (turn u p)↔A p) (e : twoBoundaryEdges A) : twoBoundaryEdges B := by
  obtain ⟨E,F,EF,ee,ff,ex⟩ := e
  refine ⟨turnImage u E,turnImage u F,fun z=>EF (turnImage_injective u hu z),
    edge_turn_image A B u hu h _ ee,edge_turn_image A B u hu h _ ff,?_⟩
  intro G g
  have prev (p : Point R) : A (turn (conj u) p)↔B p := by
    have q := h (turn (conj u) p)
    rw [turn_surj u p hu] at q
    exact q.symm
  have G0 := edge_turn_image B A (conj u) (by rw [conj_norm,hu]) prev _ g
  rcases ex _ G0 with a|b
  · exact Or.inl ((turnImage_cancel u hu G).symm.trans (congrArg (turnImage u) a))
  · exact Or.inr ((turnImage_cancel u hu G).symm.trans (congrArg (turnImage u) b))

theorem RotationOf.digon_forward {L M u} (h : RotationOf L M u) (anchor : Point R)
    (e : twoBoundaryEdges (regularBoundary L M anchor)) :
    twoBoundaryEdges (regularBoundary L M (turn u anchor)) :=
  two_edges_turn_image _ _ u h.unit (h.boundary_image_iff anchor) e

#print axioms RotationOf.digon_forward
end A359AllOrder
