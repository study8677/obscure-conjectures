import AllOrderDigonBoundaryEdges
namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing AwgnCompletion IntCap A359Topology
local notation "R" => RatCompletion

theorem closure_scalar_sign_reached (S : PlaneSet) (f : Point R→R) (hf : ScalarContinuous f)
    (a : Point R) (aC : BoxClosure S a) (aP : 0<f a) : ∃ c,S c ∧ 0<f c := by
  have op := (relOpen_iff_boxOpenIn _ _).mp (positive_open (fun _=>True) f hf)
  obtain ⟨e,he,H⟩ := op a trivial aP
  obtain ⟨c,cc,nc⟩ := aC e he
  exact ⟨c,cc,H c trivial nc⟩

theorem closure_scalar_neg_reached (S : PlaneSet) (f : Point R→R) (hf : ScalarContinuous f)
    (a : Point R) (aC : BoxClosure S a) (aP : f a<0) : ∃ c,S c ∧ f c<0 := by
  have op := (relOpen_iff_boxOpenIn _ _).mp (negative_open (fun _=>True) f hf)
  obtain ⟨e,he,H⟩ := op a trivial aP
  obtain ⟨c,cc,nc⟩ := aC e he
  exact ⟨c,cc,H c trivial nc⟩

theorem scalar_opposite_signs_force_zero_connected_closure
    (S : PlaneSet) (f : Point R→R) (hf : ScalarContinuous f) (con : Connected S)
    (p q : Point R) (cp : BoxClosure S p) (cq : BoxClosure S q)
    (hp : f p<0) (hq : 0<f q) : ∃ w,S w ∧ f w=0 := by
  obtain ⟨a,am,an⟩ := closure_scalar_neg_reached S f hf p cp hp
  obtain ⟨b,bm,bp⟩ := closure_scalar_sign_reached S f hf q cq hq
  classical
  apply Classical.byContradiction
  intro h
  have bn := connected_neg_rigid S f con hf (fun w wm wz=>h ⟨w,wm,wz⟩) a b am bm an
  grind only

theorem no_regular_connected_set_between_separated_endpoints
    (L : List Carrier) (M : List (Point R)) (a b : Carrier)
    (am : a∈L) (bm : b∈L) (ab : a≠b) (S : PlaneSet) (sc : Connected S)
    (ha : ∀ x,S x→a.has x) (reg : ∀ x,S x→regular L M x)
    (p q : Point R) (pc : BoxClosure S p) (qc : BoxClosure S q)
    (hp : b.power p<0) (hq : 0<b.power q) : False := by
  obtain ⟨w,ws,hw⟩ := scalar_opposite_signs_force_zero_connected_closure _ _
    (circlePower_cont b.center b.rsq) sc p q pc qc hp hq
  exact ab (regular_unique (reg w ws) am bm (ha w ws) hw)

#print axioms no_regular_connected_set_between_separated_endpoints
end A359AllOrder
