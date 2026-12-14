import SideClosure1155

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 2500000

theorem regular_component_stays_front1155 (L : List Carrier) (M : List (Point R))
    (w p q : Point R) (C : ConnectedComponent (regular L M) p q)
    (hp : onFrontier (ConnectedComponent (away L) w) p) :
    onFrontier (ConnectedComponent (away L) w) q := by
  classical
  let F := ConnectedComponent (away L) w
  let G := regular L M
  let U := onFrontier F
  apply Classical.byContradiction
  intro nq
  obtain ⟨K,kc,sub,pK,qK⟩ := C
  have op : RelOpen K U := (relOpen_iff_boxOpenIn _ _).mpr (by
    intro z kz zu
    obtain ⟨e,ep,E⟩ := local_regular_front_open1155 L M w z (sub z kz) zu
    exact ⟨e,ep,fun x xk xn=>E x (sub x xk) xn⟩)
  have opp : RelOpen K (fun r=>¬U r) := (relOpen_iff_boxOpenIn _ _).mpr (by
    intro z kz zu
    have nf (a : Point R) (ha : K a) : ¬F a := by
      obtain ⟨_,P,pm,pa,_⟩ := sub a ha
      exact fun ff=>in_component_in_set ff ⟨P,pm,pa⟩
    have zo : ¬BoxClosure F z := fun c=>zu ⟨c,nf z kz⟩
    obtain ⟨e,eP,Z⟩ : ∃ e : R,0<e ∧ ∀ x,F x→¬Near z x e := by
      apply Classical.byContradiction
      intro nex
      apply zo
      intro e eP
      exact Classical.byContradiction (fun k=>nex ⟨e,eP,fun x hx nx=>k ⟨x,hx,nx⟩⟩)
    refine ⟨e/2,by grind only,fun x _ nx xu=>?_⟩
    obtain ⟨a,aF,xa⟩ := xu.1 (e/2) (by grind only)
    apply Z a aF
    unfold Near at *
    grind only)
  exact kc U (fun r=>¬U r) op opp (fun r _=>Classical.em (U r))
    (fun _ _ f g=>g f) p q pK qK hp nq

theorem edge_of_boundary_is_regular_component1155 (L : List Carrier) (M : List (Point R))
    (w : Point R) (E : PlaneSet) (edge : boundaryEdgeOf (regularBoundary L M w) E) :
    ∃ a,regularBoundary L M w a ∧ E=ConnectedComponent (regular L M) a := by
  obtain ⟨a,aw,I⟩ := edge
  refine ⟨a,aw,?_⟩
  funext q
  apply propext
  refine (I q).trans ⟨?_,?_⟩
  · intro h
    obtain ⟨K,con,sub,ak,qk⟩ := h
    exact ⟨K,con,fun z hz=>(sub z hz).1,ak,qk⟩
  · intro h
    obtain ⟨K,con,sub,ak,qk⟩ := h
    refine ⟨K,con,fun z kz=>⟨sub z kz,?_⟩,ak,qk⟩
    exact regular_component_stays_front1155 L M w a z ⟨K,con,sub,ak,kz⟩ aw.2

#print axioms edge_of_boundary_is_regular_component1155
end A359AllOrder
