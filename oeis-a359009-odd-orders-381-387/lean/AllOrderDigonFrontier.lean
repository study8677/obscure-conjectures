import AllOrderDigonPunctured

namespace A359AllOrder
open Lean.Grind IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion

def onFrontier (A : PlaneSet) (p : Point R) : Prop := BoxClosure A p ∧ ¬ A p

theorem in_component_in_set {S : PlaneSet} {p q : Point R}
    (h : ConnectedComponent S p q) : S q := by
  obtain ⟨A,_,hA,_,hq⟩ := h
  exact hA q hq

theorem box_connected (p : Point R) (e : R) : Connected (fun q=>Near p q e) := by
  apply connected_if_closed_under_mix
  intro a b ha hb t l u
  exact near_mix p a b e t l u ha hb

theorem component_set_open (S : PlaneSet) (hS : BoxOpenIn (fun _=>True) S) (a : Point R) :
    BoxOpenIn (fun _=>True) (ConnectedComponent S a) := by
  intro p _ hp
  have ps := in_component_in_set hp
  obtain ⟨e,he,hbox⟩ := hS p trivial ps
  refine ⟨e,he,?_⟩
  intro q _ hq
  have pin : Near p p e := by grind [Near]
  have pq : ConnectedComponent S p q :=
    ⟨fun x=>Near p x e,box_connected p e,fun x hx=>hbox x trivial hx,pin,hq⟩
  exact component_trans hp pq

theorem component_frontier_not_in_open_set (S : PlaneSet)
    (hS : BoxOpenIn (fun _=>True) S) (a p : Point R)
    (hp : onFrontier (ConnectedComponent S a) p) : ¬ S p := by
  intro ps
  obtain ⟨e,he,hbox⟩ := hS p trivial ps
  obtain ⟨q,aq,near⟩ := hp.1 e he
  have pin : Near p p e := by grind [Near]
  exact hp.2 (component_trans aq
    ⟨fun x=>Near p x e,box_connected p e,fun x hx=>hbox x trivial hx,near,pin⟩)

theorem radius_refine (a b : R) (ha : 0<a) (hb : 0<b) : ∃ e : R,0<e ∧ e≤a ∧ e≤b := by
  by_cases h : a≤b
  · exact ⟨a,ha,by grind,h⟩
  · exact ⟨b,hb,by grind,by grind⟩

theorem dense_regular_frontier
    (A G Regular : PlaneSet) (hA : BoxOpenIn (fun _=>True) A)
    (hdisj : ∀ p,G p→¬ A p)
    (hfront : ∀ p,onFrontier A p→G p)
    (hnonis : ∀ p,G p→∀ e : R,0<e→∃ q,puncturedBox p e q ∧ G q)
    (hlocal : ∀ p,G p→∃ e : R,0<e ∧ ∀ q,puncturedBox p e q→G q→Regular q)
    (p : Point R) (hp : onFrontier A p) :
    BoxClosure (fun q=>Regular q ∧ onFrontier A q) p := by
  intro e he
  obtain ⟨d,hd,hreg⟩ := hlocal p (hfront p hp)
  obtain ⟨s,hs,hse,hsd⟩ := radius_refine e d he hd
  obtain ⟨b,bnear,bG⟩ := hnonis p (hfront p hp) s hs
  obtain ⟨q,qnear,qcl,qnot⟩ := frontier_not_isolated A p s hs hA hp.1 hp.2
    ⟨b,bnear,hdisj b bG⟩
  have hq : onFrontier A q := ⟨qcl,qnot⟩
  have qG := hfront q hq
  have nr : Near p q s := qnear.1
  have v : puncturedBox p d q := ⟨by unfold Near at *;grind,qnear.2⟩
  exact ⟨q,⟨hreg q v qG,hq⟩,by unfold Near at *;grind⟩

theorem closed_contains_frontier
    (A Regular C : PlaneSet)
    (hdense : ∀ p,onFrontier A p→BoxClosure (fun q=>Regular q∧onFrontier A q) p)
    (hclosed : BoxOpenIn (fun _=>True) (fun p=>¬ C p))
    (hcover : ∀ p,Regular p→onFrontier A p→C p) (p : Point R) (pA : onFrontier A p) : C p := by
  classical
  by_cases h : C p
  · exact h
  · exfalso
    obtain ⟨e,he,box⟩ := hclosed p trivial h
    obtain ⟨q,⟨r,f⟩,near⟩ := hdense p pA e he
    exact box q trivial near (hcover q r f)

#print axioms component_set_open
#print axioms dense_regular_frontier
#print axioms closed_contains_frontier
end A359AllOrder
