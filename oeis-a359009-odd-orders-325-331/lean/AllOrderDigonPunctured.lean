import AllOrderDigonOuterBox

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion

theorem scalar_mix_lt (a b r t : R) (l : 0≤t) (u : t≤1)
    (ha : a<r) (hb : b<r) : (1-t)*a+t*b<r := by
  by_cases z : t=0
  · grind
  have q := mul_nonneg (show 0≤1-t by grind) (show 0≤r-a by grind)
  have w := mul_pos (show 0<t by grind) (show 0<r-b by grind)
  grind

theorem scalar_lt_mix (a b r t : R) (l : 0≤t) (u : t≤1)
    (ha : r<a) (hb : r<b) : r<(1-t)*a+t*b := by
  have ins := scalar_mix_lt (-a) (-b) (-r) t l u (by grind) (by grind)
  grind

theorem near_mix (p a b : Point R) (e t : R) (l : 0≤t) (u : t≤1)
    (ha : Near p a e) (hb : Near p b e) : Near p (mix a b t) e := by
  have x₀ := scalar_mix_lt a.x b.x (p.x+e) t l u (by have := ha.1;grind) (by have := hb.1;grind)
  have x₁ := scalar_lt_mix a.x b.x (p.x-e) t l u (by have := ha.2.1;grind) (by have := hb.2.1;grind)
  have y₀ := scalar_mix_lt a.y b.y (p.y+e) t l u (by have := ha.2.2.1;grind) (by have := hb.2.2.1;grind)
  have y₁ := scalar_lt_mix a.y b.y (p.y-e) t l u (by have := ha.2.2.2;grind) (by have := hb.2.2.2;grind)
  grind [Near,mix,scale,Point.add]

def puncturedBox (p : Point R) (e : R) : PlaneSet := fun q=>Near p q e ∧ q≠p

theorem puncturedBox_connected (p : Point R) (e : R) (he : 0<e) : Connected (puncturedBox p e) := by
  let X : PlaneSet := fun q=>Near p q e ∧ p.x<q.x
  let Y : PlaneSet := fun q=>Near p q e ∧ p.y<q.y
  let W : PlaneSet := fun q=>Near p q e ∧ q.x<p.x
  let Z : PlaneSet := fun q=>Near p q e ∧ q.y<p.y
  have hX : Connected X := by
    apply connected_if_closed_under_mix
    intro a b ha hb t l u
    exact ⟨near_mix p a b e t l u ha.1 hb.1,scalar_lt_mix a.x b.x p.x t l u ha.2 hb.2⟩
  have hY : Connected Y := by
    apply connected_if_closed_under_mix
    intro a b ha hb t l u
    exact ⟨near_mix p a b e t l u ha.1 hb.1,scalar_lt_mix a.y b.y p.y t l u ha.2 hb.2⟩
  have hW : Connected W := by
    apply connected_if_closed_under_mix
    intro a b ha hb t l u
    exact ⟨near_mix p a b e t l u ha.1 hb.1,scalar_mix_lt a.x b.x p.x t l u ha.2 hb.2⟩
  have hZ : Connected Z := by
    apply connected_if_closed_under_mix
    intro a b ha hb t l u
    exact ⟨near_mix p a b e t l u ha.1 hb.1,scalar_mix_lt a.y b.y p.y t l u ha.2 hb.2⟩
  have ex : 0<e/2 := by grind
  have ey : e/2<e := by grind
  have g₁ : Connected (fun q=>X q∨Y q) :=
    connected_union_at _ _ hX hY ⟨p.x+e/2,p.y+e/2⟩ (by grind [Near]) (by grind [Near])
  have g₂ : Connected (fun q=>(X q∨Y q)∨W q) :=
    connected_union_at _ _ g₁ hW ⟨p.x-e/2,p.y+e/2⟩ (Or.inr (by grind [Near])) (by grind [Near])
  have g₃ : Connected (fun q=>((X q∨Y q)∨W q)∨Z q) :=
    connected_union_at _ _ g₂ hZ ⟨p.x+e/2,p.y-e/2⟩
      (Or.inl (Or.inl (by grind [Near]))) (by grind [Near])
  have E : puncturedBox p e=(fun q=>((X q∨Y q)∨W q)∨Z q) := by
    funext q
    apply propext
    unfold puncturedBox X Y W Z
    cases p
    cases q
    grind
  rw [E]
  exact g₃

theorem frontier_not_isolated
    (A : PlaneSet) (p : Point R) (e : R) (he : 0<e)
    (ho : BoxOpenIn (fun _=>True) A)
    (hp : BoxClosure A p) (hn : ¬ A p)
    (outside : ∃ q,puncturedBox p e q ∧ ¬ A q) :
    ∃ q,puncturedBox p e q ∧ BoxClosure A q ∧ ¬ A q := by
  classical
  obtain ⟨a,ha,near⟩ := hp e he
  obtain ⟨b,hb,bnot⟩ := outside
  by_cases h : ∃ q,puncturedBox p e q ∧ BoxClosure A q ∧ ¬ A q
  · exact h
  · exfalso
    have hsub : ∀ q, BoxClosure A q → ¬ A q → ¬ puncturedBox p e q :=
      fun q cl nq ins=>h ⟨q,ins,cl,nq⟩
    have hpart : puncturedBox p e a := ⟨near,fun eq=>hn (eq ▸ ha)⟩
    have conn : ConnectedComponent (puncturedBox p e) a b :=
      ⟨_,puncturedBox_connected p e he,fun _ u=>u,hpart,hb⟩
    exact bnot (contained_component_of_frontier_disjoint A _ ho hsub a b ha conn)

#print axioms puncturedBox_connected
#print axioms frontier_not_isolated
end A359AllOrder
