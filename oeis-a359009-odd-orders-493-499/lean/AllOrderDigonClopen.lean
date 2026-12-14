import BoxTopology

namespace A359AllOrder
open A359Topology AwgnCompletion IntCap
local notation "R" => RatCompletion

theorem contained_component_of_frontier_disjoint
    (A S : PlaneSet) (hopen : BoxOpenIn (fun _ => True) A)
    (hfront : ∀ q, BoxClosure A q → ¬ A q → ¬ S q)
    (p q : Point R) (ha : A p) (hc : ConnectedComponent S p q) :
    A q := by
  classical
  by_cases hq : A q
  · exact hq
  · obtain ⟨K,hK,KS,Kp,Kq⟩ := hc
    have pos : BoxOpenIn K A := by
      intro a _ ha
      obtain ⟨e,he,H⟩ := hopen a trivial ha
      exact ⟨e,he,fun x _ near => H x trivial near⟩
    have neg : BoxOpenIn K (fun a => ¬ A a) := by
      intro a ka ha
      have ne : ¬ BoxClosure A a := fun z => hfront a z ha (KS a ka)
      by_cases ex : ∃ e : R, 0<e ∧ ∀ x,K x→Near a x e→¬ A x
      · exact ex
      · exfalso
        apply ne
        intro e ep
        by_cases u : ∃ x,A x ∧ Near a x e
        · exact u
        · exact False.elim (ex ⟨e,ep,fun x _ near hx => u ⟨x,hx,near⟩⟩)
    exact False.elim (hK A (fun a=>¬A a)
      ((relOpen_iff_boxOpenIn _ _).mpr pos) ((relOpen_iff_boxOpenIn _ _).mpr neg)
      (fun a _=>Classical.em (A a)) (fun a _ a1 a2=>a2 a1) p q Kp Kq ha hq)

#print axioms contained_component_of_frontier_disjoint
end A359AllOrder
