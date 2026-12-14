import CrescentArcComponents

namespace A359Topology
open Lean.Grind AwgnCompletion A359IVT IntCap
local notation "R" => RatCompletion

def PathEdgeOf (S E : Point R → Prop) : Prop :=
  ∃ a, S a ∧ ∀ p, E p ↔ PathIn S a p

def CapData.onFrontier (c : CapData) (p : Point R) : Prop :=
  SeqClosure c.inside p ∧ ¬c.inside p

theorem path_refl (S : Point R → Prop) (a : Point R) (h : S a) : PathIn S a a :=
  ⟨fun _ => a,⟨cont_const _,cont_const _⟩,rfl,rfl,fun _ _ _=>h⟩

theorem smallArc_frontier (c : CapData) (hc : Admissible c) (p : Point R)
    (h : c.smallArc p) : c.onFrontier p ∧ c.insideClosed p := by
  obtain ⟨a,b⟩ := small_boundary_signs c hc p h
  unfold CapData.powerSmall at a
  unfold CapData.powerLarge at b
  have hc' : c.insideClosed p := ⟨by grind,by grind⟩
  refine ⟨⟨(crescent_closure c hc p).mpr hc',?_⟩,hc'⟩
  intro e
  have := e.1
  grind

theorem largeArc_frontier (c : CapData) (hc : Admissible c) (p : Point R)
    (h : c.largeArc p) : c.onFrontier p ∧ c.insideClosed p := by
  obtain ⟨a,b⟩ := large_boundary_signs c hc p h
  unfold CapData.powerLarge at a
  unfold CapData.powerSmall at b
  have hc' : c.insideClosed p := ⟨by grind,by grind⟩
  refine ⟨⟨(crescent_closure c hc p).mpr hc',?_⟩,hc'⟩
  intro e
  have := e.2
  grind

theorem frontier_regular_iff (c : CapData) (hc : Admissible c) (g : Point R → R)
    (clear : ∀ p,c.insideClosed p→g p≠0) (p : Point R) :
    c.onFrontier p ∧ c.broadRegular g p ↔ c.smallArc p ∨ c.largeArc p := by
  constructor
  · intro h
    rcases closed_no_interior_classify c hc p ((crescent_closure c hc p).mp h.1.1) h.1.2 with a|b|k
    · exact Or.inl a
    · exact Or.inr b
    · have e := corner_powers c p k
      rcases h.2 with h|h|h <;> grind
  · intro h
    rcases h with h|h
    · obtain ⟨f,cl⟩ := smallArc_frontier c hc p h
      have a := small_boundary_signs c hc p h
      exact ⟨f,Or.inl ⟨a.1,by grind,clear p cl⟩⟩
    · obtain ⟨f,cl⟩ := largeArc_frontier c hc p h
      have a := large_boundary_signs c hc p h
      exact ⟨f,Or.inr (Or.inl ⟨by grind,a.1,clear p cl⟩)⟩

theorem exactly_two_boundary_paths (c : CapData) (hc : Admissible c) (g : Point R → R)
    (cg : ∀ P, SegmentContinuous P → SeqContinuous (fun t=>g (P t)))
    (clear : ∀ p,c.insideClosed p→g p≠0) :
    PathEdgeOf (c.broadRegular g) c.smallArc ∧
      PathEdgeOf (c.broadRegular g) c.largeArc ∧
      c.smallArc ≠ c.largeArc ∧
      ∀ E, PathEdgeOf (c.broadRegular g) E →
        (∀ p, E p → c.onFrontier p) → E=c.smallArc ∨ E=c.largeArc := by
  let p₁ : Point R := ⟨c.left 0,0⟩
  let p₂ : Point R := ⟨c.right 0,0⟩
  have hp₁ : c.smallArc p₁ := ⟨by have := hc.hpos;grind,rfl⟩
  have hp₂ : c.largeArc p₂ := ⟨by have := hc.hpos;grind,rfl⟩
  have hreg₁ : c.broadRegular g p₁ := ((frontier_regular_iff c hc g clear p₁).mpr (Or.inl hp₁)).2
  have hreg₂ : c.broadRegular g p₂ := ((frontier_regular_iff c hc g clear p₂).mpr (Or.inr hp₂)).2
  refine ⟨⟨p₁,hreg₁,fun q => (small_arc_is_edge c hc g cg clear p₁ q hp₁).symm⟩,
    ⟨p₂,hreg₂,fun q => (large_arc_is_edge c hc g cg clear p₂ q hp₂).symm⟩,?_,?_⟩
  · intro h
    have e : c.largeArc p₁ := h ▸ hp₁
    have l := small_boundary_signs c hc p₁ hp₁
    have r := large_boundary_signs c hc p₁ e
    grind
  · intro E hE hF
    obtain ⟨p,hreg,eq⟩ := hE
    have ep := (eq p).mpr (path_refl (c.broadRegular g) p hreg)
    rcases (frontier_regular_iff c hc g clear p).mp ⟨hF p ep,hreg⟩ with a|b
    · exact Or.inl (funext fun q => propext ((eq q).trans (small_arc_is_edge c hc g cg clear p q a)))
    · exact Or.inr (funext fun q => propext ((eq q).trans (large_arc_is_edge c hc g cg clear p q b)))

#print axioms exactly_two_boundary_paths
end A359Topology
