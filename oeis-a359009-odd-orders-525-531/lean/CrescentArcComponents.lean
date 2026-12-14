import CrescentArcBoundary

namespace A359Topology
open AwgnCompletion A359IVT Lean.Grind IntCap
local notation "R" => RatCompletion

theorem corner_powers (c : CapData) (v : Point R) (hv : c.corners v) :
    c.powerSmall v=0 ∧ c.powerLarge v=0 := by
  have e := cut_power_difference c v.x v.y
  have y := hv.1
  have x := hv.2
  unfold CapData.h2 at y
  unfold CapData.powerSmall CapData.powerLarge
  grind

theorem smallArc_iff (c : CapData) (hc : Admissible c) (v : Point R) :
    c.smallArc v ↔ c.powerSmall v=0 ∧ 0<c.powerLarge v := by
  refine ⟨small_boundary_signs c hc v,?_⟩
  intro H
  have closed : c.insideClosed v := by
    unfold CapData.insideClosed
    unfold CapData.powerSmall CapData.powerLarge at H
    grind
  have notin : ¬c.inside v := by unfold CapData.inside;have q := H.1;unfold CapData.powerSmall at q;grind
  rcases closed_no_interior_classify c hc v closed notin with h|h|h
  · exact h
  · have g := large_boundary_signs c hc v h
    grind
  · have g := corner_powers c v h
    grind

theorem largeArc_iff (c : CapData) (hc : Admissible c) (v : Point R) :
    c.largeArc v ↔ c.powerLarge v=0 ∧ c.powerSmall v<0 := by
  refine ⟨large_boundary_signs c hc v,?_⟩
  intro H
  have closed : c.insideClosed v := by
    unfold CapData.insideClosed
    unfold CapData.powerSmall CapData.powerLarge at H
    grind
  have notin : ¬c.inside v := by unfold CapData.inside;have q := H.1;unfold CapData.powerLarge at q;grind
  rcases closed_no_interior_classify c hc v closed notin with h|h|h
  · have g := small_boundary_signs c hc v h
    grind
  · exact h
  · have g := corner_powers c v h
    grind

def CapData.broadRegular (c : CapData) (g : Point R → R) (v : Point R) : Prop :=
  (c.powerSmall v=0 ∧ c.powerLarge v≠0 ∧ g v≠0) ∨
  (c.powerSmall v≠0 ∧ c.powerLarge v=0 ∧ g v≠0) ∨
  (c.powerSmall v≠0 ∧ c.powerLarge v≠0 ∧ g v=0)

theorem sq_pos_of_ne {z : R} (h : z≠0) : 0<z*z := by
  by_cases p : 0<z
  · exact AwgnFieldToolkit.mul_pos p p
  · have q := AwgnFieldToolkit.mul_pos (show 0< -z by grind) (show 0< -z by grind)
    grind

theorem exclusive_zero_rigid (f g : R → R) (cf : SeqContinuous f) (cg : SeqContinuous g)
    (H : ∀ t, 0≤t → t≤1 → (f t=0 ∧ g t≠0) ∨ (f t≠0 ∧ g t=0))
    (hf : f 0=0) (t : R) (ht : 0≤t) (hu : t≤1) : f t=0 := by
  let h := fun u=>f u*f u-g u*g u
  have C : SeqContinuous h := cont_sub (cont_mul cf cf) (cont_mul cg cg)
  have h0 : h 0<0 := by
    have p : g 0≠0 := by rcases H 0 (by grind) (by grind) with a|b <;> grind
    have q := sq_pos_of_ne p
    dsimp [h];rw [hf];grind
  by_cases he : f t=0
  · exact he
  · have gt : g t=0 := by rcases H t ht hu with a|b <;> grind
    have h1 : 0<h t := by have q := sq_pos_of_ne he;dsimp [h];grind
    obtain ⟨v,vl,vu,z⟩ := ivt h 0 t C ht (by grind) (by grind)
    have vp : v≤1 := AwgnFieldToolkit.le_trans vu hu
    rcases H v vl vp with a|b
    · have q := sq_pos_of_ne a.2
      dsimp [h] at z
      grind
    · have q := sq_pos_of_ne b.1
      dsimp [h] at z
      grind

theorem broken_zero_labels (x y g : R)
    (h : (x=0 ∧ y≠0 ∧ g≠0) ∨ (x≠0 ∧ y=0 ∧ g≠0) ∨ (x≠0 ∧ y≠0 ∧ g=0)) :
    (x=0 ∧ y*g≠0) ∨ (x≠0 ∧ y*g=0) := by
  rcases h with a|b|c <;> grind

theorem small_arc_is_edge (c : CapData) (hc : Admissible c) (g : Point R → R)
    (cg : ∀ P, SegmentContinuous P → SeqContinuous (fun t=>g (P t)))
    (clear : ∀ p,c.insideClosed p→g p≠0)
    (p q : Point R) (hp : c.smallArc p) :
    PathIn (c.broadRegular g) p q ↔ c.smallArc q := by
  constructor
  · rintro ⟨P,pc,p0,p1,path⟩
    let f := fun t=>c.powerSmall (P t)
    let h := fun t=>c.powerLarge (P t)
    have z : f 0=0 := by dsimp [f];rw [p0];exact (small_boundary_signs c hc p hp).1
    have all : ∀ t, 0≤t → t≤1 → f t=0 := fun t ht hu =>
      exclusive_zero_rigid f (fun u=>h u*g (P u))
        (small_power_cont c P pc) (cont_mul (large_power_cont c P pc) (cg P pc))
        (fun u h₀ h₁ => broken_zero_labels _ _ _ (path u h₀ h₁))
        z t ht hu
    have pos := pos_end_of_path h (large_power_cont c P pc)
      (by dsimp [h];rw [p0];exact (small_boundary_signs c hc p hp).2)
      (fun t ht hu => by
        have e := all t ht hu
        rcases path t ht hu with h|h|h <;> exact (by dsimp [f] at e;dsimp [h];grind))
    apply (smallArc_iff c hc q).mpr
    have last := all 1 (by grind) (by grind)
    dsimp [f] at last
    dsimp [h] at pos
    rw [p1] at last pos
    exact ⟨last,pos⟩
  · intro hq
    obtain ⟨P,pc,p0,p1,H⟩ := left_arc_path c p q hp hq
    refine ⟨P,pc,p0,p1,?_⟩
    intro t ht hu
    have e := small_boundary_signs c hc _ (H t ht hu)
    have cc : c.insideClosed (P t) := by
      unfold CapData.insideClosed
      unfold CapData.powerSmall CapData.powerLarge at e
      grind
    exact Or.inl ⟨e.1,by grind,clear _ cc⟩

theorem large_arc_is_edge (c : CapData) (hc : Admissible c) (g : Point R → R)
    (cg : ∀ P, SegmentContinuous P → SeqContinuous (fun t=>g (P t)))
    (clear : ∀ p,c.insideClosed p→g p≠0)
    (p q : Point R) (hp : c.largeArc p) :
    PathIn (c.broadRegular g) p q ↔ c.largeArc q := by
  constructor
  · rintro ⟨P,pc,p0,p1,path⟩
    let f := fun t=>c.powerLarge (P t)
    let h := fun t=>c.powerSmall (P t)
    have z : f 0=0 := by dsimp [f];rw [p0];exact (large_boundary_signs c hc p hp).1
    have all : ∀ t, 0≤t → t≤1 → f t=0 := fun t ht hu =>
      exclusive_zero_rigid f (fun u=>h u*g (P u))
        (large_power_cont c P pc) (cont_mul (small_power_cont c P pc) (cg P pc))
        (fun u h₀ h₁ => broken_zero_labels _ _ _ (by
          rcases path u h₀ h₁ with h|h|h
          · exact Or.inr (Or.inl ⟨h.2.1,h.1,h.2.2⟩)
          · exact Or.inl ⟨h.2.1,h.1,h.2.2⟩
          · exact Or.inr (Or.inr ⟨h.2.1,h.1,h.2.2⟩)))
        z t ht hu
    have pos := neg_end_of_path h (small_power_cont c P pc)
      (by dsimp [h];rw [p0];exact (large_boundary_signs c hc p hp).2)
      (fun t ht hu => by
        have e := all t ht hu
        rcases path t ht hu with h|h|h <;> exact (by dsimp [f] at e;dsimp [h];grind))
    apply (largeArc_iff c hc q).mpr
    have last := all 1 (by grind) (by grind)
    dsimp [f] at last
    dsimp [h] at pos
    rw [p1] at last pos
    exact ⟨last,pos⟩
  · intro hq
    obtain ⟨P,pc,p0,p1,H⟩ := right_arc_path c p q hp hq
    refine ⟨P,pc,p0,p1,?_⟩
    intro t ht hu
    have e := large_boundary_signs c hc _ (H t ht hu)
    have cc : c.insideClosed (P t) := by
      unfold CapData.insideClosed
      unfold CapData.powerSmall CapData.powerLarge at e
      grind
    exact Or.inr (Or.inl ⟨by grind,e.1,clear _ cc⟩)

#print axioms small_arc_is_edge
#print axioms large_arc_is_edge
end A359Topology
