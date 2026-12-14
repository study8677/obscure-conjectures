import CrescentPaths

namespace A359Topology
open AwgnCompletion A359IVT Lean.Grind
open IntCap (Point)
local notation "R" => RatCompletion

def CapData.powerSmall (c : CapData) (p : Point R) : R := p.x*p.x+p.y*p.y-c.small
def CapData.powerLarge (c : CapData) (p : Point R) : R := (p.x-c.d)*(p.x-c.d)+p.y*p.y-c.big
def CapData.off (c : CapData) (other : Point R → Prop) (p : Point R) : Prop :=
  c.powerSmall p ≠ 0 ∧ c.powerLarge p ≠ 0 ∧ ¬ other p

def CapData.insideClosed (c : CapData) (p : Point R) : Prop :=
  p.x*p.x+p.y*p.y ≤ c.small ∧ c.big ≤ (p.x-c.d)*(p.x-c.d)+p.y*p.y

theorem small_power_cont (c : CapData) (P : R → Point R) (hc : SegmentContinuous P) :
    SeqContinuous (fun t=>c.powerSmall (P t)) :=
  cont_sub (cont_add (cont_mul hc.1 hc.1) (cont_mul hc.2 hc.2)) (cont_const _)

theorem large_power_cont (c : CapData) (P : R → Point R) (hc : SegmentContinuous P) :
    SeqContinuous (fun t=>c.powerLarge (P t)) :=
  let px := cont_sub hc.1 (cont_const c.d)
  cont_sub (cont_add (cont_mul px px) (cont_mul hc.2 hc.2)) (cont_const _)

theorem neg_end_of_path (f : R → R) (cont : SeqContinuous f)
    (h0 : f 0<0) (nz : ∀ t, 0≤t → t≤1 → f t≠0) : f 1<0 := by
  by_cases h : f 1<0
  · exact h
  · obtain ⟨t,ht,htu,hz⟩ := ivt f (0:R) 1 cont (by grind) (by grind) (by grind)
    exact False.elim (nz t ht htu hz)

theorem pos_end_of_path (f : R → R) (cont : SeqContinuous f)
    (h0 : 0<f 0) (nz : ∀ t, 0≤t → t≤1 → f t≠0) : 0<f 1 := by
  have h := neg_end_of_path (fun t=> -f t) (cont_neg cont) (by grind)
    (fun t ht hu => by have := nz t ht hu;grind)
  grind

theorem component_is_crescent (c : CapData) (hc : Admissible c)
    (other : Point R → Prop)
    (clear : ∀ p, c.insideClosed p → ¬other p)
    (a b : Point R) (ha : c.inside a) :
    PathIn (c.off other) a b ↔ c.inside b := by
  constructor
  · intro h
    obtain ⟨P,pc,p0,p1,path⟩ := h
    have L := neg_end_of_path (fun t=>c.powerSmall (P t)) (small_power_cont c P pc)
      (by rw [p0];unfold CapData.powerSmall;have := ha.1;grind)
      (fun t ht hu => (path t ht hu).1)
    have U := pos_end_of_path (fun t=>c.powerLarge (P t)) (large_power_cont c P pc)
      (by rw [p0];unfold CapData.powerLarge;have := ha.2;grind)
      (fun t ht hu => (path t ht hu).2.1)
    rw [p1] at L U
    unfold CapData.inside CapData.powerSmall CapData.powerLarge at *
    grind
  · intro hb
    obtain ⟨P,H,h0,h1,ph⟩ := cap_inside_path c hc a b ha hb
    refine ⟨P,H,h0,h1,?_⟩
    intro t ht hu
    have h := ph t ht hu
    have closed : c.insideClosed (P t) := ⟨by have := h.1;grind,by have := h.2;grind⟩
    refine ⟨?_,?_,clear _ closed⟩
    · unfold CapData.powerSmall
      have := h.1
      grind
    · unfold CapData.powerLarge
      have := h.2
      grind

theorem cap_inside_nonempty (c : CapData) (hc : Admissible c) :
    ∃ p : Point R, c.inside p := by
  have hz : (0:R)*(0:R)<c.h2 := by have := hc.hpos;grind
  have h := slice_strict_nonempty c hc 0 hz
  let m := (c.left 0 + c.right 0)/2
  refine ⟨⟨m,0⟩, (strict_slice c hc m 0).mpr ⟨hz,?_,?_⟩⟩ <;>
    unfold m <;> grind

#print axioms component_is_crescent
#print axioms cap_inside_nonempty
end A359Topology
