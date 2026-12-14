import N1155ForeignClearance
import EuclideanFrame
import CrescentArcBoundary

namespace N1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
open N235 (point_ext)
open Lean.Grind Std AwgnCompletion IntCap A359Topology
attribute [local instance] Ring.intCast
local notation "R" => RatCompletion

def OtherOnChart (a v : Point R) : Prop :=
  ∃ i j : Nat, i<j ∧ j<1155 ∧ (i,j)≠(0,22) ∧ (i,j)≠(214,1153) ∧
    chordPower a i j (chartBack a v)=0

theorem cancel_chart (a v : Point R) :
    (chartBack a v).sub (centerA a) = unorient (frame a) v := by
  unfold chartBack
  have h (p q : Point R) : (p.add q).sub p = q := by
    apply point_ext <;> grind [Point.add,Point.sub]
  exact h (centerA a) (unorient (frame a) v)

theorem translate_compare (p c₁ c₂ : Point R) :
    (p.sub c₁).sub (c₂.sub c₁)=p.sub c₂ :=
  sub_sub_sub p c₁ c₂

theorem cap_clear_chart (t : R) (hl : (lowerT:R)≤t) (hu : t≤(upperT:R))
    (u : (steer (denomT:R) t).normSq=1) (ord : (steer (denomT:R) t).cpow 1155=Point.one)
    (v : Point R) (h : (data (steer (denomT:R) t)).insideClosed v) :
    ¬OtherOnChart (steer (denomT:R) t) v := by
  let a := steer (denomT:R) t
  have hs := seedBox_from_parameter t hl hu
  have cover := physical_covers a v hs h
  rintro ⟨i,j,hij,hj,h1,h2,e⟩
  exact chartClear_sorted a (chartBack a v) hs u ord cover i j hij hj h1 h2 e

def MarkedCircleBoundary (c : CapData) (v : Point R) : Prop :=
  SeqClosure c.inside v ∧ ¬c.inside v

theorem actual_crescent_witness :
    ∃ (t : R) (p : Point R), (lowerT:R)≤t ∧ t≤(upperT:R) ∧
      let a := steer (denomT:R) t
      let c := data a
      a.normSq=1 ∧ a.cpow 1155=Point.one ∧
        (∀ k, 0<k → k<1155 → a.cpow k≠Point.one) ∧
        c.inside p ∧
        (∀ q,PathIn (c.off (OtherOnChart a)) p q ↔ c.inside q) ∧
        (∀ q,MarkedCircleBoundary c q →
          c.smallArc q ∨ c.largeArc q ∨ c.corners q) := by
  obtain ⟨t,lo,hi,unit,order,primitive,ad⟩ := actual_parameter_without_assumptions
  let a := steer (denomT:R) t
  let c := data a
  obtain ⟨p,hp⟩ := cap_inside_nonempty c ad
  refine ⟨t,p,lo,hi,unit,order,primitive,hp,?_,?_⟩
  · intro q
    exact component_is_crescent c ad (OtherOnChart a) (fun v => cap_clear_chart t lo hi unit order v) p q hp
  · intro q h
    exact closed_no_interior_classify c ad q ((crescent_closure c ad q).mp h.1) h.2

#print axioms cap_clear_chart
#print axioms actual_crescent_witness
end N1155
