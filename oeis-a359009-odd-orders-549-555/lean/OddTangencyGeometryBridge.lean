import AllOrderDigonPolygon

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing AwgnCompletion IntCap
local notation "R" => RatCompletion

noncomputable def tangencyDet (a b : Point R) : R := a.x*b.y-a.y*b.x

noncomputable def tangencyGap (a b : Carrier) : R :=
  let q := a.rsq+b.rsq-(a.center.sub b.center).normSq
  4*a.rsq*b.rsq-q*q

theorem tangencyGap_at_intersection (a b : Carrier) (p : Point R)
    (ap : a.has p) (bp : b.has p) :
    tangencyGap a b =
      4*(tangencyDet (p.sub a.center) (p.sub b.center))*
        (tangencyDet (p.sub a.center) (p.sub b.center)) := by
  unfold Carrier.has Carrier.power circlePower at ap bp
  have aeq : a.rsq=(p.sub a.center).normSq := by grind
  have beq : b.rsq=(p.sub b.center).normSq := by grind
  unfold tangencyGap
  rw [aeq,beq]
  grind [Point.sub,Point.normSq,tangencyDet]

theorem tangency_at_intersection_iff_gap_zero (a b : Carrier) (p : Point R)
    (ap : a.has p) (bp : b.has p) :
    tangencyDet (p.sub a.center) (p.sub b.center)=0 ↔ tangencyGap a b=0 := by
  rw [tangencyGap_at_intersection _ _ _ ap bp]
  let q := tangencyDet (p.sub a.center) (p.sub b.center)
  change q=0 ↔ 4*q*q=0
  constructor
  · intro e;rw [e];grind
  · intro e
    by_cases ne : q=0
    · exact ne
    · have e' : q*(4*q)=0 := by grind
      have z := zero_factor_right q (4*q) ne e'
      grind

#print axioms tangencyGap_at_intersection
#print axioms tangency_at_intersection_iff_gap_zero
end A359AllOrder
