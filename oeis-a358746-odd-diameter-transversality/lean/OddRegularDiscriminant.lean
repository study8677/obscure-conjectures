import OddRegularNoTangencies

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion
local notation "R" => RatCompletion

theorem gap_zero_meeting_point (a b : Carrier) (ne : a≠b)
    (h : tangencyGap a b=0) : ∃ p,a.has p ∧ b.has p := by
  let d := b.center.sub a.center
  let w := d.normSq
  let A := a.rsq
  let B := b.rsq
  have dw : (a.center.sub b.center).normSq=w := by grind [Point.sub,Point.normSq]
  unfold tangencyGap at h
  rw [dw] at h
  change 4*A*B-(A+B-w)*(A+B-w)=0 at h
  have wn : w≠0 := by
    intro e
    have same : a.center=b.center := by
      by_cases nc : a.center=b.center
      · exact nc
      · have nz := point_sub_ne_coord b.center a.center (fun e=>nc e.symm)
        have z := norm_positive_of_nonzero_coord d nz
        change 0<w at z
        grind
    have sq : (A-B)*(A-B)=0 := by grind
    by_cases q : A=B
    · exact ne (Carrier.ext_fields same q)
    · have z:=zero_factor_right (A-B) (A-B) (by grind) sq
      grind
  have nz : 2*w≠0 := by grind
  let t := (w+A-B)/(2*w)
  have e : t*(2*w)=w+A-B := AwgnFieldToolkit.div_mul_cancel nz
  have et : t*t*w=A := by
    have sq := congrArg (fun x : R=>x*x) e
    have z : w*(4*(t*t*w-A))=0 := by grind
    have z' := zero_factor_right w _ wn z
    grind
  have eb : (t-1)*(t-1)*w=B := by grind
  let p := a.center.add (scale t d)
  refine ⟨p,?_ ,?_⟩
  · change (p.sub a.center).normSq-A=0
    have x : (p.sub a.center).normSq=t*t*w := by
      simp only [p,w,d]
      grind [Point.add,Point.sub,Point.normSq,scale]
    rw [x,et]
    grind
  · change (p.sub b.center).normSq-B=0
    have y : (p.sub b.center).normSq=(t-1)*(t-1)*w := by
      simp only [p,w,d]
      grind [Point.add,Point.sub,Point.normSq,scale]
    rw [y,eb]
    grind

theorem Polygon.odd_carriers_gap_ne {n} (P : Polygon n) (odd : n%2=1)
    (a b : Carrier) (am : a∈P.carriers) (bm : b∈P.carriers) (ne : a≠b) :
    tangencyGap a b≠0 := by
  intro h
  obtain ⟨p,ap,bp⟩ := gap_zero_meeting_point a b ne h
  exact P.odd_carriers_transverse odd a b am bm ne p ap bp
    ((tangency_at_intersection_iff_gap_zero a b p ap bp).mpr h)

#print axioms Polygon.odd_carriers_gap_ne
end A359AllOrder
