import AllOrderDigonNoncollinear

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion

theorem circleStep_same_radius_of_band (c p : Point R) (t : R) (l : -1≤t) (u : t≤1) :
    ((circleStep c p t).sub c).normSq=(p.sub c).normSq := by
  have r₀ : 0≤1-t*t := by
    have z := mul_nonneg (show 0≤1+t by grind) (show 0≤1-t by grind)
    grind
  have h := (root_spec r₀).2
  have E : ((circleStep c p t).sub c).normSq =
      ((root (1-t*t))*(root (1-t*t))+t*t)*(p.sub c).normSq := by
    grind [circleStep,scale,perp,Point.add,Point.sub,Point.normSq]
  rw [E,h]
  grind

theorem step_cross_power (a b : Carrier) (p : Point R) (t : R)
    (pa : a.has p) (pb : b.has p) (l : -1≤t) (u : t≤1) :
    a.power (circleStep b.center p t)=
      2*((root (1-t*t)-1)*((b.center.sub a.center).dot (p.sub b.center))+
        t*((b.center.sub a.center).dot (perp (p.sub b.center)))) := by
  have ra := circleStep_same_radius_of_band b.center p t l u
  change (p.sub a.center).normSq-a.rsq=0 at pa
  change (p.sub b.center).normSq-b.rsq=0 at pb
  let q := circleStep b.center p t
  have eq : (q.sub a.center).normSq-a.rsq =
    ((q.sub b.center).normSq-b.rsq) -
    ((p.sub b.center).normSq-b.rsq) + ((p.sub a.center).normSq-a.rsq) +
    2*((b.center.sub a.center).dot (q.sub p)) := by grind [Point.normSq,Point.dot,Point.sub]
  have perturb : (b.center.sub a.center).dot (q.sub p)=
      (root (1-t*t)-1)*((b.center.sub a.center).dot (p.sub b.center))+
        t*((b.center.sub a.center).dot (perp (p.sub b.center))) := by
    dsimp [q,circleStep,Point.dot,Point.sub,Point.add,scale,perp]
    grind
  change (q.sub a.center).normSq-a.rsq=_
  rw [eq,perturb,pb,pa]
  change (q.sub b.center).normSq=(p.sub b.center).normSq at ra
  rw [ra,pb]
  grind

theorem step_root_error (t : R) (l : 0<t) (u : t<1) :
    0≤1-root (1-t*t) ∧ 1-root (1-t*t)≤t*t := by
  let a := root (1-t*t)
  have k : 0≤1-t*t := by
    have z := mul_nonneg (show 0≤1+t by grind) (show 0≤1-t by grind)
    grind
  have h := root_spec k
  have at₀ : 0≤a := h.1
  have aw : a*a=1-t*t := h.2
  have adv : 0≤1-a := by
    by_cases e : 0≤1-a
    · exact e
    · have H := mul_pos (show 0<a-1 by grind) (show 0<a+1 by grind)
      have tt := zsq_nonneg t
      grind
  have big := mul_nonneg adv at₀
  exact ⟨adv,by grind⟩

theorem transverse_circle_crosses_both_sides (a b : Carrier) (p : Point R)
    (pa : a.has p) (pb : b.has p)
    (neq : (b.center.sub a.center).dot (perp (p.sub b.center))≠0) :
    (∃ q,b.has q ∧ insideCarrier a q) ∧ (∃ q,b.has q ∧ outsideCarrier a q) := by
  classical
  let K := (b.center.sub a.center).dot (p.sub b.center)
  let D := (b.center.sub a.center).dot (perp (p.sub b.center))
  let W := if 0<D then D else -D
  let L := K*K+2
  have bK := magnitude_lt_square_plus K
  have wp : 0<W := by
    unfold W
    split <;> grind
  have lp : 0<L := by have q := zsq_nonneg K;grind
  have conv := limit_mul approach (fun _=>L) 0 L approach_limit (limit_const L)
  obtain ⟨n,hN⟩ := conv W wp
  let t := approach n
  have lo : 0<t := (approach_bounds n).1
  have hi : t<1 := (approach_bounds n).2
  have small : t*L<W := by have y := (hN n (by omega)).1; grind
  have thin := mul_pos lo (show 0<W-t*L by grind)
  let R₀ := root (1-t*t)
  have err₀ : 0≤1-R₀ := (step_root_error t lo hi).1
  have err₁ : 1-R₀≤t*t := (step_root_error t lo hi).2
  have Q₁ := mul_nonneg err₀ (show 0≤L+K by grind)
  have Q₂ := mul_nonneg err₀ (show 0≤L-K by grind)
  have Q₃ := mul_nonneg (show 0≤t*t-(1-R₀) by grind) (show 0≤L by grind)
  have lower : -(t*t*L)≤(R₀-1)*K := by grind
  have upper : (R₀-1)*K≤t*t*L := by grind
  let qp := circleStep b.center p t
  let qm := circleStep b.center p (-t)
  have pos : a.power qp=2*((R₀-1)*K+t*D) :=
    step_cross_power a b p t pa pb (by grind) (by grind)
  have neg : a.power qm=2*((R₀-1)*K-t*D) := by
    have Z := step_cross_power a b p (-t) pa pb (by grind) (by grind)
    have E : 1-(-t)*(-t)=1-t*t := by grind
    rw [E] at Z
    change a.power qm=2*((R₀-1)*K+(-t)*D) at Z
    grind
  have bpos : b.has qp := by
    have E := circleStep_same_radius_of_band b.center p t (by grind) (by grind)
    change ((qp.sub b.center).normSq)-b.rsq=0
    rw [show (qp.sub b.center).normSq = (p.sub b.center).normSq from E]
    exact pb
  have bneg : b.has qm := by
    have E := circleStep_same_radius_of_band b.center p (-t) (by grind) (by grind)
    change ((qm.sub b.center).normSq)-b.rsq=0
    rw [show (qm.sub b.center).normSq = (p.sub b.center).normSq from E]
    exact pb
  by_cases dd : 0<D
  · have ww : W=D := ite_eq_left dd
    have z : t*t*L<t*D := by rw [ww] at thin;grind
    refine ⟨⟨qm,bneg,?_⟩,⟨qp,bpos,?_⟩⟩
    · change (qm.sub a.center).normSq<a.rsq
      unfold Carrier.power circlePower at neg
      grind
    · change a.rsq<(qp.sub a.center).normSq
      unfold Carrier.power circlePower at pos
      grind
  · have ww : W= -D := ite_eq_right dd
    have z : t*t*L< -(t*D) := by rw [ww] at thin;grind
    refine ⟨⟨qp,bpos,?_⟩,⟨qm,bneg,?_⟩⟩
    · change (qp.sub a.center).normSq<a.rsq
      unfold Carrier.power circlePower at pos
      grind
    · change a.rsq<(qm.sub a.center).normSq
      unfold Carrier.power circlePower at neg
      grind

theorem diameter_of_third_vertex_crosses
    (i j k : Point R) (hi : i.normSq=1) (hj : j.normSq=1) (hk : k.normSq=1)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    (∃ q,(diameterCarrier i k ik).has q ∧ insideCarrier (diameterCarrier i j ij) q) ∧
    (∃ q,(diameterCarrier i k ik).has q ∧ outsideCarrier (diameterCarrier i j ij) q) := by
  have X := distinct_unit_vertices_noncollinear i j k hi hj hk ij ik jk
  apply transverse_circle_crosses_both_sides _ _ (scale 2 i)
    (diameterCarrier_at_endpoint i j ij) (diameterCarrier_at_endpoint i k ik)
  have eq : ((diameterCarrier i k ik).center.sub (diameterCarrier i j ij).center).dot
      (perp ((scale 2 i).sub (diameterCarrier i k ik).center)) = -((j.sub i).cross (k.sub i)) := by
    grind [diameterCarrier,perp,Point.dot,Point.cross,Point.sub,Point.add,scale]
  rw [eq]
  grind

#print axioms transverse_circle_crosses_both_sides
#print axioms diameter_of_third_vertex_crosses
end A359AllOrder
