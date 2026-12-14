import AllOrderDigonTransverse
namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359IVT
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 3500000

theorem transverse_circle_locally_both_sides (a b : Carrier) (p : Point R) (e : R) (ep : 0<e)
    (pa : a.has p) (pb : b.has p)
    (neq : (b.center.sub a.center).dot (perp (p.sub b.center))≠0) :
    (∃ q,Near p q e ∧ b.has q ∧ insideCarrier a q) ∧
    (∃ q,Near p q e ∧ b.has q ∧ outsideCarrier a q) := by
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
  obtain ⟨N,hN⟩ := conv W wp
  let f := circleStep b.center p
  have h0 : f 0=p := circleStep_at_zero b.center p
  have V := circleStep_cont b.center p
  have A : SeqConvergesPoint (fun n=>f (approach n)) p := h0 ▸
    ⟨V.1 _ _ approach_limit,V.2 _ _ approach_limit⟩
  have negSeq := limit_neg approach 0 approach_limit
  have zero : -(0:R)=0 := by grind only
  rw [zero] at negSeq
  have B : SeqConvergesPoint (fun n=>f (-(approach n))) p := h0 ▸
    ⟨V.1 _ _ negSeq,V.2 _ _ negSeq⟩
  obtain ⟨P,nearP⟩ := near_seq p _ A e ep
  obtain ⟨Q,nearQ⟩ := near_seq p _ B e ep
  let n := max N (max P Q)
  have plusNear := nearP n (by dsimp [n];omega)
  have minusNear := nearQ n (by dsimp [n];omega)
  let t := approach n
  have lo : 0<t := (approach_bounds n).1
  have hi : t<1 := (approach_bounds n).2
  have small : t*L<W := by have y := (hN n (by dsimp [n];omega)).1; grind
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
    refine ⟨⟨qm,minusNear,bneg,?_⟩,⟨qp,plusNear,bpos,?_⟩⟩
    · change (qm.sub a.center).normSq<a.rsq
      unfold Carrier.power circlePower at neg
      grind
    · change a.rsq<(qp.sub a.center).normSq
      unfold Carrier.power circlePower at pos
      grind
  · have ww : W= -D := ite_eq_right dd
    have z : t*t*L< -(t*D) := by rw [ww] at thin;grind
    refine ⟨⟨qp,plusNear,bpos,?_⟩,⟨qm,minusNear,bneg,?_⟩⟩
    · change (qp.sub a.center).normSq<a.rsq
      unfold Carrier.power circlePower at pos
      grind
    · change a.rsq<(qm.sub a.center).normSq
      unfold Carrier.power circlePower at neg
      grind

#print axioms transverse_circle_locally_both_sides
end A359AllOrder
