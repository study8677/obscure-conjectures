import AllOrderDigonHalfTurn
import AllOrderDigonPunctured

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359IVT
local notation "R" => RatCompletion

noncomputable def circleStep (c p : Point R) (t : R) : Point R :=
  c.add ((scale (root (1-t*t)) (p.sub c)).add (scale t (perp (p.sub c))))

theorem circleStep_at_zero (c p : Point R) : circleStep c p 0=p := by
  have h := root_spec (show 0≤(1:R) by grind)
  have one : root (1:R)=1 := by
    have h1 := h.1
    have h2 := h.2
    by_cases e : root (1:R)=1
    · exact e
    · by_cases l : root (1:R)<1
      · have z := mul_pos (show 0<1-root (1:R) by grind)
          (show 0<root (1:R)+1 by grind)
        grind
      · have z := mul_pos (show 0<root (1:R)-1 by grind)
          (show 0<root (1:R)+1 by grind)
        grind
  have hh : root (1-(0:R)*0)=1 := by
    have r : 1-(0:R)*0=1 := by grind
    rwa [r]
  cases p
  grind [circleStep,scale,perp,Point.add,Point.sub]

theorem circleStep_cont (c p : Point R) : SegmentContinuous (circleStep c p) := by
  have k := cont_root (cont_sub (cont_const (1:R)) (cont_mul cont_id cont_id))
  exact ⟨cont_add (cont_const _) (cont_add (cont_mul k (cont_const _)) (cont_mul cont_id (cont_const _))),
    cont_add (cont_const _) (cont_add (cont_mul k (cont_const _)) (cont_mul cont_id (cont_const _)))⟩

theorem circleStep_same_radius (c p : Point R) (t : R) (l : 0≤t) (u : t≤1) :
    ((circleStep c p t).sub c).normSq=(p.sub c).normSq := by
  let v := p.sub c
  have r₀ : 0≤1-t*t := by
    have z := mul_nonneg l (show 0≤1-t by grind)
    grind
  have h := (root_spec r₀).2
  have E : ((circleStep c p t).sub c).normSq =
      ((root (1-t*t))*(root (1-t*t))+t*t)*v.normSq := by
    unfold v
    grind [circleStep,scale,perp,Point.add,Point.sub,Point.normSq]
  rw [E,h]
  grind

theorem circleStep_ne (c p : Point R) (t : R) (ht : 0<t)
    (hr : 0<(p.sub c).normSq) : circleStep c p t≠p := by
  have eq : (p.sub c).cross ((circleStep c p t).sub c)=t*(p.sub c).normSq := by
    grind [circleStep,scale,perp,Point.add,Point.sub,Point.cross,Point.normSq]
  have pos := mul_pos ht hr
  intro e
  rw [e] at eq
  grind [Point.cross]

theorem circle_nonisolated (c p : Point R) (r e : R) (hr : 0<r) (he : 0<e)
    (hp : circlePower c r p=0) :
    ∃ q,puncturedBox p e q ∧ circlePower c r q=0 := by
  let d := circleStep c p
  have P := circleStep_cont c p
  have h0 : d 0=p := circleStep_at_zero c p
  have conv : SeqConvergesPoint (fun n=>d (approach n)) (d 0) :=
    ⟨P.1 _ _ approach_limit,P.2 _ _ approach_limit⟩
  rw [h0] at conv
  obtain ⟨N,H⟩ := near_seq p _ conv e he
  have ll := (approach_bounds N).1
  have uu := (approach_bounds N).2
  have rad : (p.sub c).normSq=r := by unfold circlePower at hp;grind
  refine ⟨d (approach N),⟨H N (by omega),circleStep_ne c p _ ll (by grind)⟩,?_⟩
  have eq := circleStep_same_radius c p (approach N) (by grind) (by grind)
  unfold d circlePower
  grind

#print axioms circle_nonisolated
end A359AllOrder
