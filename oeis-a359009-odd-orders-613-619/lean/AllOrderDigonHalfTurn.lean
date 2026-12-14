import AllOrderDigonInside
import AllOrderDigonExterior

namespace A359AllOrder
open Lean.Grind IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion

noncomputable def opposite (p : Point R) : Point R := ⟨-p.x,-p.y⟩
noncomputable def circlePower (c : Point R) (r : R) (p : Point R) : R := (p.sub c).normSq-r

theorem circlePower_cont (c : Point R) (r : R) : ScalarContinuous (circlePower c r) := by
  have dx := sc_sub (fun _ _ h=>h.1) (fun _ _ _=>limit_const c.x)
  have dy := sc_sub (fun _ _ h=>h.2) (fun _ _ _=>limit_const c.y)
  exact sc_sub (sc_add (sc_mul dx dx) (sc_mul dy dy)) (fun _ _ _=>limit_const r)

theorem circlePower_opposite (c p : Point R) (r : R) :
    circlePower c r (opposite p)=(p.add c).normSq-r := by
  grind [circlePower,opposite,Point.sub,Point.add,Point.normSq]

theorem bounded_halfturn_face_has_origin
    (A : PlaneSet) (p c : Point R) (r : R)
    (hc : c.x≠0 ∨ c.y≠0) (hp : A p)
    (hconn : Connected A) (hturn : ∀ q,A q→A (opposite q))
    (hnz : ∀ q,A q→circlePower c r q≠0)
    (ho : BoxOpenIn (fun _ => True) A)
    (hf : ∀ q, BoxClosure A q → ¬ A q →
      (q.sub c).normSq=r ∨ (q.add c).normSq=r)
    (hb : ∃ B : R, ∀ q,A q → -B<q.x ∧ q.x<B ∧ -B<q.y ∧ q.y<B) :
    A ⟨0,0⟩ := by
  have opp := hturn p hp
  have eq := circlePower_opposite c p r
  by_cases h : circlePower c r p<0
  · have h' := connected_neg_rigid A (circlePower c r) hconn
      (circlePower_cont c r) hnz p _ hp opp h
    rw [eq] at h'
    have inward : oppositeLens c r p := by
      unfold oppositeLens
      unfold circlePower at h
      grind
    exact origin_of_inside_opposite_face A p c r hp inward ho hf
  · have positive : 0<circlePower c r p := by have z:=hnz p hp;grind
    have h' := connected_pos_rigid A (circlePower c r) hconn
      (circlePower_cont c r) hnz p _ hp opp positive
    rw [eq] at h'
    unfold circlePower at positive
    exact False.elim (bounded_opposite_face_not_outside A p c r hc hp ho hf hb ⟨by grind,by grind⟩)

#print axioms bounded_halfturn_face_has_origin
end A359AllOrder
