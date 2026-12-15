import AllOrderDigonLens
import ConnectedPaths

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing AwgnCompletion IntCap A359Topology A359IVT
local notation "R" => RatCompletion

def ray (p v : Point R) : PlaneSet := fun q => ∃ t : R, 0≤t ∧ p.add (scale t v)=q

theorem ray_starts (p v : Point R) : ray p v p := by
  refine ⟨0,by grind,?_⟩
  cases p
  grind [Point.add,scale]

theorem ray_connected (p v : Point R) : Connected (ray p v) := by
  apply connected_of_paths
  rintro a b ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  let w (u : R) := (1-u)*s+u*t
  let P (u : R) := p.add (scale (w u) v)
  have wc : SeqContinuous w :=
    cont_add (cont_mul (cont_sub (cont_const _) cont_id) (cont_const _))
      (cont_mul cont_id (cont_const _))
  refine ⟨P,⟨cont_add (cont_const _) (cont_mul wc (cont_const _)),
    cont_add (cont_const _) (cont_mul wc (cont_const _))⟩,?_,?_,?_⟩
  · have H : w 0=s := by unfold w; grind
    unfold P
    rw [H]
  · have H : w 1=t := by unfold w; grind
    unfold P
    rw [H]
  · intro u hu huv
    refine ⟨w u,?_,rfl⟩
    have h₁ := mul_nonneg (by grind : 0≤1-u) hs
    have h₂ := mul_nonneg hu ht
    unfold w
    grind

theorem coord_ray_unbounded (a v : R) (hv : v≠0) (B : R) :
    ¬ (∀ t : R, 0≤t → -B<a+t*v ∧ a+t*v<B) := by
  intro H
  have aB : -B<a ∧ a<B := by have q := H 0 (by grind); grind
  have bp : 0<2*B+1 := by grind
  by_cases vp : 0<v
  · let t := (2*B+1)/v
    have E : t*v=2*B+1 := AwgnFieldToolkit.div_mul_cancel hv
    have tp : 0<t := by
      by_cases h : 0<t
      · exact h
      have z := mul_nonneg (show 0≤ -t by grind) (show 0≤v by grind)
      grind
    have Q := H t (by grind)
    grind
  · have vm : 0< -v := by grind
    let t := (2*B+1)/(-v)
    have E : t*(-v)=2*B+1 := AwgnFieldToolkit.div_mul_cancel (by grind : -v≠0)
    have tp : 0<t := by
      by_cases h : 0<t
      · exact h
      have z := mul_nonneg (show 0≤ -t by grind) (show 0≤ -v by grind)
      grind
    have Q := H t (by grind)
    grind

theorem opposite_exterior_ray (p c : Point R) (r : R) (hc : c.x≠0 ∨ c.y≠0)
    (hl : r < (p.sub c).normSq) (hr : r < (p.add c).normSq) :
    ∃ E : PlaneSet, E p ∧ Connected E ∧
      (∀ q,E q → r < (q.sub c).normSq ∧ r < (q.add c).normSq) ∧
      ¬ (∃ B : R, ∀ q,E q → -B<q.x ∧ q.x<B ∧ -B<q.y ∧ q.y<B) := by
  obtain ⟨v,hv,hp,hc⟩ := common_perp p c hc
  refine ⟨ray p v,ray_starts p v,ray_connected p v,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact exterior_along_opposite_perp p c v r t ht hp hc hl hr
  · rintro ⟨B,H⟩
    rcases hv with vx|vy
    · exact coord_ray_unbounded p.x v.x vx B (fun t ht =>
        let j := H _ ⟨t,ht,rfl⟩
        ⟨j.1,j.2.1⟩)
    · exact coord_ray_unbounded p.y v.y vy B (fun t ht =>
        let j := H _ ⟨t,ht,rfl⟩
        ⟨j.2.2.1,j.2.2.2⟩)

#print axioms opposite_exterior_ray
end A359AllOrder
