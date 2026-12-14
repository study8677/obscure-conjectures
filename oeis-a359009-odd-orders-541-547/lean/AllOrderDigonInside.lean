import AllOrderDigonClopen
import AllOrderDigonLens

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359IVT
local notation "R" => RatCompletion

noncomputable def mix (a b : Point R) (t : R) : Point R :=
  (scale (1-t) a).add (scale t b)

theorem mix_continuous (a b : Point R) : SegmentContinuous (mix a b) := by
  have q := cont_sub (cont_const (1:R)) cont_id
  exact ⟨cont_add (cont_mul q (cont_const a.x)) (cont_mul cont_id (cont_const b.x)),
    cont_add (cont_mul q (cont_const a.y)) (cont_mul cont_id (cont_const b.y))⟩

theorem mix_zero (a b : Point R) : mix a b 0=a := by
  cases a
  grind [mix,scale,Point.add]

theorem mix_one (a b : Point R) : mix a b 1=b := by
  cases b
  grind [mix,scale,Point.add]

theorem mix_norm (a b : Point R) (t : R) :
    (mix a b t).normSq=(1-t)*a.normSq+t*b.normSq-t*(1-t)*(a.sub b).normSq := by
  grind [mix,scale,Point.add,Point.sub,Point.normSq]

theorem mix_norm_lt (a b : Point R) (r t : R) (ht₀ : 0≤t) (ht₁ : t≤1)
    (ha : a.normSq<r) (hb : b.normSq<r) : (mix a b t).normSq<r := by
  by_cases z : t=0
  · simpa only [z,mix_zero] using ha
  have tp : 0<t := by grind
  have mid : 0≤1-t := by grind
  have q := mul_nonneg mid (show 0≤r-a.normSq by grind)
  have w := mul_pos tp (show 0<r-b.normSq by grind)
  have neg := mul_nonneg (mul_nonneg ht₀ mid) (normSq_nonneg (a.sub b))
  have E := mix_norm a b t
  grind

theorem mix_sub (a b c : Point R) (t : R) :
    (mix a b t).sub c = mix (a.sub c) (b.sub c) t := by
  cases a
  cases b
  cases c
  grind [mix,scale,Point.add,Point.sub]

theorem mix_add (a b c : Point R) (t : R) :
    (mix a b t).add c = mix (a.add c) (b.add c) t := by
  cases a
  cases b
  cases c
  grind [mix,scale,Point.add]

def oppositeLens (c : Point R) (r : R) : PlaneSet := fun q =>
  (q.sub c).normSq<r ∧ (q.add c).normSq<r

theorem lens_connected (c : Point R) (r : R) : Connected (oppositeLens c r) := by
  apply connected_of_paths
  intro a b ha hb
  refine ⟨mix a b,mix_continuous a b,mix_zero a b,mix_one a b,?_⟩
  intro t l u
  unfold oppositeLens
  rw [mix_sub,mix_add]
  exact ⟨mix_norm_lt _ _ r t l u ha.1 hb.1,mix_norm_lt _ _ r t l u ha.2 hb.2⟩

theorem origin_of_inside_opposite_face
    (A : PlaneSet) (p c : Point R) (r : R)
    (hp : A p) (hi : oppositeLens c r p)
    (ho : BoxOpenIn (fun _ => True) A)
    (hf : ∀ q, BoxClosure A q → ¬ A q →
      (q.sub c).normSq=r ∨ (q.add c).normSq=r) :
    A ⟨0,0⟩ := by
  have sep : ∀ q, BoxClosure A q → ¬ A q → ¬ oppositeLens c r q := by
    intro q hq hn hq'
    have H := hf q hq hn
    exact H.elim (fun E=>by have z:=hq'.1;grind) (fun E=>by have z:=hq'.2;grind)
  have R0 := origin_in_opposite_lens p c r hi.1 hi.2
  have z : oppositeLens c r ⟨0,0⟩ := by
    unfold oppositeLens
    grind [Point.normSq,Point.add,Point.sub]
  exact contained_component_of_frontier_disjoint A (oppositeLens c r) ho sep p _ hp
    ⟨oppositeLens c r,lens_connected c r,fun _ h=>h,hi,z⟩

#print axioms lens_connected
#print axioms origin_of_inside_opposite_face
end A359AllOrder
