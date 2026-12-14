import ProjectedCap

namespace N235
open IntCap
open Lean.Grind
open Lean.Grind.OrderedRing
attribute [local instance] Ring.intCast
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

def sm (k : F) (z : Point F) : Point F := ⟨k*z.x,k*z.y⟩

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sm_add (k : F) (p q : Point F) :
    (sm k p).add (sm k q) = sm k (p.add q) := by
  congr 1 <;> grind [Point.add,sm]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sm_sub (k : F) (p q : Point F) :
    (sm k p).sub (sm k q) = sm k (p.sub q) := by
  congr 1 <;> grind [Point.sub,sm]

theorem sm_norm (k : F) (p : Point F) :
    (sm k p).normSq = k*k*p.normSq := by
  grind [Point.normSq,sm]

theorem sm_dot (k : F) (p q : Point F) :
    (sm k p).dot (sm k q) = k*k*p.dot q := by
  grind [Point.dot,sm]

theorem sm_cross (k : F) (p q : Point F) :
    (sm k p).cross (sm k q) = k*k*p.cross q := by
  grind [Point.cross,sm]

theorem cancel_pos_left {p a b : F} (hp : 0<p) (h : p*a≤p*b) : a≤b := by
  by_cases hc : a≤b
  · exact hc
  · have hh := mul_pos hp (show 0<a-b by grind)
    grind

theorem upper_scaled {a : I} {x : F} {k d u : Int}
    (hk : 0<k) (hd : 0≤d) (hc : a.hi*d ≤ u*k)
    (h : Contains a ((k:F)*x)) : (d:F)*x ≤ (u:F) := by
  have a0 := castLE (F:=F) _ _ hc
  rw [Ring.intCast_mul,Ring.intCast_mul] at a0
  have h0 := mul_le_mul_of_nonneg_right h.2 (nonneg_intCast_of_nonneg (R:=F) _ hd)
  apply cancel_pos_left (p:=(k:F)) (pos_intCast_of_pos _ hk)
  grind

end N235
