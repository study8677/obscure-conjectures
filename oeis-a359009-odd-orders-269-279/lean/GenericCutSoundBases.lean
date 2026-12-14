import GeometricCut1155
import ShellInteger1155

namespace Recovery1155
open IntCap Lean.Grind Lean.Grind.OrderedRing
attribute [local instance] Ring.intCast
set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

theorem scaled_pos_cut1155 (k x : F) (kp : 0<k) (hx : 0<k*x) : 0<x := by
  by_cases h : 0<x
  · exact h
  · have z := mul_nonneg (show 0≤k by grind only) (show 0≤ -x by grind only)
    grind only

theorem scaled_lt_cut1155 (k x y : F) (kp : 0<k) (hx : k*x<k*y) : x<y := by
  by_cases h : x<y
  · exact h
  · have z := mul_nonneg (show 0≤k by grind only) (show 0≤x-y by grind only)
    grind only

theorem scaled_box_two1155 (k x : F) (u : I) (C : Contains u (k*x)) :
    Contains (iscale 2 u) (k*(2*x)) := by
  have h := iscale_sound 2 C
  rw [Ring.intCast_ofNat] at h
  have eq : (2:F)*(k*x)=k*(2*x) := by grind only
  rwa [eq] at h

theorem disjoint_boxes_order1155 (u v : I) (x y : F)
    (xu : Contains u x) (yv : Contains v y) (L : u.hi<v.lo) : x<y := by
  have e := castLE (F:=F) u.hi (v.lo-1) (by omega)
  rw [Ring.intCast_sub,Ring.intCast_one] at e
  have := xu.2
  have := yv.1
  grind only

def shellIx1155 (d e i : Nat) := (d+e)%2+2*i

end Recovery1155
