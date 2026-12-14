import IntCapSound
namespace Recovery1155
open Lean.Grind Lean.Grind.OrderedRing IntCap
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

def shellDisc1155 (d r s : R) := 4*d*r-(d+r-s)*(d+r-s)
def shellGap1155 (d r s h : R) := shellDisc1155 d r s-4*d*r*h

theorem shell_gap_concave1155 (a b z r s h : R) (ab : a≤b)
    (az : a≤z) (zb : z≤b) (pa : 0<shellGap1155 a r s h) (pb : 0<shellGap1155 b r s h) :
    0<shellGap1155 z r s h := by
  by_cases eq : a=b
  · have e : z=a := by rw [←eq] at zb;grind only
    rwa [e]
  · have dp : 0<b-a := by grind only
    have i : 0≤b-z := by grind only
    have j : 0≤z-a := by grind only
    have H : 0<(b-z)*shellGap1155 a r s h+(z-a)*shellGap1155 b r s h := by
      by_cases zp : 0<b-z
      · have A := mul_pos zp pa
        have B := mul_nonneg j (show 0≤shellGap1155 b r s h by grind only)
        grind only
      · have ja : 0<z-a := by grind only
        have A := mul_nonneg i (show 0≤shellGap1155 a r s h by grind only)
        have B := mul_pos ja pb
        grind only
    have id : (b-a)*shellGap1155 z r s h =
        (b-z)*shellGap1155 a r s h+(z-a)*shellGap1155 b r s h+(b-a)*(z-a)*(b-z) := by
      unfold shellGap1155 shellDisc1155
      grind only
    have T := mul_nonneg (mul_nonneg (show 0≤b-a by grind only) j) i
    have pos : 0<(b-a)*shellGap1155 z r s h := by rw [id];grind only
    by_cases e : 0<shellGap1155 z r s h
    · exact e
    · have N := mul_nonneg (show 0≤b-a by grind only) (show 0≤-shellGap1155 z r s h by grind only)
      grind only

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem shell_factor1155 (d r s h r0 j : R)
    (c_sq : r0*r0=r*(1-h)) (j_sq : j*j=s-r*h) :
    shellGap1155 d r s h =
      (d-(j-r0)*(j-r0))*((j+r0)*(j+r0)-d) := by
  unfold shellGap1155 shellDisc1155
  have factor :
      (d-(j-r0)*(j-r0))*((j+r0)*(j+r0)-d) =
      4*(j*j)*(r0*r0)-(d-(j*j+r0*r0))*(d-(j*j+r0*r0)) := by grind only
  rw [factor,j_sq,c_sq]
  grind only

#print axioms shell_gap_concave1155
#print axioms shell_factor1155
end Recovery1155
