import CrossPowerProduct1155

namespace Recovery1155
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

theorem upper_cross_1155 (p q : Point R) (pu : p.normSq=1) (qu : q.normSq=1)
    (py : 0≤p.y) (qy : 0≤q.y) (xx : q.x≤p.x) : 0≤p.cross q := by
  simp only [Point.normSq] at pu qu
  unfold Point.cross
  by_cases P : 0≤p.x
  · by_cases Q : 0≤q.x
    · have D := mul_nonneg (show 0≤p.x-q.x by grind only) (show 0≤p.x+q.x by grind only)
      have Y : p.y≤q.y := by
        by_cases h : p.y≤q.y
        · exact h
        · have D := mul_pos (show 0<p.y-q.y by grind only) (show 0<p.y+q.y by grind only)
          grind only
      have a := mul_nonneg P (show 0≤q.y-p.y by grind only)
      have b := mul_nonneg py (show 0≤p.x-q.x by grind only)
      grind only
    · have a := mul_nonneg P qy
      have b := mul_nonneg py (show 0≤ -q.x by grind only)
      grind only
  · have px : 0≤ -p.x := by grind only
    have qx : 0≤ -q.x := by grind only
    have D := mul_nonneg (show 0≤p.x-q.x by grind only) (show 0≤ -p.x-q.x by grind only)
    have Y : q.y≤p.y := by
      by_cases h : q.y≤p.y
      · exact h
      · have D := mul_pos (show 0<q.y-p.y by grind only) (show 0<p.y+q.y by grind only)
        grind only
    have a := mul_nonneg qx (show 0≤p.y-q.y by grind only)
    have b := mul_nonneg qy (show 0≤p.x-q.x by grind only)
    grind only

theorem wedge_nonneg_coeff_1155 (a b p : Point R) (ab : 0<a.cross b)
    (ap : 0≤a.cross p) (pb : 0≤p.cross b) :
    ∃ x y : R,0≤x ∧ 0≤y ∧ p=(A359AllOrder.scale x a).add (A359AllOrder.scale y b) := by
  let D := a.cross b
  have D0 : D≠0 := by dsimp [D];grind only
  let x := (p.cross b)/D
  let y := (a.cross p)/D
  have X : D*x=p.cross b := by
    have e := AwgnFieldToolkit.div_mul_cancel (a:=p.cross b) D0
    dsimp [x]
    grind only
  have Y : D*y=a.cross p := by
    have e := AwgnFieldToolkit.div_mul_cancel (a:=a.cross p) D0
    dsimp [y]
    grind only
  have xn : 0≤x := by
    by_cases e : 0≤x
    · exact e
    · have n := mul_neg_of_pos_of_neg (show 0<D from ab) (show x<0 by grind only)
      grind only
  have yn : 0≤y := by
    by_cases e : 0≤y
    · exact e
    · have n := mul_neg_of_pos_of_neg (show 0<D from ab) (show y<0 by grind only)
      grind only
  refine ⟨x,y,xn,yn,point_ext_rc _ _ ?_ ?_⟩
  · have L : D*(p.x-(x*a.x+y*b.x))=0 := by
      dsimp [D] at X Y ⊢
      simp only [Point.cross] at X Y ⊢
      have ax := congrArg (fun r=>r*a.x) X
      have bx := congrArg (fun r=>r*b.x) Y
      grind only
    have z := zero_factor_right _ _ D0 L
    simp only [A359AllOrder.scale,Point.add]
    grind only
  · have L : D*(p.y-(x*a.y+y*b.y))=0 := by
      dsimp [D] at X Y ⊢
      simp only [Point.cross] at X Y ⊢
      have ay := congrArg (fun r=>r*a.y) X
      have byy := congrArg (fun r=>r*b.y) Y
      grind only
    have z := zero_factor_right _ _ D0 L
    simp only [A359AllOrder.scale,Point.add]
    grind only

theorem wedge_norm_sum_1155 (a b p : Point R) (a1 : a.normSq=1) (b1 : b.normSq=1)
    (p1 : p.normSq=1) (x y : R) (xn : 0≤x) (yn : 0≤y)
    (eq : p=(A359AllOrder.scale x a).add (A359AllOrder.scale y b)) : 1≤x+y := by
  have S : 0≤(a.sub b).normSq := normSq_nonneg _
  have c : a.dot b≤1 := by
    simp only [Point.normSq,Point.sub,Point.dot] at S a1 b1 ⊢
    grind only
  have W : p.normSq=x*x*a.normSq+y*y*b.normSq+2*x*y*a.dot b := by
    rw [eq]
    simp only [Point.normSq,Point.dot,A359AllOrder.scale,Point.add]
    grind only
  rw [p1,a1,b1] at W
  have J := mul_nonneg (mul_nonneg xn yn) (show 0≤1-a.dot b by grind only)
  by_cases h : 1≤x+y
  · exact h
  · have K := mul_pos (show 0<1-(x+y) by grind only) (show 0<1+(x+y) by grind only)
    grind only

theorem wedge_distance_bound_1155 (a b p q : Point R) (a1 : a.normSq=1) (b1 : b.normSq=1)
    (p1 : p.normSq=1) (q1 : q.normSq=1) (ab : 0<a.cross b) (cos : 0≤a.dot b)
    (ap : 0≤a.cross p) (pb : 0≤p.cross b) (aq : 0≤a.cross q) (qb : 0≤q.cross b) :
    (p.sub q).normSq≤2-2*a.dot b := by
  obtain ⟨x,y,xn,yn,P⟩ := wedge_nonneg_coeff_1155 a b p ab ap pb
  obtain ⟨u,v,un,vn,Q⟩ := wedge_nonneg_coeff_1155 a b q ab aq qb
  have S := wedge_norm_sum_1155 a b p a1 b1 p1 x y xn yn P
  have T := wedge_norm_sum_1155 a b q a1 b1 q1 u v un vn Q
  have R0 : a.dot b≤1 := by
    have h : 0≤(a.sub b).normSq := normSq_nonneg _
    simp only [Point.normSq,Point.sub,Point.dot] at h a1 b1 ⊢
    grind only
  have L : p.dot q=(x*u+y*v)+(x*v+y*u)*a.dot b := by
    rw [P,Q]
    simp only [Point.normSq,Point.dot,A359AllOrder.scale,Point.add] at a1 b1 ⊢
    have a0 := congrArg (fun z=>z*(x*u)) a1
    have b0 := congrArg (fun z=>z*(y*v)) b1
    grind only
  have A := mul_nonneg (mul_nonneg xn un) (show 0≤1-a.dot b by grind only)
  have B := mul_nonneg (mul_nonneg yn vn) (show 0≤1-a.dot b by grind only)
  have C := mul_nonneg (show 0≤(x+y)-1 by grind only) (show 0≤u+v by grind only)
  have D := mul_nonneg (show 0≤(x+y)*(u+v)-1 by grind only) cos
  have E : (p.sub q).normSq=2-2*p.dot q := by
    simp only [Point.normSq,Point.sub,Point.dot] at p1 q1 ⊢
    grind only
  grind only

#print axioms upper_cross_1155
#print axioms wedge_distance_bound_1155
end Recovery1155
