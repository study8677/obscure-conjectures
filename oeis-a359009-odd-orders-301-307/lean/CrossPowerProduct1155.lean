import AllOrderDigonCircleIntersection

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 4500000

theorem norm_dot_cross1155 (b p : Point R) :
    b.normSq * p.normSq = (b.dot p)*(b.dot p)+(b.cross p)*(b.cross p) := by
  simp only [Point.normSq,Point.dot,Point.cross]
  grind only

theorem orient_injective1155 (b p q : Point R) (D0 : b.normSq≠0)
    (h : b.dot p=b.dot q) (k : b.cross p=b.cross q) : p=q := by
  have x : b.normSq*(p.x-q.x)=0 := by
    simp only [Point.dot,Point.cross] at h k
    have Z : b.x*(b.x*p.x+b.y*p.y)-b.y*(b.x*p.y-b.y*p.x) =
        b.x*(b.x*q.x+b.y*q.y)-b.y*(b.x*q.y-b.y*q.x) := by rw [h,k]
    calc
      _ = (b.x*(b.x*p.x+b.y*p.y)-b.y*(b.x*p.y-b.y*p.x)) -
          (b.x*(b.x*q.x+b.y*q.y)-b.y*(b.x*q.y-b.y*q.x)) := by
        simp only [Point.normSq]
        grind only
      _ = 0 := by rw [Z];grind only
  have y : b.normSq*(p.y-q.y)=0 := by
    simp only [Point.dot,Point.cross] at h k
    have Z : b.y*(b.x*p.x+b.y*p.y)+b.x*(b.x*p.y-b.y*p.x) =
        b.y*(b.x*q.x+b.y*q.y)+b.x*(b.x*q.y-b.y*q.x) := by rw [h,k]
    calc
      _ = (b.y*(b.x*p.x+b.y*p.y)+b.x*(b.x*p.y-b.y*p.x)) -
          (b.y*(b.x*q.x+b.y*q.y)+b.x*(b.x*q.y-b.y*q.x)) := by
        simp only [Point.normSq]
        grind only
      _ = 0 := by rw [Z];grind only
  have X := zero_factor_right _ _ D0 x
  have Y := zero_factor_right _ _ D0 y
  exact point_ext_rc _ _ (by grind only) (by grind only)

theorem cross_power_product1155 (b c p q : Point R) (r s t : R)
    (D0 : b.normSq≠0) (pq : p≠q)
    (p0 : p.normSq=r) (q0 : q.normSq=r)
    (pB : (p.sub b).normSq=s) (qB : (q.sub b).normSq=s) :
    let D := b.normSq
    let J := D+r-s
    let K := 4*D*r-J*J
    let g := D*(r+c.normSq-t)-J*(b.dot c)
    let h := b.cross c
    (D*((p.sub c).normSq-t))*(D*((q.sub c).normSq-t))=g*g-K*h*h := by
  let D := b.normSq
  let J := D+r-s
  let K := 4*D*r-J*J
  let g := D*(r+c.normSq-t)-J*(b.dot c)
  let h := b.cross c
  change (D*((p.sub c).normSq-t))*(D*((q.sub c).normSq-t))=g*g-K*h*h
  have dc (z w : Point R) : (z.sub w).normSq=z.normSq+w.normSq-2*(w.dot z) := by
    simp only [Point.normSq,Point.dot,Point.sub]
    grind only
  have dP : 2*(b.dot p)=J := by
    rw [dc,p0] at pB
    dsimp [J,D]
    grind only
  have dQ : 2*(b.dot q)=J := by
    rw [dc,q0] at qB
    dsimp [J,D]
    grind only
  have dotEq : b.dot p=b.dot q := by grind only
  let yp := b.cross p
  let yq := b.cross q
  have yy : yp*yp=yq*yq := by
    have v := norm_dot_cross1155 b p
    have w := norm_dot_cross1155 b q
    rw [p0,dotEq] at v
    rw [q0] at w
    change b.normSq*r=(b.dot q)*(b.dot q)+yp*yp at v
    change b.normSq*r=(b.dot q)*(b.dot q)+yq*yq at w
    grind only
  have yNe : yp-yq≠0 := by
    intro hz
    apply pq
    exact orient_injective1155 b p q D0 dotEq (by change yp=yq;grind only)
  have yOpp := zero_factor_right _ _ yNe (show (yp-yq)*(yp+yq)=0 by grind only)
  have pSq : 4*yp*yp=K := by
    have v := norm_dot_cross1155 b p
    rw [p0] at v
    change D*r=(b.dot p)*(b.dot p)+yp*yp at v
    have ds : (2*(b.dot p))*(2*(b.dot p))=J*J := by rw [dP]
    dsimp [K]
    grind only
  have dd (z : Point R) :
      D*(c.dot z)=(b.dot c)*(b.dot z)+(b.cross c)*(b.cross z) := by
    dsimp [D]
    simp only [Point.normSq,Point.dot,Point.cross]
    grind only
  have atP : D*((p.sub c).normSq-t)=g-2*h*yp := by
    rw [dc,p0]
    have v := dd p
    have j := congrArg (fun x=>x*(b.dot c)) dP
    dsimp [g,h,yp]
    grind only
  have atQ : D*((q.sub c).normSq-t)=g-2*h*yq := by
    rw [dc,q0]
    have v := dd q
    have j := congrArg (fun x=>x*(b.dot c)) dQ
    dsimp [g,h,yq]
    grind only
  rw [atP,atQ]
  calc
    _ = g*g-(4*yp*yp)*h*h := by
      have H : yq = -yp := by grind only
      rw [H]
      grind only
    _ = _ := by rw [pSq]

#print axioms cross_power_product1155
end A359AllOrder
