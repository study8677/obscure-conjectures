import CrossPowerProduct1155
import ShellConcavity1155
import AllOrderDigonFiniteArrangement

namespace Recovery1155
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

theorem two_common_chord_identity1155 (n p q : Point R) (r s : R)
    (D0 : n.normSq≠0) (pq : p≠q)
    (rp : p.normSq=r) (rq : q.normSq=r)
    (sp : (p.sub n).normSq=s) (sq : (q.sub n).normSq=s) :
    n.normSq*(p.sub q).normSq=4*n.normSq*r-(n.normSq+r-s)*(n.normSq+r-s) := by
  let D := n.normSq
  let J := D+r-s
  have dc (z w : Point R) : (z.sub w).normSq=z.normSq+w.normSq-2*(w.dot z) := by
    simp only [Point.normSq,Point.dot,Point.sub]
    grind only
  have X : 2*(n.dot p)=J := by rw [dc,rp] at sp;dsimp [J,D];grind only
  have Y : 2*(n.dot q)=J := by rw [dc,rq] at sq;dsimp [J,D];grind only
  have H : n.dot p=n.dot q := by grind only
  let t := n.cross p
  let u := n.cross q
  have A := norm_dot_cross1155 n p
  have B := norm_dot_cross1155 n q
  rw [rp] at A
  rw [rq,←H] at B
  change D*r=(n.dot p)*(n.dot p)+t*t at A
  change D*r=(n.dot p)*(n.dot p)+u*u at B
  have S : t*t=u*u := by grind only
  have Z : t-u≠0 := by
    intro e
    exact pq (orient_injective1155 n p q D0 H (by change t=u;grind only))
  have N := zero_factor_right _ _ Z (show (t-u)*(t+u)=0 by grind only)
  have F := norm_dot_cross1155 n (p.sub q)
  have x0 : n.dot (p.sub q)=0 := by simp only [Point.dot,Point.sub] at H ⊢;grind only
  have y0 : n.cross (p.sub q)=t-u := by dsimp [t,u];simp only [Point.cross,Point.sub];grind only
  rw [x0,y0] at F
  have W : (2*(n.dot p))*(2*(n.dot p))=J*J := by rw [X]
  change D*(p.sub q).normSq=4*D*r-J*J
  change D*(p.sub q).normSq=0*0+(t-u)*(t-u) at F
  grind only

theorem two_circle_shell_necessary1155 (A B : Carrier) (ne : A≠B) (p q : Point R)
    (pq : p≠q) (pa : A.has p) (qa : A.has q) (pb : B.has p) (qb : B.has q)
    (r s c : R) (r0 : 0≤r) (s0 : 0≤s) (ar : A.rsq=r*r) (bs : B.rsq=s*s)
    (w : (p.sub q).normSq≤A.rsq*(2-2*c)) :
    let D := (B.center.sub A.center).normSq
    (s-r)*(s-r)≤D ∧ D≤(s+r)*(s+r) ∧ shellGap1155 D (r*r) (s*s) ((1-c)/2)≤0 := by
  let n := B.center.sub A.center
  let x := p.sub A.center
  let y := q.sub A.center
  let D := n.normSq
  have n0 : n.normSq≠0 := by
    intro zero
    have center : A.center=B.center := by
      apply point_ext_rc
      · by_cases xx : A.center.x=B.center.x
        · exact xx
        · have h0 : n.x≠0 := by dsimp [n];simp only [Point.sub];grind only
          have R0 := norm_positive_of_nonzero_coord n (Or.inl h0)
          grind only
      · by_cases yy : A.center.y=B.center.y
        · exact yy
        · have h0 : n.y≠0 := by dsimp [n];simp only [Point.sub];grind only
          have R0 := norm_positive_of_nonzero_coord n (Or.inr h0)
          grind only
    have l : A.rsq=B.rsq := by unfold Carrier.has Carrier.power circlePower at pa pb;rw [center] at pa;grind only
    exact ne (Carrier.ext_fields center l)
  have xneq : x≠y := by
    intro e
    apply pq
    apply point_ext_rc
    · have r := congrArg Point.x e
      dsimp [x,y] at r
      simp only [Point.sub] at r
      grind only
    · have r := congrArg Point.y e
      dsimp [x,y] at r
      simp only [Point.sub] at r
      grind only
  have xr : x.normSq=r*r := by change x.normSq-A.rsq=0 at pa;grind only
  have yr : y.normSq=r*r := by change y.normSq-A.rsq=0 at qa;grind only
  have undo (z : Point R) : (z.sub A.center).sub n=z.sub B.center := by
    apply point_ext_rc <;> dsimp [n] <;> simp only [Point.sub] <;> grind only
  have xs : (x.sub n).normSq=s*s := by dsimp [x];rw [undo];unfold Carrier.has Carrier.power circlePower at pb;grind only
  have ys : (y.sub n).normSq=s*s := by dsimp [y];rw [undo];unfold Carrier.has Carrier.power circlePower at qb;grind only
  have C := two_common_chord_identity1155 n x y (r*r) (s*s) n0 xneq xr yr xs ys
  have E : x.sub y=p.sub q := by
    apply point_ext_rc <;> dsimp [x,y] <;> simp only [Point.sub] <;> grind only
  rw [E] at C
  change D*(p.sub q).normSq=4*D*(r*r)-(D+r*r-s*s)*(D+r*r-s*s) at C
  have DN : 0≤D := normSq_nonneg n
  have K : 0≤D*(p.sub q).normSq := mul_nonneg DN (normSq_nonneg _)
  let lo := (s-r)*(s-r)
  let hi := (s+r)*(s+r)
  have lohi : lo≤hi := by
    have v := mul_nonneg r0 s0
    dsimp [lo,hi]
    grind only
  have factor : (D-lo)*(hi-D)=D*(p.sub q).normSq := by dsimp [lo,hi];rw [C];grind only
  have a : lo≤D := by
    by_cases f : lo≤D
    · exact f
    · have J := mul_neg_of_neg_of_pos (show D-lo<0 by grind only) (show 0<hi-D by grind only)
      grind only
  have b : D≤hi := by
    by_cases f : D≤hi
    · exact f
    · have J := mul_neg_of_pos_of_neg (show 0<D-lo by grind only) (show hi-D<0 by grind only)
      grind only
  refine ⟨a,b,?_⟩
  have T := mul_nonneg DN (show 0≤r*r*(2-2*c)-(p.sub q).normSq by rw [←ar];grind only)
  change shellGap1155 D (r*r) (s*s) ((1-c)/2)≤0
  unfold shellGap1155 shellDisc1155
  grind only

#print axioms two_circle_shell_necessary1155
end Recovery1155
