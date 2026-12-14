import EuclideanFrame
import AllOrderDigonAffine

namespace N1155
open A359AllOrder IntCap AwgnCompletion Lean.Grind Lean.Grind.OrderedRing A359Topology
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

private theorem bounded_product1155 (M x y : R)
    (xl : -M≤x) (xr : x≤M) (yl : -M≤y) (yr : y≤M) :
    -(M*M)≤x*y ∧ x*y≤M*M := by
  have a := mul_nonneg (show 0≤M+x by grind) (show 0≤M+y by grind)
  have b := mul_nonneg (show 0≤M-x by grind) (show 0≤M-y by grind)
  have c := mul_nonneg (show 0≤M+x by grind) (show 0≤M-y by grind)
  have d := mul_nonneg (show 0≤M-x by grind) (show 0≤M+y by grind)
  grind

theorem orient_translated_box1155 (w c : Point R) (B : R) :
    ∃ B' : R, ∀ q : Point R,
      (-B<q.x ∧ q.x<B ∧ -B<q.y ∧ q.y<B) →
      let p := orient w (q.sub c);
      -B'<p.x ∧ p.x<B' ∧ -B'<p.y ∧ p.y<B' := by
  let M := B*B+c.x*c.x+c.y*c.y+w.x*w.x+w.y*w.y+2
  let K := 2*M
  have bnn := zsq_nonneg B
  have xnn := zsq_nonneg c.x
  have ynn := zsq_nonneg c.y
  have wnn := zsq_nonneg w.x
  have vnn := zsq_nonneg w.y
  have estimate (z : R) (h : z*z+1≤M) : -M≤z ∧ z≤M := by
    have aa := zsq_nonneg (2*z-1)
    have bb := zsq_nonneg (2*z+1)
    grind
  have Bup := estimate B (by dsimp [M];grind)
  have ccx := estimate c.x (by dsimp [M];grind)
  have ccy := estimate c.y (by dsimp [M];grind)
  have wwx := estimate w.x (by dsimp [M];grind)
  have wwy := estimate w.y (by dsimp [M];grind)
  have MK : M≤K := by dsimp [K,M];grind
  refine ⟨2*(K*K)+1,?_⟩
  intro q qB
  obtain ⟨xL,xR,yL,yR⟩ := qB
  let p := orient w (q.sub c)
  have rx : -K≤q.x-c.x ∧ q.x-c.x≤K := by dsimp [K];grind
  have ry : -K≤q.y-c.y ∧ q.y-c.y≤K := by dsimp [K];grind
  have wxl : -K≤w.x := by grind
  have wyr : w.y≤K := by grind
  have wyl : -K≤w.y := by grind
  have wxr : w.x≤K := by grind
  have XX := bounded_product1155 K w.x (q.x-c.x) wxl wxr rx.1 rx.2
  have YY := bounded_product1155 K w.y (q.y-c.y) wyl wyr ry.1 ry.2
  have XY := bounded_product1155 K w.x (q.y-c.y) wxl wxr ry.1 ry.2
  have YX := bounded_product1155 K w.y (q.x-c.x) wyl wyr rx.1 rx.2
  have px : p.x=w.x*(q.x-c.x)+w.y*(q.y-c.y) := rfl
  have py : p.y=w.x*(q.y-c.y)-w.y*(q.x-c.x) := rfl
  grind

#print axioms orient_translated_box1155
end N1155
