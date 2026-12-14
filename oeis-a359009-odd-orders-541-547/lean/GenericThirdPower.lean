import ShellInteger1155
import CrossPowerProduct1155
import CircleOppositeSideClosure
import OddGridIntegerLight1155

namespace Recovery1155
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

def Vdot1155 (b c : V) : I := (b.x.mul c.x).add (b.y.mul c.y)
def Vcross1155 (b c : V) : I := (b.x.mul c.y).sub (b.y.mul c.x)

theorem Vdot_sound1155 {b c : V} {x y : Point R} (bx : Covers b x) (cy : Covers c y) :
    Contains (Vdot1155 b c) (x.dot y) :=
  I.add_sound (I.mul_sound bx.1 cy.1) (I.mul_sound bx.2 cy.2)

theorem Vcross_sound1155 {b c : V} {x y : Point R} (bx : Covers b x) (cy : Covers c y) :
    Contains (Vcross1155 b c) (x.cross y) :=
  I.sub_sound (I.mul_sound bx.1 cy.2) (I.mul_sound bx.2 cy.1)

def ThirdBox1155 (b c : V) (r s t : I) : I :=
  let D := b.normSq
  let J := (D.add r).sub s
  let K := (iscale 4 (D.mul r)).sub J.sq
  let g := (D.mul ((r.add c.normSq).sub t)).sub (J.mul (Vdot1155 b c))
  let h := Vcross1155 b c
  g.sq.sub (K.mul h.sq)

noncomputable def ThirdValue1155 (b c : Point R) (r s t : R) : R :=
  let D := b.normSq
  let J := D+r-s
  let K := 4*D*r-J*J
  let g := D*(r+c.normSq-t)-J*(b.dot c)
  let h := b.cross c
  g*g-K*h*h

theorem third_box_sound1155 {b c : V} {u v : Point R} (bu : Covers b u) (cv : Covers c v)
    {r s t : I} {x y z : R} (rx : Contains r x) (sy : Contains s y) (tz : Contains t z) :
    Contains (ThirdBox1155 b c r s t) (ThirdValue1155 u v x y z) := by
  have D := V.normSq_sound bu
  have J := I.sub_sound (I.add_sound D rx) sy
  have a := iscale_sound 4 (I.mul_sound D rx)
  rw [Ring.intCast_ofNat] at a
  have h := Vcross_sound1155 bu cv
  have K := I.sub_sound a (I.sq_sound J)
  have g := I.sub_sound (I.mul_sound D (I.sub_sound (I.add_sound rx (V.normSq_sound cv)) tz))
    (I.mul_sound J (Vdot_sound1155 bu cv))
  have B := I.sub_sound (I.sq_sound g) (I.mul_sound K (I.sq_sound h))
  change Contains (ThirdBox1155 b c r s t) _ at B
  unfold ThirdValue1155
  unfold Contains at B ⊢
  grind only

theorem third_homogeneous1155 (h : R) (b c : Point R) (r s t : R) :
    ThirdValue1155 (b.scalePow h) (c.scalePow h) (h*h*r) (h*h*s) (h*h*t) =
      (h*h*h*h)*(h*h*h*h)*ThirdValue1155 b c r s t := by
  have bn : (b.scalePow h).normSq=h*h*b.normSq := by simp only [Point.normSq,Point.scalePow];grind only
  have cn : (c.scalePow h).normSq=h*h*c.normSq := by simp only [Point.normSq,Point.scalePow];grind only
  have dt : (b.scalePow h).dot (c.scalePow h)=h*h*(b.dot c) := by simp only [Point.dot,Point.scalePow];grind only
  have cr : (b.scalePow h).cross (c.scalePow h)=h*h*(b.cross c) := by simp only [Point.cross,Point.scalePow];grind only
  unfold ThirdValue1155
  rw [bn,cn,dt,cr]
  grind only

theorem third_power_negative1155 (A B C : Carrier) (ne : A≠B) (p q : Point R)
    (pq : p≠q) (ap : A.has p) (aq : A.has q) (bp : B.has p) (bq : B.has q)
    (test : ThirdValue1155 (B.center.sub A.center) (C.center.sub A.center) A.rsq B.rsq C.rsq<0) :
    (C.power p<0∧0<C.power q)∨(C.power q<0∧0<C.power p) := by
  let b := B.center.sub A.center
  let c := C.center.sub A.center
  let u := p.sub A.center
  let v := q.sub A.center
  have D0 : b.normSq≠0 := by
    intro D
    have eq : A.center=B.center := by
      apply point_ext_rc
      · by_cases h : A.center.x=B.center.x
        · exact h
        · have h' : b.x≠0 := by dsimp [b];simp only [Point.sub];grind only
          have z := norm_positive_of_nonzero_coord b (Or.inl h')
          grind only
      · by_cases h : A.center.y=B.center.y
        · exact h
        · have h' : b.y≠0 := by dsimp [b];simp only [Point.sub];grind only
          have z := norm_positive_of_nonzero_coord b (Or.inr h')
          grind only
    have r : A.rsq=B.rsq := by unfold Carrier.has Carrier.power circlePower at ap bp;rw [eq] at ap;grind only
    exact ne (Carrier.ext_fields eq r)
  have uv : u≠v := by
    intro e
    apply pq
    have x := congrArg Point.x e
    have y := congrArg Point.y e
    dsimp [u,v] at x y
    simp only [Point.sub] at x y
    exact point_ext_rc _ _ (by grind only) (by grind only)
  have shift (x k : Point R) : (x.sub A.center).sub (k.sub A.center)=x.sub k := by
    apply point_ext_rc <;> simp only [Point.sub] <;> grind only
  have a₁ : u.normSq=A.rsq := by change u.normSq-A.rsq=0 at ap;grind only
  have a₂ : v.normSq=A.rsq := by change v.normSq-A.rsq=0 at aq;grind only
  have b₁ : (u.sub b).normSq=B.rsq := by dsimp [u,b];rw [shift];unfold Carrier.has Carrier.power circlePower at bp;grind only
  have b₂ : (v.sub b).normSq=B.rsq := by dsimp [v,b];rw [shift];unfold Carrier.has Carrier.power circlePower at bq;grind only
  have J := cross_power_product1155 b c u v A.rsq B.rsq C.rsq D0 uv a₁ a₂ b₁ b₂
  change (b.normSq*((u.sub c).normSq-C.rsq))*(b.normSq*((v.sub c).normSq-C.rsq)) =
    ThirdValue1155 b c A.rsq B.rsq C.rsq at J
  have p0 : u.sub c=p.sub C.center := shift p C.center
  have q0 : v.sub c=q.sub C.center := shift q C.center
  rw [p0,q0] at J
  change (b.normSq*C.power p)*(b.normSq*C.power q)=_ at J
  have bn := normSq_nonneg b
  have bt : 0<b.normSq := by grind only
  have Q : C.power p*C.power q<0 := by
    by_cases f : C.power p*C.power q<0
    · exact f
    · have y := mul_nonneg (mul_nonneg bn bn) (show 0≤C.power p*C.power q by grind only)
      change ThirdValue1155 b c A.rsq B.rsq C.rsq<0 at test
      grind only
  by_cases hp : C.power p<0
  · left
    refine ⟨hp,?_⟩
    by_cases h : 0<C.power q
    · exact h
    · have K := mul_nonneg (show 0≤ -C.power p by grind only) (show 0≤ -C.power q by grind only)
      grind only
  · right
    have hq : C.power q<0 := by
      by_cases hq : C.power q<0
      · exact hq
      · have K := mul_nonneg (show 0≤C.power p by grind only) (show 0≤C.power q by grind only)
        grind only
    exact ⟨hq,by grind only⟩

end Recovery1155
