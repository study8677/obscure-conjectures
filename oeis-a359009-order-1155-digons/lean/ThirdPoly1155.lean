import ShellInteger1155
import GridWitness1155
import CrossPowerProduct1155
import CircleOppositeSideClosure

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

structure ThirdWitness1155 where
  d : Nat
  e : Nat
  i : Nat
  a : Fin 1155
  b : Fin 1155
  c : Fin 1155
  d' : Fin 1155
  x : Fin 1155
  y : Fin 1155

def ThirdWitness1155.box (W : ThirdWitness1155) : I :=
  let a := WitnessBox1155 W.a
  let b := WitnessBox1155 W.b
  let c := WitnessBox1155 W.c
  let d := WitnessBox1155 W.d'
  let x := WitnessBox1155 W.x
  let y := WitnessBox1155 W.y
  ThirdBox1155 ((c.add d).sub (a.add b)) ((x.add y).sub (a.add b))
    (a.sub b).normSq (c.sub d).normSq (x.sub y).normSq

theorem real_third_box1155 (P : Polygon 1155)
    (H : Covers N1155.seedBox (P.gen.scalePow (N1155.seedScale:R))) (W : ThirdWitness1155)
    (ab : W.a≠W.b) (cd : W.c≠W.d') (xy : W.x≠W.y) (check : W.box.hi<0) :
    let A := P.chord W.a W.b ab
    let B := P.chord W.c W.d' cd
    let C := P.chord W.x W.y xy
    ThirdValue1155 (B.center.sub A.center) (C.center.sub A.center) A.rsq B.rsq C.rsq<0 := by
  let a := P.vert W.a
  let b := P.vert W.b
  let c := P.vert W.c
  let d := P.vert W.d'
  let x := P.vert W.x
  let y := P.vert W.y
  let h := (N1155.seedScale:R)
  have hp : 0<h := pos_intCast_of_pos _ (by decide)
  have h2 := mul_pos hp hp
  have h4 : 0<h*h*h*h := mul_pos (mul_pos h2 hp) hp
  have h8 := mul_pos h4 h4
  have CV := witness_boxes_sound1155 P H
  have Z := third_box_sound1155
    (V.sub_sound (V.add_sound (CV W.c) (CV W.d')) (V.add_sound (CV W.a) (CV W.b)))
    (V.sub_sound (V.add_sound (CV W.x) (CV W.y)) (V.add_sound (CV W.a) (CV W.b)))
    (V.normSq_sound (V.sub_sound (CV W.a) (CV W.b)))
    (V.normSq_sound (V.sub_sound (CV W.c) (CV W.d')))
    (V.normSq_sound (V.sub_sound (CV W.x) (CV W.y)))
  have va (v w : Point R) : (v.scalePow h).add (w.scalePow h)=(v.add w).scalePow h := by
    apply point_ext_rc <;> simp only [Point.add,Point.scalePow] <;> grind only
  have vs (v w : Point R) : (v.scalePow h).sub (w.scalePow h)=(v.sub w).scalePow h := by
    apply point_ext_rc <;> simp only [Point.sub,Point.scalePow] <;> grind only
  have vn (v : Point R) : (v.scalePow h).normSq=h*h*v.normSq := by
    simp only [Point.normSq,Point.scalePow];grind only
  change Contains W.box (ThirdValue1155
    (((c.scalePow h).add (d.scalePow h)).sub ((a.scalePow h).add (b.scalePow h)))
    (((x.scalePow h).add (y.scalePow h)).sub ((a.scalePow h).add (b.scalePow h)))
    (((a.scalePow h).sub (b.scalePow h)).normSq)
    (((c.scalePow h).sub (d.scalePow h)).normSq)
    (((x.scalePow h).sub (y.scalePow h)).normSq)) at Z
  simp only [va,vs,vn,third_homogeneous1155] at Z
  let Q := ThirdValue1155 ((c.add d).sub (a.add b)) ((x.add y).sub (a.add b))
    (a.sub b).normSq (c.sub d).normSq (x.sub y).normSq
  change Q<0
  have B : (h*h*h*h)*(h*h*h*h)*Q≤(W.box.hi:R) := Z.2
  have N : (W.box.hi:R)<0 := neg_intCast_of_neg _ check
  by_cases f : Q<0
  · exact f
  · have pos := mul_nonneg (show 0≤(h*h*h*h)*(h*h*h*h) by grind only) (show 0≤Q by grind only)
    grind only

#print axioms real_third_box1155
end Recovery1155
