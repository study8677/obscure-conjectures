import IntCapSound

namespace IntCap
open Lean.Grind
open Lean.Grind.OrderedRing
attribute [local instance] Ring.intCast

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

structure Point (F : Type) where
  x : F
  y : F

def Point.add (a b : Point F) : Point F := ⟨a.x+b.x,a.y+b.y⟩
def Point.sub (a b : Point F) : Point F := ⟨a.x-b.x,a.y-b.y⟩
def Point.dot (a b : Point F) : F := a.x*b.x+a.y*b.y
def Point.cross (a b : Point F) : F := a.x*b.y-a.y*b.x
def Point.normSq (a : Point F) : F := a.x*a.x+a.y*a.y
def Covers (a : V) (p : Point F) : Prop := Contains a.x p.x ∧ Contains a.y p.y

theorem V.add_sound {a b : V} {u v : Point F} (ha : Covers a u) (hb : Covers b v) :
    Covers (a.add b) (u.add v) :=
  ⟨I.add_sound ha.1 hb.1,I.add_sound ha.2 hb.2⟩

theorem V.sub_sound {a b : V} {u v : Point F} (ha : Covers a u) (hb : Covers b v) :
    Covers (a.sub b) (u.sub v) :=
  ⟨I.sub_sound ha.1 hb.1,I.sub_sound ha.2 hb.2⟩

theorem V.dot_sound {a b : V} {u v : Point F} (ha : Covers a u) (hb : Covers b v) :
    Contains (a.dot b) (u.dot v) :=
  I.add_sound (I.mul_sound ha.1 hb.1) (I.mul_sound ha.2 hb.2)

theorem V.cross_sound {a b : V} {u v : Point F} (ha : Covers a u) (hb : Covers b v) :
    Contains (a.cross b) (u.cross v) :=
  I.sub_sound (I.mul_sound ha.1 hb.2) (I.mul_sound ha.2 hb.1)

theorem V.normSq_sound {a : V} {u : Point F} (ha : Covers a u) :
    Contains a.normSq u.normSq :=
  I.add_sound (I.sq_sound ha.1) (I.sq_sound ha.2)

theorem projection_identity (A C w Z : Point F) (T : F) :
    (w.dot (Z.sub A)+w.dot (A.sub C))*(w.dot (Z.sub A)+w.dot (A.sub C)) +
    (w.cross (Z.sub A)+w.cross (A.sub C))*(w.cross (Z.sub A)+w.cross (A.sub C)) -
    w.normSq*T = w.normSq*((Z.sub C).normSq-T) := by
  grind [Point.dot,Point.cross,Point.sub,Point.normSq]

theorem power_sound (roots : Array V) (s : Nat → Point F)
    (xBox yBox : I) (Z : Point F) (i j : Nat)
    (H0 : Covers roots[0]! (s 0)) (H5 : Covers roots[5]! (s 5))
    (H10 : Covers roots[10]! (s 10)) (H74 : Covers roots[74]! (s 74))
    (Hi : Covers roots[i]! (s i)) (Hj : Covers roots[j]! (s j))
    (hx : Contains xBox.up ((((s 10).add (s 74)).sub ((s 0).add (s 5))).dot
        (Z.sub ((s 0).add (s 5)))))
    (hy : Contains yBox.up ((((s 10).add (s 74)).sub ((s 0).add (s 5))).cross
        (Z.sub ((s 0).add (s 5))))) :
    let A := (s 0).add (s 5)
    let B := (s 10).add (s 74)
    let C := (s i).add (s j)
    let T := ((s i).sub (s j)).normSq
    Contains (power roots xBox yBox i j)
      ((B.sub A).normSq*((Z.sub C).normSq-T)) := by
  let A := (s 0).add (s 5)
  let B := (s 10).add (s 74)
  let C := (s i).add (s j)
  let T := ((s i).sub (s j)).normSq
  have a := V.add_sound H0 H5
  have b := V.add_sound H10 H74
  have c := V.add_sound Hi Hj
  have w := V.sub_sound b a
  have D := V.normSq_sound w
  have q := V.sub_sound a c
  have r := V.normSq_sound (V.sub_sound Hi Hj)
  have p := I.sub_sound
    (I.add_sound (I.sq_sound (I.add_sound hx (V.dot_sound w q)))
      (I.sq_sound (I.add_sound hy (V.cross_sound w q)))) (I.mul_sound D r)
  change Contains (power roots xBox yBox i j) ((B.sub A).normSq*((Z.sub C).normSq-T))
  rw [← projection_identity A C (B.sub A) Z T]
  exact p

#print axioms Point.add
#print axioms Point.sub
#print axioms Point.dot
#print axioms Point.cross
#print axioms Point.normSq
#print axioms Covers
#print axioms V.add_sound
#print axioms V.sub_sound
#print axioms V.dot_sound
#print axioms V.cross_sound
#print axioms V.normSq_sound
#print axioms projection_identity
#print axioms power_sound

end IntCap
