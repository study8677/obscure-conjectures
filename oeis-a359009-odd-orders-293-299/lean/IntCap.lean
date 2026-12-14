import Lean

namespace IntCap

def scale : Int := 1000000000000

structure I where
  lo : Int
  hi : Int
deriving Repr, Inhabited

structure V where
  x : I
  y : I
deriving Repr, Inhabited

def I.add (a b : I) : I := ⟨a.lo+b.lo,a.hi+b.hi⟩
def I.neg (a : I) : I := ⟨-a.hi,-a.lo⟩
def I.sub (a b : I) : I := a.add b.neg
def I.mul (a b : I) : I :=
  let x := a.lo*b.lo
  let y := a.lo*b.hi
  let z := a.hi*b.lo
  let w := a.hi*b.hi
  ⟨min (min x y) (min z w),max (max x y) (max z w)⟩
def I.sq (a : I) : I :=
  let x := a.lo*a.lo
  let y := a.hi*a.hi
  ⟨if a.lo ≤ 0 ∧ 0 ≤ a.hi then 0 else min x y, max x y⟩
def I.up (a : I) : I := ⟨scale*a.lo,scale*a.hi⟩
def I.strict (a : I) : Bool := decide (a.hi < 0) || decide (0 < a.lo)
def V.add (a b : V) : V := ⟨a.x.add b.x,a.y.add b.y⟩
def V.sub (a b : V) : V := ⟨a.x.sub b.x,a.y.sub b.y⟩
def V.dot (a b : V) : I := (a.x.mul b.x).add (a.y.mul b.y)
def V.cross (a b : V) : I := (a.x.mul b.y).sub (a.y.mul b.x)
def V.normSq (a : V) : I := a.x.sq.add a.y.sq

def power (roots : Array V) (xBox yBox : I) (i j : Nat) : I :=
  let A := roots[0]!.add roots[5]!
  let B := roots[10]!.add roots[74]!
  let w := B.sub A
  let D := w.normSq
  let C := roots[i]!.add roots[j]!
  let r2 := (roots[i]!.sub roots[j]!).normSq
  let q := A.sub C
  let X := xBox.up.add (w.dot q)
  let Y := yBox.up.add (w.cross q)
  (X.sq.add Y.sq).sub (D.mul r2)

def test (roots : Array V) (xBox yBox : I) (i j : Nat) : Bool :=
  if i < j ∧ (i,j) ≠ (0,5) ∧ (i,j) ≠ (10,74) then
    (power roots xBox yBox i j).strict
  else true

end IntCap
