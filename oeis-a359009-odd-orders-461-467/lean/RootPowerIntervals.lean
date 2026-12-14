import IntCapGeometry

namespace IntCap
open Lean.Grind
open Lean.Grind.OrderedRing
attribute [local instance] Ring.intCast

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

def V.cmul (a b : V) : V :=
  ⟨(a.x.mul b.x).sub (a.y.mul b.y),(a.x.mul b.y).add (a.y.mul b.x)⟩

def V.one : V := ⟨⟨1,1⟩,⟨0,0⟩⟩

def V.pow (x : V) : Nat → V
  | 0 => V.one
  | k+1 => (V.pow x k).cmul x

def Point.cmul (a b : Point F) : Point F :=
  ⟨a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x⟩

def Point.one : Point F := ⟨1,0⟩

def Point.cpow (x : Point F) : Nat → Point F
  | 0 => Point.one
  | k+1 => (Point.cpow x k).cmul x

theorem V.cmul_sound {a b : V} {x y : Point F}
    (ha : Covers a x) (hb : Covers b y) : Covers (a.cmul b) (x.cmul y) :=
  ⟨I.sub_sound (I.mul_sound ha.1 hb.1) (I.mul_sound ha.2 hb.2),
   I.add_sound (I.mul_sound ha.1 hb.2) (I.mul_sound ha.2 hb.1)⟩

theorem V.pow_sound {a : V} {x : Point F} (h : Covers a x) (k : Nat) :
    Covers (a.pow k) (x.cpow k) := by
  induction k with
  | zero => simp [V.pow,Point.cpow,V.one,Point.one,Covers,Contains,Ring.intCast_zero,Ring.intCast_one]
  | succ k ih => exact V.cmul_sound ih h

def Point.scalePow (t : F) (p : Point F) : Point F := ⟨t*p.x,t*p.y⟩

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem Point.scalePow_cmul (q r : F) (a b : Point F) :
    (a.scalePow q).cmul (b.scalePow r) = (a.cmul b).scalePow (q*r) := by
  congr 1 <;> grind [Point.scalePow,Point.cmul]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem Point.cpow_scalePow (q : F) (a : Point F) (k : Nat) :
    (a.scalePow q).cpow k = (a.cpow k).scalePow (q^k) := by
  induction k with
  | zero =>
      change (Point.one:Point F) = (Point.one:Point F).scalePow (q^0)
      congr 1 <;> grind [Point.one,Point.scalePow]
  | succ k ih =>
      change ((a.scalePow q).cpow k).cmul (a.scalePow q) =
        ((a.cpow k).cmul a).scalePow (q^(k+1))
      rw [ih,Point.scalePow_cmul,Semiring.pow_succ]

#print axioms V.cmul
#print axioms V.one
#print axioms V.pow
#print axioms Point.cmul
#print axioms Point.one
#print axioms Point.cpow
#print axioms V.cmul_sound
#print axioms V.pow_sound
#print axioms Point.scalePow
#print axioms Point.scalePow_cmul
#print axioms Point.cpow_scalePow
end IntCap
