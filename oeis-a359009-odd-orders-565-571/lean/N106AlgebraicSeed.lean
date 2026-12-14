import CompletionIVT
import RootPowerIntervals

namespace N106
open Lean.Grind
open Lean.Grind.OrderedRing
open IntCap AwgnCompletion A359IVT
attribute [local instance] Ring.intCast

local notation "R" => RatCompletion

def imaged (K t : R) : Point R :=
  ⟨K*K-t*t,2*K*t⟩

def rawInt (K t : Int) : Int × Int :=
  (K*K-t*t, 2*K*t)

def mulInt (a b : Int × Int) : Int × Int :=
  (a.1*b.1-a.2*b.2, a.1*b.2+a.2*b.1)

def powInt (a : Int × Int) : Nat → Int × Int
  | 0 => (1,0)
  | k+1 => mulInt (powInt a k) a

def castPoint (p : Int × Int) : Point R := ⟨(p.1:R),(p.2:R)⟩

theorem castTwoR : ((2:Int):R) = (2:R) := Ring.intCast_ofNat 2

theorem rawInt_cast (K t : Int) : castPoint (rawInt K t) = imaged (K:R) (t:R) := by
  simp [castPoint,rawInt,imaged,Ring.intCast_sub,Ring.intCast_mul,castTwoR]

theorem mulInt_cast (a b : Int × Int) :
    castPoint (mulInt a b) = (castPoint a).cmul (castPoint b) := by
  simp [castPoint,mulInt,Point.cmul,Ring.intCast_sub,Ring.intCast_add,Ring.intCast_mul]

theorem powInt_cast (a : Int × Int) (k : Nat) :
    castPoint (powInt a k) = (castPoint a).cpow k := by
  induction k with
  | zero => simp [powInt,Point.cpow,castPoint,Point.one,Ring.intCast_zero,Ring.intCast_one]
  | succ j ih => rw [powInt,Point.cpow,mulInt_cast,ih]

theorem imaged_x_limit (K : R) (t : Nat → R) (a : R) (h : RealConverges t a) :
    RealConverges (fun n => (imaged K (t n)).x) (imaged K a).x := by
  exact limit_sub _ _ _ _ (limit_const (K*K)) (limit_mul _ _ _ _ h h)

theorem imaged_y_limit (K : R) (t : Nat → R) (a : R) (h : RealConverges t a) :
    RealConverges (fun n => (imaged K (t n)).y) (imaged K a).y := by
  exact limit_mul _ _ _ _ (limit_const (2*K)) h

theorem limits_cmul (p q : Nat → Point R) (a b : Point R)
    (px : RealConverges (fun n => (p n).x) a.x)
    (py : RealConverges (fun n => (p n).y) a.y)
    (qx : RealConverges (fun n => (q n).x) b.x)
    (qy : RealConverges (fun n => (q n).y) b.y) :
    RealConverges (fun n => ((p n).cmul (q n)).x) (a.cmul b).x ∧
      RealConverges (fun n => ((p n).cmul (q n)).y) (a.cmul b).y :=
  ⟨limit_sub _ _ _ _ (limit_mul _ _ _ _ px qx) (limit_mul _ _ _ _ py qy),
   limit_add _ _ _ _ (limit_mul _ _ _ _ px qy) (limit_mul _ _ _ _ py qx)⟩

theorem limits_cpow (p : Nat → Point R) (a : Point R)
    (px : RealConverges (fun n => (p n).x) a.x)
    (py : RealConverges (fun n => (p n).y) a.y) (k : Nat) :
    RealConverges (fun n => ((p n).cpow k).x) (a.cpow k).x ∧
      RealConverges (fun n => ((p n).cpow k).y) (a.cpow k).y := by
  induction k with
  | zero => exact ⟨limit_const (1:R),limit_const (0:R)⟩
  | succ n ih => exact limits_cmul _ _ _ _ ih.1 ih.2 px py

end N106
