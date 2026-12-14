import N235ConditionalClearance
import RootPowerIntervals

namespace N235
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
open Lean.Grind
open Lean.Grind.OrderedRing
open IntCap
attribute [local instance] Ring.intCast


theorem point_ext {F : Type} (a b : Point F) (h1 : a.x=b.x) (h2 : a.y=b.y) : a=b := by
  cases a
  cases b
  simp_all

theorem cmul_assoc {F : Type} [Field F] (a b c : Point F) :
    (a.cmul b).cmul c = a.cmul (b.cmul c) := by
  apply point_ext <;> grind [Point.cmul]

theorem cmul_one_left {F : Type} [Field F] (a : Point F) :
    Point.one.cmul a = a := by
  apply point_ext <;> grind [Point.cmul,Point.one]

theorem cmul_one_right {F : Type} [Field F] (a : Point F) :
    a.cmul Point.one = a := by
  apply point_ext <;> grind [Point.cmul,Point.one]

theorem cpow_add {F : Type} [Field F] (a : Point F) (m n : Nat) :
    a.cpow (m+n) = (a.cpow m).cmul (a.cpow n) := by
  induction n with
  | zero => rw [Nat.add_zero,Point.cpow,cmul_one_right]
  | succ n h => rw [Nat.add_succ,Point.cpow,Point.cpow,h,cmul_assoc]

theorem cpow_norm {F : Type} [Field F] (a : Point F) (n : Nat) :
    (a.cpow n).normSq = a.normSq^n := by
  induction n with
  | zero => grind [Point.cpow,Point.normSq,Point.one]
  | succ n ih =>
    rw [Point.cpow,Semiring.pow_succ,← ih]
    grind [Point.normSq,Point.cmul]

end N235
