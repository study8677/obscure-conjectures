import OddPolygonLowerThrough69
import OddPolygonOrder71
import OddPolygonOrder73
import OddPolygonOrder75
import OddPolygonOrder77
import OddPolygonOrder79

namespace A359009.OddPolygonLowerThrough79Fast
open Lean.Grind Std OddPolygonCheckedSmallOrders

theorem complete (n : Nat) (L : 3≤n) (U : n≤79) (O : n%2=1) : KernelCensus n := by
  by_cases H : n≤69
  · exact OddPolygonLowerThrough69.complete n L H O
  by_cases H71 : n=71
  · subst n
    exact OddPolygonOrder71.check71
  by_cases H73 : n=73
  · subst n
    exact OddPolygonOrder73.check73
  by_cases H75 : n=75
  · subst n
    exact OddPolygonOrder75.check75
  by_cases H77 : n=77
  · subst n
    exact OddPolygonOrder77.check77
  by_cases H79 : n=79
  · subst n
    exact OddPolygonOrder79.check79
  omega

theorem no_literal_digons_through_79 (n : Nat) (L : 3≤n) (U : n≤79) (O : n%2=1) :
    HasNoDigon n := ordered_phase_no_literal_digon n L O (complete n L U O)

end A359009.OddPolygonLowerThrough79Fast
