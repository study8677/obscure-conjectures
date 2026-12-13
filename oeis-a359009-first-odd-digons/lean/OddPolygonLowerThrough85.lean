import OddPolygonLowerThrough79Fast
import OddPolygonOrder81
import OddPolygonOrder83
import OddPolygonOrder85

namespace A359009.OddPolygonLowerThrough85
open Lean.Grind Std OddPolygonCheckedSmallOrders

theorem complete (n : Nat) (L : 3≤n) (U : n≤85) (O : n%2=1) : KernelCensus n := by
  by_cases H : n≤79
  · exact OddPolygonLowerThrough79Fast.complete n L H O
  by_cases H81 : n=81
  · subst n
    exact OddPolygonOrder81.check81
  by_cases H83 : n=83
  · subst n
    exact OddPolygonOrder83.check83
  by_cases H85 : n=85
  · subst n
    exact OddPolygonOrder85.check85
  omega

theorem no_literal_digons_through_85 (n : Nat) (L : 3≤n) (U : n≤85) (O : n%2=1) :
    HasNoDigon n := ordered_phase_no_literal_digon n L O (complete n L U O)

end A359009.OddPolygonLowerThrough85
