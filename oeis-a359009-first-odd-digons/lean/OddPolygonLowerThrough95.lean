import OddPolygonLowerThrough85
import OddPolygonOrder87
import OddPolygonOrder89
import OddPolygonOrder91
import OddPolygonOrder93
import OddPolygonOrder95

namespace A359009.OddPolygonLowerThrough95
open Lean.Grind Std OddPolygonCheckedSmallOrders

theorem complete (n : Nat) (L : 3≤n) (U : n≤95) (O : n%2=1) : KernelCensus n := by
  by_cases H : n≤85
  · exact OddPolygonLowerThrough85.complete n L H O
  by_cases H87 : n=87
  · subst n
    exact OddPolygonOrder87.check87
  by_cases H89 : n=89
  · subst n
    exact OddPolygonOrder89.check89
  by_cases H91 : n=91
  · subst n
    exact OddPolygonOrder91.check91
  by_cases H93 : n=93
  · subst n
    exact OddPolygonOrder93.check93
  by_cases H95 : n=95
  · subst n
    exact OddPolygonOrder95.check95
  omega

theorem no_literal_digons_through_95 (n : Nat) (L : 3≤n) (U : n≤95) (O : n%2=1) :
    HasNoDigon n := ordered_phase_no_literal_digon n L O (complete n L U O)

end A359009.OddPolygonLowerThrough95
