import OddPolygonLowerThrough111
import OddPolygonOrder113
import OddPolygonOrder115
import OddPolygonOrder117
import OddPolygonOrder119
import OddPolygonOrder121
import OddPolygonOrder123
import OddPolygonOrder125
import OddPolygonOrder127

namespace A359009.OddPolygonLowerThrough127
open Lean.Grind Std OddPolygonCheckedSmallOrders

theorem complete (n : Nat) (L : 3≤n) (U : n≤127) (O : n%2=1) : KernelCensus n := by
  by_cases H : n≤111
  · exact OddPolygonLowerThrough111.complete n L H O
  by_cases H113 : n=113
  · subst n
    exact OddPolygonOrder113.check113
  by_cases H115 : n=115
  · subst n
    exact OddPolygonOrder115.check115
  by_cases H117 : n=117
  · subst n
    exact OddPolygonOrder117.check117
  by_cases H119 : n=119
  · subst n
    exact OddPolygonOrder119.check119
  by_cases H121 : n=121
  · subst n
    exact OddPolygonOrder121.check121
  by_cases H123 : n=123
  · subst n
    exact OddPolygonOrder123.check123
  by_cases H125 : n=125
  · subst n
    exact OddPolygonOrder125.check125
  by_cases H127 : n=127
  · subst n
    exact OddPolygonOrder127.check127
  omega

theorem no_literal_digons_through_127 (n : Nat) (L : 3≤n) (U : n≤127) (O : n%2=1) :
    HasNoDigon n := ordered_phase_no_literal_digon n L O (complete n L U O)

end A359009.OddPolygonLowerThrough127
