import OddPolygonLowerThrough127
import OddPolygonOrder129
import OddPolygonOrder131
import OddPolygonOrder133
import OddPolygonOrder135
import OddPolygonOrder137
import OddPolygonOrder139
import OddPolygonOrder141
import OddPolygonOrder143

namespace A359009.OddPolygonLowerThrough143
open Lean.Grind Std OddPolygonCheckedSmallOrders

theorem complete (n : Nat) (L : 3≤n) (U : n≤143) (O : n%2=1) : KernelCensus n := by
  by_cases H : n≤127
  · exact OddPolygonLowerThrough127.complete n L H O
  by_cases H129 : n=129
  · subst n
    exact OddPolygonOrder129.check129
  by_cases H131 : n=131
  · subst n
    exact OddPolygonOrder131.check131
  by_cases H133 : n=133
  · subst n
    exact OddPolygonOrder133.check133
  by_cases H135 : n=135
  · subst n
    exact OddPolygonOrder135.check135
  by_cases H137 : n=137
  · subst n
    exact OddPolygonOrder137.check137
  by_cases H139 : n=139
  · subst n
    exact OddPolygonOrder139.check139
  by_cases H141 : n=141
  · subst n
    exact OddPolygonOrder141.check141
  by_cases H143 : n=143
  · subst n
    exact OddPolygonOrder143.check143
  omega

theorem no_literal_digons_through_143 (n : Nat) (L : 3≤n) (U : n≤143) (O : n%2=1) :
    HasNoDigon n := ordered_phase_no_literal_digon n L O (complete n L U O)

end A359009.OddPolygonLowerThrough143
