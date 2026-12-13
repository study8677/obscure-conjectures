import OddPolygonLowerThrough143
import OddPolygonOrder145
import OddPolygonOrder147
import OddPolygonOrder149
import OddPolygonOrder151
import OddPolygonOrder153
import OddPolygonOrder155
import OddPolygonOrder157
import OddPolygonOrder159

namespace A359009.OddPolygonLowerThrough159
open Lean.Grind Std OddPolygonCheckedSmallOrders

theorem complete (n : Nat) (L : 3≤n) (U : n≤159) (O : n%2=1) : KernelCensus n := by
  by_cases H : n≤143
  · exact OddPolygonLowerThrough143.complete n L H O
  by_cases H145 : n=145
  · subst n
    exact OddPolygonOrder145.check145
  by_cases H147 : n=147
  · subst n
    exact OddPolygonOrder147.check147
  by_cases H149 : n=149
  · subst n
    exact OddPolygonOrder149.check149
  by_cases H151 : n=151
  · subst n
    exact OddPolygonOrder151.check151
  by_cases H153 : n=153
  · subst n
    exact OddPolygonOrder153.check153
  by_cases H155 : n=155
  · subst n
    exact OddPolygonOrder155.check155
  by_cases H157 : n=157
  · subst n
    exact OddPolygonOrder157.check157
  by_cases H159 : n=159
  · subst n
    exact OddPolygonOrder159.check159
  omega

theorem no_literal_digons_through_159 (n : Nat) (L : 3≤n) (U : n≤159) (O : n%2=1) :
    HasNoDigon n := ordered_phase_no_literal_digon n L O (complete n L U O)

end A359009.OddPolygonLowerThrough159
