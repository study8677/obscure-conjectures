import OddPolygonLowerThrough207
import OddPolygonOrder209
import OddPolygonOrder211
import OddPolygonOrder213
import OddPolygonOrder215
import OddPolygonOrder217
import OddPolygonOrder219
import OddPolygonOrder221
import OddPolygonOrder223

namespace A359009.OddPolygonLowerThrough223
open Lean.Grind Std OddPolygonCheckedSmallOrders

theorem complete (n : Nat) (L : 3≤n) (U : n≤223) (O : n%2=1) : KernelCensus n := by
  by_cases H : n≤207
  · exact OddPolygonLowerThrough207.complete n L H O
  by_cases H209 : n=209
  · subst n
    exact OddPolygonOrder209.check209
  by_cases H211 : n=211
  · subst n
    exact OddPolygonOrder211.check211
  by_cases H213 : n=213
  · subst n
    exact OddPolygonOrder213.check213
  by_cases H215 : n=215
  · subst n
    exact OddPolygonOrder215.check215
  by_cases H217 : n=217
  · subst n
    exact OddPolygonOrder217.check217
  by_cases H219 : n=219
  · subst n
    exact OddPolygonOrder219.check219
  by_cases H221 : n=221
  · subst n
    exact OddPolygonOrder221.check221
  by_cases H223 : n=223
  · subst n
    exact OddPolygonOrder223.check223
  omega

theorem no_literal_digons_through_223 (n : Nat) (L : 3≤n) (U : n≤223) (O : n%2=1) :
    HasNoDigon n := ordered_phase_no_literal_digon n L O (complete n L U O)

end A359009.OddPolygonLowerThrough223
