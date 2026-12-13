import OddPolygonLowerThrough223
import OddPolygonOrder225
import OddPolygonOrder227
import OddPolygonOrder229
import OddPolygonOrder231
import OddPolygonOrder233

namespace A359009.OddPolygonLowerThrough233
open Lean.Grind Std OddPolygonCheckedSmallOrders

theorem complete (n : Nat) (L : 3≤n) (U : n≤233) (O : n%2=1) : KernelCensus n := by
  by_cases H : n≤223
  · exact OddPolygonLowerThrough223.complete n L H O
  by_cases H225 : n=225
  · subst n
    exact OddPolygonOrder225.check225
  by_cases H227 : n=227
  · subst n
    exact OddPolygonOrder227.check227
  by_cases H229 : n=229
  · subst n
    exact OddPolygonOrder229.check229
  by_cases H231 : n=231
  · subst n
    exact OddPolygonOrder231.check231
  by_cases H233 : n=233
  · subst n
    exact OddPolygonOrder233.check233
  omega

theorem no_literal_digons_through_233 (n : Nat) (L : 3≤n) (U : n≤233) (O : n%2=1) :
    HasNoDigon n := ordered_phase_no_literal_digon n L O (complete n L U O)

end A359009.OddPolygonLowerThrough233
