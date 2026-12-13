import OddPolygonLowerThrough191
import OddPolygonOrder193
import OddPolygonOrder195
import OddPolygonOrder197
import OddPolygonOrder199
import OddPolygonOrder201
import OddPolygonOrder203
import OddPolygonOrder205
import OddPolygonOrder207

namespace A359009.OddPolygonLowerThrough207
open Lean.Grind Std OddPolygonCheckedSmallOrders

theorem complete (n : Nat) (L : 3≤n) (U : n≤207) (O : n%2=1) : KernelCensus n := by
  by_cases H : n≤191
  · exact OddPolygonLowerThrough191.complete n L H O
  by_cases H193 : n=193
  · subst n
    exact OddPolygonOrder193.check193
  by_cases H195 : n=195
  · subst n
    exact OddPolygonOrder195.check195
  by_cases H197 : n=197
  · subst n
    exact OddPolygonOrder197.check197
  by_cases H199 : n=199
  · subst n
    exact OddPolygonOrder199.check199
  by_cases H201 : n=201
  · subst n
    exact OddPolygonOrder201.check201
  by_cases H203 : n=203
  · subst n
    exact OddPolygonOrder203.check203
  by_cases H205 : n=205
  · subst n
    exact OddPolygonOrder205.check205
  by_cases H207 : n=207
  · subst n
    exact OddPolygonOrder207.check207
  omega

theorem no_literal_digons_through_207 (n : Nat) (L : 3≤n) (U : n≤207) (O : n%2=1) :
    HasNoDigon n := ordered_phase_no_literal_digon n L O (complete n L U O)

end A359009.OddPolygonLowerThrough207
