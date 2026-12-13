import OddPolygonLowerThrough175
import OddPolygonOrder177
import OddPolygonOrder179
import OddPolygonOrder181
import OddPolygonOrder183
import OddPolygonOrder185
import OddPolygonOrder187
import OddPolygonOrder189
import OddPolygonOrder191

namespace A359009.OddPolygonLowerThrough191
open Lean.Grind Std OddPolygonCheckedSmallOrders

theorem complete (n : Nat) (L : 3≤n) (U : n≤191) (O : n%2=1) : KernelCensus n := by
  by_cases H : n≤175
  · exact OddPolygonLowerThrough175.complete n L H O
  by_cases H177 : n=177
  · subst n
    exact OddPolygonOrder177.check177
  by_cases H179 : n=179
  · subst n
    exact OddPolygonOrder179.check179
  by_cases H181 : n=181
  · subst n
    exact OddPolygonOrder181.check181
  by_cases H183 : n=183
  · subst n
    exact OddPolygonOrder183.check183
  by_cases H185 : n=185
  · subst n
    exact OddPolygonOrder185.check185
  by_cases H187 : n=187
  · subst n
    exact OddPolygonOrder187.check187
  by_cases H189 : n=189
  · subst n
    exact OddPolygonOrder189.check189
  by_cases H191 : n=191
  · subst n
    exact OddPolygonOrder191.check191
  omega

theorem no_literal_digons_through_191 (n : Nat) (L : 3≤n) (U : n≤191) (O : n%2=1) :
    HasNoDigon n := ordered_phase_no_literal_digon n L O (complete n L U O)

end A359009.OddPolygonLowerThrough191
