import OddPolygonCheckedSmallOrders
import FastOrder183

namespace A359009.OddPolygonOrder183
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check183 : KernelCensus 183 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 183).2=0 := congrArg Prod.snd H
  rcases FastOrder183.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon183 : HasNoDigon 183 :=
  ordered_phase_no_literal_digon 183 (by decide) (by decide) check183

end A359009.OddPolygonOrder183
