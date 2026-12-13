import OddPolygonCheckedSmallOrders
import FastOrder189

namespace A359009.OddPolygonOrder189
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check189 : KernelCensus 189 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 189).2=0 := congrArg Prod.snd H
  rcases FastOrder189.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon189 : HasNoDigon 189 :=
  ordered_phase_no_literal_digon 189 (by decide) (by decide) check189

end A359009.OddPolygonOrder189
