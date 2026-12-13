import OddPolygonCheckedSmallOrders
import FastOrder93

namespace A359009.OddPolygonOrder93
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check93 : KernelCensus 93 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 93).2=0 := congrArg Prod.snd H
  rcases FastOrder93.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon93 : HasNoDigon 93 :=
  ordered_phase_no_literal_digon 93 (by decide) (by decide) check93

end A359009.OddPolygonOrder93
