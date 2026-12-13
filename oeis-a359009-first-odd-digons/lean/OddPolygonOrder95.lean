import OddPolygonCheckedSmallOrders
import FastOrder95

namespace A359009.OddPolygonOrder95
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check95 : KernelCensus 95 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 95).2=0 := congrArg Prod.snd H
  rcases FastOrder95.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon95 : HasNoDigon 95 :=
  ordered_phase_no_literal_digon 95 (by decide) (by decide) check95

end A359009.OddPolygonOrder95
