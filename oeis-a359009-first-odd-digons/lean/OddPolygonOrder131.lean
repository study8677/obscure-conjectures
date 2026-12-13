import OddPolygonCheckedSmallOrders
import FastOrder131

namespace A359009.OddPolygonOrder131
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check131 : KernelCensus 131 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 131).2=0 := congrArg Prod.snd H
  rcases FastOrder131.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon131 : HasNoDigon 131 :=
  ordered_phase_no_literal_digon 131 (by decide) (by decide) check131

end A359009.OddPolygonOrder131
