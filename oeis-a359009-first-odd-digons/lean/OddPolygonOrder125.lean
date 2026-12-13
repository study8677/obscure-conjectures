import OddPolygonCheckedSmallOrders
import FastOrder125

namespace A359009.OddPolygonOrder125
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check125 : KernelCensus 125 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 125).2=0 := congrArg Prod.snd H
  rcases FastOrder125.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon125 : HasNoDigon 125 :=
  ordered_phase_no_literal_digon 125 (by decide) (by decide) check125

end A359009.OddPolygonOrder125
