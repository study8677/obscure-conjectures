import OddPolygonCheckedSmallOrders
import FastOrder121

namespace A359009.OddPolygonOrder121
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check121 : KernelCensus 121 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 121).2=0 := congrArg Prod.snd H
  rcases FastOrder121.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon121 : HasNoDigon 121 :=
  ordered_phase_no_literal_digon 121 (by decide) (by decide) check121

end A359009.OddPolygonOrder121
