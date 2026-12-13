import OddPolygonCheckedSmallOrders
import FastOrder233

namespace A359009.OddPolygonOrder233
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check233 : KernelCensus 233 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 233).2=0 := congrArg Prod.snd H
  rcases FastOrder233.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon233 : HasNoDigon 233 :=
  ordered_phase_no_literal_digon 233 (by decide) (by decide) check233

end A359009.OddPolygonOrder233
