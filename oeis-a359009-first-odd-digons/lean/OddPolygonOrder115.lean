import OddPolygonCheckedSmallOrders
import FastOrder115

namespace A359009.OddPolygonOrder115
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check115 : KernelCensus 115 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 115).2=0 := congrArg Prod.snd H
  rcases FastOrder115.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon115 : HasNoDigon 115 :=
  ordered_phase_no_literal_digon 115 (by decide) (by decide) check115

end A359009.OddPolygonOrder115
