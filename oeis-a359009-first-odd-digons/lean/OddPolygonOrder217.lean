import OddPolygonCheckedSmallOrders
import FastOrder217

namespace A359009.OddPolygonOrder217
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check217 : KernelCensus 217 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 217).2=0 := congrArg Prod.snd H
  rcases FastOrder217.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon217 : HasNoDigon 217 :=
  ordered_phase_no_literal_digon 217 (by decide) (by decide) check217

end A359009.OddPolygonOrder217
