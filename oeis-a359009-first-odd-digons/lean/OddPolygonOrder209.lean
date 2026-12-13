import OddPolygonCheckedSmallOrders
import FastOrder209

namespace A359009.OddPolygonOrder209
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check209 : KernelCensus 209 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 209).2=0 := congrArg Prod.snd H
  rcases FastOrder209.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon209 : HasNoDigon 209 :=
  ordered_phase_no_literal_digon 209 (by decide) (by decide) check209

end A359009.OddPolygonOrder209
