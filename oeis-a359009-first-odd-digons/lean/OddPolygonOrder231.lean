import OddPolygonCheckedSmallOrders
import FastOrder231

namespace A359009.OddPolygonOrder231
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check231 : KernelCensus 231 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 231).2=0 := congrArg Prod.snd H
  rcases FastOrder231.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon231 : HasNoDigon 231 :=
  ordered_phase_no_literal_digon 231 (by decide) (by decide) check231

end A359009.OddPolygonOrder231
