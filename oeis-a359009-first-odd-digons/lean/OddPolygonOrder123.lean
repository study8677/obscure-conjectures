import OddPolygonCheckedSmallOrders
import FastOrder123

namespace A359009.OddPolygonOrder123
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check123 : KernelCensus 123 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 123).2=0 := congrArg Prod.snd H
  rcases FastOrder123.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon123 : HasNoDigon 123 :=
  ordered_phase_no_literal_digon 123 (by decide) (by decide) check123

end A359009.OddPolygonOrder123
