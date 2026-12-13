import OddPolygonCheckedSmallOrders
import FastOrder155

namespace A359009.OddPolygonOrder155
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check155 : KernelCensus 155 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 155).2=0 := congrArg Prod.snd H
  rcases FastOrder155.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon155 : HasNoDigon 155 :=
  ordered_phase_no_literal_digon 155 (by decide) (by decide) check155

end A359009.OddPolygonOrder155
