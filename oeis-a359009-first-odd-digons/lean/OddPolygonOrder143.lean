import OddPolygonCheckedSmallOrders
import FastOrder143

namespace A359009.OddPolygonOrder143
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check143 : KernelCensus 143 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 143).2=0 := congrArg Prod.snd H
  rcases FastOrder143.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon143 : HasNoDigon 143 :=
  ordered_phase_no_literal_digon 143 (by decide) (by decide) check143

end A359009.OddPolygonOrder143
