import OddPolygonCheckedSmallOrders
import FastOrder181

namespace A359009.OddPolygonOrder181
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check181 : KernelCensus 181 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 181).2=0 := congrArg Prod.snd H
  rcases FastOrder181.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon181 : HasNoDigon 181 :=
  ordered_phase_no_literal_digon 181 (by decide) (by decide) check181

end A359009.OddPolygonOrder181
