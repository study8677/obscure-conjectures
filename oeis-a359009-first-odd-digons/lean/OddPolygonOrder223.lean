import OddPolygonCheckedSmallOrders
import FastOrder223

namespace A359009.OddPolygonOrder223
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check223 : KernelCensus 223 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 223).2=0 := congrArg Prod.snd H
  rcases FastOrder223.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon223 : HasNoDigon 223 :=
  ordered_phase_no_literal_digon 223 (by decide) (by decide) check223

end A359009.OddPolygonOrder223
