import OddPolygonCheckedSmallOrders
import FastOrder225

namespace A359009.OddPolygonOrder225
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check225 : KernelCensus 225 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 225).2=0 := congrArg Prod.snd H
  rcases FastOrder225.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon225 : HasNoDigon 225 :=
  ordered_phase_no_literal_digon 225 (by decide) (by decide) check225

end A359009.OddPolygonOrder225
