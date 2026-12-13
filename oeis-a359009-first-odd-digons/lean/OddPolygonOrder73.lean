import OddPolygonCheckedSmallOrders
import FastOrder73

namespace A359009.OddPolygonOrder73
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check73 : KernelCensus 73 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 73).2=0 := congrArg Prod.snd H
  rcases FastOrder73.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon73 : HasNoDigon 73 :=
  ordered_phase_no_literal_digon 73 (by decide) (by decide) check73

end A359009.OddPolygonOrder73
