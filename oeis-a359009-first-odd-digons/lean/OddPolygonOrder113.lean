import OddPolygonCheckedSmallOrders
import FastOrder113

namespace A359009.OddPolygonOrder113
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check113 : KernelCensus 113 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 113).2=0 := congrArg Prod.snd H
  rcases FastOrder113.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon113 : HasNoDigon 113 :=
  ordered_phase_no_literal_digon 113 (by decide) (by decide) check113

end A359009.OddPolygonOrder113
