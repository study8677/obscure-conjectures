import OddPolygonCheckedSmallOrders
import FastOrder75

namespace A359009.OddPolygonOrder75
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check75 : KernelCensus 75 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 75).2=0 := congrArg Prod.snd H
  rcases FastOrder75.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon75 : HasNoDigon 75 :=
  ordered_phase_no_literal_digon 75 (by decide) (by decide) check75

end A359009.OddPolygonOrder75
