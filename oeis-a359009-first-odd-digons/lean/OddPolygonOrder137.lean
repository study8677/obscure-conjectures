import OddPolygonCheckedSmallOrders
import FastOrder137

namespace A359009.OddPolygonOrder137
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check137 : KernelCensus 137 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 137).2=0 := congrArg Prod.snd H
  rcases FastOrder137.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon137 : HasNoDigon 137 :=
  ordered_phase_no_literal_digon 137 (by decide) (by decide) check137

end A359009.OddPolygonOrder137
