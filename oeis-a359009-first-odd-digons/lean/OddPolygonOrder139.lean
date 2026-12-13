import OddPolygonCheckedSmallOrders
import FastOrder139

namespace A359009.OddPolygonOrder139
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check139 : KernelCensus 139 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 139).2=0 := congrArg Prod.snd H
  rcases FastOrder139.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon139 : HasNoDigon 139 :=
  ordered_phase_no_literal_digon 139 (by decide) (by decide) check139

end A359009.OddPolygonOrder139
