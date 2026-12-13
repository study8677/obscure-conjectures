import OddPolygonCheckedSmallOrders
import FastOrder81

namespace A359009.OddPolygonOrder81
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check81 : KernelCensus 81 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 81).2=0 := congrArg Prod.snd H
  rcases FastOrder81.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem eighty_one_has_no_digon : HasNoDigon 81 :=
  ordered_phase_no_literal_digon 81 (by decide) (by decide) check81

end A359009.OddPolygonOrder81
