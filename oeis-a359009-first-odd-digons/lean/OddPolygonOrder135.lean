import OddPolygonCheckedSmallOrders
import FastOrder135

namespace A359009.OddPolygonOrder135
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check135 : KernelCensus 135 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 135).2=0 := congrArg Prod.snd H
  rcases FastOrder135.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon135 : HasNoDigon 135 :=
  ordered_phase_no_literal_digon 135 (by decide) (by decide) check135

end A359009.OddPolygonOrder135
