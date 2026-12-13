import OddPolygonCheckedSmallOrders
import FastOrder85

namespace A359009.OddPolygonOrder85
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check85 : KernelCensus 85 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 85).2=0 := congrArg Prod.snd H
  rcases FastOrder85.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon85 : HasNoDigon 85 :=
  ordered_phase_no_literal_digon 85 (by decide) (by decide) check85

end A359009.OddPolygonOrder85
