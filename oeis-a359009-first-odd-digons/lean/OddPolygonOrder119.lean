import OddPolygonCheckedSmallOrders
import FastOrder119

namespace A359009.OddPolygonOrder119
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check119 : KernelCensus 119 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 119).2=0 := congrArg Prod.snd H
  rcases FastOrder119.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon119 : HasNoDigon 119 :=
  ordered_phase_no_literal_digon 119 (by decide) (by decide) check119

end A359009.OddPolygonOrder119
