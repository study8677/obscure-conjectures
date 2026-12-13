import OddPolygonCheckedSmallOrders
import FastOrder159

namespace A359009.OddPolygonOrder159
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check159 : KernelCensus 159 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 159).2=0 := congrArg Prod.snd H
  rcases FastOrder159.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon159 : HasNoDigon 159 :=
  ordered_phase_no_literal_digon 159 (by decide) (by decide) check159

end A359009.OddPolygonOrder159
