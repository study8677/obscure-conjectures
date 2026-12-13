import OddPolygonCheckedSmallOrders
import FastOrder219

namespace A359009.OddPolygonOrder219
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check219 : KernelCensus 219 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 219).2=0 := congrArg Prod.snd H
  rcases FastOrder219.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon219 : HasNoDigon 219 :=
  ordered_phase_no_literal_digon 219 (by decide) (by decide) check219

end A359009.OddPolygonOrder219
