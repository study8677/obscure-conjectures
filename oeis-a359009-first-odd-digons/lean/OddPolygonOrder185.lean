import OddPolygonCheckedSmallOrders
import FastOrder185

namespace A359009.OddPolygonOrder185
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check185 : KernelCensus 185 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 185).2=0 := congrArg Prod.snd H
  rcases FastOrder185.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon185 : HasNoDigon 185 :=
  ordered_phase_no_literal_digon 185 (by decide) (by decide) check185

end A359009.OddPolygonOrder185
