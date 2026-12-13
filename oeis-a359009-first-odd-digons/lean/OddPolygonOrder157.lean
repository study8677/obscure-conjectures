import OddPolygonCheckedSmallOrders
import FastOrder157

namespace A359009.OddPolygonOrder157
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check157 : KernelCensus 157 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 157).2=0 := congrArg Prod.snd H
  rcases FastOrder157.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon157 : HasNoDigon 157 :=
  ordered_phase_no_literal_digon 157 (by decide) (by decide) check157

end A359009.OddPolygonOrder157
