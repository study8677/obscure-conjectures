import OddPolygonCheckedSmallOrders
import FastOrder171

namespace A359009.OddPolygonOrder171
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check171 : KernelCensus 171 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 171).2=0 := congrArg Prod.snd H
  rcases FastOrder171.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon171 : HasNoDigon 171 :=
  ordered_phase_no_literal_digon 171 (by decide) (by decide) check171

end A359009.OddPolygonOrder171
