import OddPolygonCheckedSmallOrders
import FastOrder149

namespace A359009.OddPolygonOrder149
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check149 : KernelCensus 149 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 149).2=0 := congrArg Prod.snd H
  rcases FastOrder149.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon149 : HasNoDigon 149 :=
  ordered_phase_no_literal_digon 149 (by decide) (by decide) check149

end A359009.OddPolygonOrder149
