import OddPolygonCheckedSmallOrders
import FastOrder153

namespace A359009.OddPolygonOrder153
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check153 : KernelCensus 153 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 153).2=0 := congrArg Prod.snd H
  rcases FastOrder153.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon153 : HasNoDigon 153 :=
  ordered_phase_no_literal_digon 153 (by decide) (by decide) check153

end A359009.OddPolygonOrder153
