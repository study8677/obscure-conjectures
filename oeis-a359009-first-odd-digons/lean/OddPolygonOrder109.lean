import OddPolygonCheckedSmallOrders
import FastOrder109

namespace A359009.OddPolygonOrder109
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check109 : KernelCensus 109 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 109).2=0 := congrArg Prod.snd H
  rcases FastOrder109.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon109 : HasNoDigon 109 :=
  ordered_phase_no_literal_digon 109 (by decide) (by decide) check109

end A359009.OddPolygonOrder109
