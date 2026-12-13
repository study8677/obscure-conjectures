import OddPolygonCheckedSmallOrders
import FastOrder199

namespace A359009.OddPolygonOrder199
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check199 : KernelCensus 199 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 199).2=0 := congrArg Prod.snd H
  rcases FastOrder199.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon199 : HasNoDigon 199 :=
  ordered_phase_no_literal_digon 199 (by decide) (by decide) check199

end A359009.OddPolygonOrder199
