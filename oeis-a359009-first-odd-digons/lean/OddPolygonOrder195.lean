import OddPolygonCheckedSmallOrders
import FastOrder195

namespace A359009.OddPolygonOrder195
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check195 : KernelCensus 195 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 195).2=0 := congrArg Prod.snd H
  rcases FastOrder195.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon195 : HasNoDigon 195 :=
  ordered_phase_no_literal_digon 195 (by decide) (by decide) check195

end A359009.OddPolygonOrder195
