import OddPolygonCheckedSmallOrders
import FastOrder221

namespace A359009.OddPolygonOrder221
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check221 : KernelCensus 221 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 221).2=0 := congrArg Prod.snd H
  rcases FastOrder221.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon221 : HasNoDigon 221 :=
  ordered_phase_no_literal_digon 221 (by decide) (by decide) check221

end A359009.OddPolygonOrder221
