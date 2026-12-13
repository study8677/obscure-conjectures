import OddPolygonCheckedSmallOrders
import FastOrder213

namespace A359009.OddPolygonOrder213
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check213 : KernelCensus 213 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 213).2=0 := congrArg Prod.snd H
  rcases FastOrder213.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon213 : HasNoDigon 213 :=
  ordered_phase_no_literal_digon 213 (by decide) (by decide) check213

end A359009.OddPolygonOrder213
