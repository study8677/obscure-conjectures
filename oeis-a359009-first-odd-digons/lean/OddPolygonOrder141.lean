import OddPolygonCheckedSmallOrders
import FastOrder141

namespace A359009.OddPolygonOrder141
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check141 : KernelCensus 141 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 141).2=0 := congrArg Prod.snd H
  rcases FastOrder141.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon141 : HasNoDigon 141 :=
  ordered_phase_no_literal_digon 141 (by decide) (by decide) check141

end A359009.OddPolygonOrder141
