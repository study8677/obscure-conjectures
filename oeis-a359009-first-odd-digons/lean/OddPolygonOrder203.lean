import OddPolygonCheckedSmallOrders
import FastOrder203

namespace A359009.OddPolygonOrder203
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check203 : KernelCensus 203 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 203).2=0 := congrArg Prod.snd H
  rcases FastOrder203.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon203 : HasNoDigon 203 :=
  ordered_phase_no_literal_digon 203 (by decide) (by decide) check203

end A359009.OddPolygonOrder203
