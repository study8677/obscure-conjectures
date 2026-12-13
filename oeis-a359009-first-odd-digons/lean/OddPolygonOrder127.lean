import OddPolygonCheckedSmallOrders
import FastOrder127

namespace A359009.OddPolygonOrder127
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check127 : KernelCensus 127 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 127).2=0 := congrArg Prod.snd H
  rcases FastOrder127.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon127 : HasNoDigon 127 :=
  ordered_phase_no_literal_digon 127 (by decide) (by decide) check127

end A359009.OddPolygonOrder127
