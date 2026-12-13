import OddPolygonCheckedSmallOrders
import FastOrder179

namespace A359009.OddPolygonOrder179
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check179 : KernelCensus 179 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 179).2=0 := congrArg Prod.snd H
  rcases FastOrder179.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon179 : HasNoDigon 179 :=
  ordered_phase_no_literal_digon 179 (by decide) (by decide) check179

end A359009.OddPolygonOrder179
