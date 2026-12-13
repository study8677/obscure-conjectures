import OddPolygonCheckedSmallOrders
import FastOrder193

namespace A359009.OddPolygonOrder193
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check193 : KernelCensus 193 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 193).2=0 := congrArg Prod.snd H
  rcases FastOrder193.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon193 : HasNoDigon 193 :=
  ordered_phase_no_literal_digon 193 (by decide) (by decide) check193

end A359009.OddPolygonOrder193
