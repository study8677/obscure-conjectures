import OddPolygonCheckedSmallOrders
import FastOrder175

namespace A359009.OddPolygonOrder175
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check175 : KernelCensus 175 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 175).2=0 := congrArg Prod.snd H
  rcases FastOrder175.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon175 : HasNoDigon 175 :=
  ordered_phase_no_literal_digon 175 (by decide) (by decide) check175

end A359009.OddPolygonOrder175
