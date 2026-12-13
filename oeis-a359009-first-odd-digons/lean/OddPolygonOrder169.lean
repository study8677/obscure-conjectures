import OddPolygonCheckedSmallOrders
import FastOrder169

namespace A359009.OddPolygonOrder169
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check169 : KernelCensus 169 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 169).2=0 := congrArg Prod.snd H
  rcases FastOrder169.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon169 : HasNoDigon 169 :=
  ordered_phase_no_literal_digon 169 (by decide) (by decide) check169

end A359009.OddPolygonOrder169
