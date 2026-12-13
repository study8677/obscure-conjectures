import OddPolygonCheckedSmallOrders
import FastOrder83

namespace A359009.OddPolygonOrder83
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check83 : KernelCensus 83 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 83).2=0 := congrArg Prod.snd H
  rcases FastOrder83.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon83 : HasNoDigon 83 :=
  ordered_phase_no_literal_digon 83 (by decide) (by decide) check83

end A359009.OddPolygonOrder83
