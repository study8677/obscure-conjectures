import OddPolygonCheckedSmallOrders
import FastOrder79

namespace A359009.OddPolygonOrder79
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check79 : KernelCensus 79 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 79).2=0 := congrArg Prod.snd H
  rcases FastOrder79.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon79 : HasNoDigon 79 :=
  ordered_phase_no_literal_digon 79 (by decide) (by decide) check79

end A359009.OddPolygonOrder79
