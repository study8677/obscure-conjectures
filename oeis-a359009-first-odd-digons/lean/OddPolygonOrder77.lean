import OddPolygonCheckedSmallOrders
import FastOrder77

namespace A359009.OddPolygonOrder77
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check77 : KernelCensus 77 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 77).2=0 := congrArg Prod.snd H
  rcases FastOrder77.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon77 : HasNoDigon 77 :=
  ordered_phase_no_literal_digon 77 (by decide) (by decide) check77

end A359009.OddPolygonOrder77
