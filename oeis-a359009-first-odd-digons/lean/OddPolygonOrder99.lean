import OddPolygonCheckedSmallOrders
import FastOrder99

namespace A359009.OddPolygonOrder99
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check99 : KernelCensus 99 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 99).2=0 := congrArg Prod.snd H
  rcases FastOrder99.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon99 : HasNoDigon 99 :=
  ordered_phase_no_literal_digon 99 (by decide) (by decide) check99

end A359009.OddPolygonOrder99
