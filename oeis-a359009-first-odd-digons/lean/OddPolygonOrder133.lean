import OddPolygonCheckedSmallOrders
import FastOrder133

namespace A359009.OddPolygonOrder133
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check133 : KernelCensus 133 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 133).2=0 := congrArg Prod.snd H
  rcases FastOrder133.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon133 : HasNoDigon 133 :=
  ordered_phase_no_literal_digon 133 (by decide) (by decide) check133

end A359009.OddPolygonOrder133
