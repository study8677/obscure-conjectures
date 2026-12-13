import OddPolygonCheckedSmallOrders
import FastOrder145

namespace A359009.OddPolygonOrder145
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check145 : KernelCensus 145 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 145).2=0 := congrArg Prod.snd H
  rcases FastOrder145.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon145 : HasNoDigon 145 :=
  ordered_phase_no_literal_digon 145 (by decide) (by decide) check145

end A359009.OddPolygonOrder145
