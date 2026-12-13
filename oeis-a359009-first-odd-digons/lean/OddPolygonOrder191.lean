import OddPolygonCheckedSmallOrders
import FastOrder191

namespace A359009.OddPolygonOrder191
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check191 : KernelCensus 191 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 191).2=0 := congrArg Prod.snd H
  rcases FastOrder191.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon191 : HasNoDigon 191 :=
  ordered_phase_no_literal_digon 191 (by decide) (by decide) check191

end A359009.OddPolygonOrder191
