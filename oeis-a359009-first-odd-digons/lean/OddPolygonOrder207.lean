import OddPolygonCheckedSmallOrders
import FastOrder207

namespace A359009.OddPolygonOrder207
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check207 : KernelCensus 207 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 207).2=0 := congrArg Prod.snd H
  rcases FastOrder207.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon207 : HasNoDigon 207 :=
  ordered_phase_no_literal_digon 207 (by decide) (by decide) check207

end A359009.OddPolygonOrder207
