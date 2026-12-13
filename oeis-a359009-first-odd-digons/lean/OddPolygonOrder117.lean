import OddPolygonCheckedSmallOrders
import FastOrder117

namespace A359009.OddPolygonOrder117
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check117 : KernelCensus 117 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 117).2=0 := congrArg Prod.snd H
  rcases FastOrder117.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon117 : HasNoDigon 117 :=
  ordered_phase_no_literal_digon 117 (by decide) (by decide) check117

end A359009.OddPolygonOrder117
