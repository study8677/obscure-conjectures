import OddPolygonCheckedSmallOrders
import FastOrder197

namespace A359009.OddPolygonOrder197
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check197 : KernelCensus 197 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 197).2=0 := congrArg Prod.snd H
  rcases FastOrder197.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon197 : HasNoDigon 197 :=
  ordered_phase_no_literal_digon 197 (by decide) (by decide) check197

end A359009.OddPolygonOrder197
