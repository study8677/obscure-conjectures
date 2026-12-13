import OddPolygonCheckedSmallOrders
import FastOrder211

namespace A359009.OddPolygonOrder211
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check211 : KernelCensus 211 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 211).2=0 := congrArg Prod.snd H
  rcases FastOrder211.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon211 : HasNoDigon 211 :=
  ordered_phase_no_literal_digon 211 (by decide) (by decide) check211

end A359009.OddPolygonOrder211
