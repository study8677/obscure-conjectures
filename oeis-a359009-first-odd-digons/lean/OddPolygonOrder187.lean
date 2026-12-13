import OddPolygonCheckedSmallOrders
import FastOrder187

namespace A359009.OddPolygonOrder187
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check187 : KernelCensus 187 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 187).2=0 := congrArg Prod.snd H
  rcases FastOrder187.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon187 : HasNoDigon 187 :=
  ordered_phase_no_literal_digon 187 (by decide) (by decide) check187

end A359009.OddPolygonOrder187
