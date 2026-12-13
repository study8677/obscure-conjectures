import OddPolygonCheckedSmallOrders
import FastOrder177

namespace A359009.OddPolygonOrder177
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check177 : KernelCensus 177 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 177).2=0 := congrArg Prod.snd H
  rcases FastOrder177.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon177 : HasNoDigon 177 :=
  ordered_phase_no_literal_digon 177 (by decide) (by decide) check177

end A359009.OddPolygonOrder177
