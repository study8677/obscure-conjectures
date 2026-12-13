import OddPolygonCheckedSmallOrders
import FastOrder167

namespace A359009.OddPolygonOrder167
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check167 : KernelCensus 167 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 167).2=0 := congrArg Prod.snd H
  rcases FastOrder167.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon167 : HasNoDigon 167 :=
  ordered_phase_no_literal_digon 167 (by decide) (by decide) check167

end A359009.OddPolygonOrder167
