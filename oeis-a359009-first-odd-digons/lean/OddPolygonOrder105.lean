import OddPolygonCheckedSmallOrders
import FastOrder105

namespace A359009.OddPolygonOrder105
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check105 : KernelCensus 105 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 105).2=0 := congrArg Prod.snd H
  rcases FastOrder105.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon105 : HasNoDigon 105 :=
  ordered_phase_no_literal_digon 105 (by decide) (by decide) check105

end A359009.OddPolygonOrder105
