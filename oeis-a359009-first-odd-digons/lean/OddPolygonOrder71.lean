import OddPolygonCheckedSmallOrders
import FastOrder71

namespace A359009.OddPolygonOrder71
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check71 : KernelCensus 71 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 71).2=0 := congrArg Prod.snd H
  rcases FastOrder71.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon71 : HasNoDigon 71 :=
  ordered_phase_no_literal_digon 71 (by decide) (by decide) check71

end A359009.OddPolygonOrder71
