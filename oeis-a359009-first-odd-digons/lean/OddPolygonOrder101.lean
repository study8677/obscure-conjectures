import OddPolygonCheckedSmallOrders
import FastOrder101

namespace A359009.OddPolygonOrder101
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check101 : KernelCensus 101 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 101).2=0 := congrArg Prod.snd H
  rcases FastOrder101.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon101 : HasNoDigon 101 :=
  ordered_phase_no_literal_digon 101 (by decide) (by decide) check101

end A359009.OddPolygonOrder101
