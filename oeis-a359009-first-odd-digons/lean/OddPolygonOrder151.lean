import OddPolygonCheckedSmallOrders
import FastOrder151

namespace A359009.OddPolygonOrder151
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check151 : KernelCensus 151 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 151).2=0 := congrArg Prod.snd H
  rcases FastOrder151.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon151 : HasNoDigon 151 :=
  ordered_phase_no_literal_digon 151 (by decide) (by decide) check151

end A359009.OddPolygonOrder151
