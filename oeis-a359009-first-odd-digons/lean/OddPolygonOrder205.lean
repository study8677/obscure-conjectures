import OddPolygonCheckedSmallOrders
import FastOrder205

namespace A359009.OddPolygonOrder205
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check205 : KernelCensus 205 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 205).2=0 := congrArg Prod.snd H
  rcases FastOrder205.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon205 : HasNoDigon 205 :=
  ordered_phase_no_literal_digon 205 (by decide) (by decide) check205

end A359009.OddPolygonOrder205
