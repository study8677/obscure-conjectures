import OddPolygonCheckedSmallOrders
import FastOrder163

namespace A359009.OddPolygonOrder163
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check163 : KernelCensus 163 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 163).2=0 := congrArg Prod.snd H
  rcases FastOrder163.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon163 : HasNoDigon 163 :=
  ordered_phase_no_literal_digon 163 (by decide) (by decide) check163

end A359009.OddPolygonOrder163
