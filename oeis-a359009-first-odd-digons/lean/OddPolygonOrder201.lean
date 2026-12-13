import OddPolygonCheckedSmallOrders
import FastOrder201

namespace A359009.OddPolygonOrder201
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check201 : KernelCensus 201 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 201).2=0 := congrArg Prod.snd H
  rcases FastOrder201.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon201 : HasNoDigon 201 :=
  ordered_phase_no_literal_digon 201 (by decide) (by decide) check201

end A359009.OddPolygonOrder201
