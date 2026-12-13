import OddPolygonCheckedSmallOrders
import FastOrder227

namespace A359009.OddPolygonOrder227
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check227 : KernelCensus 227 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 227).2=0 := congrArg Prod.snd H
  rcases FastOrder227.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon227 : HasNoDigon 227 :=
  ordered_phase_no_literal_digon 227 (by decide) (by decide) check227

end A359009.OddPolygonOrder227
