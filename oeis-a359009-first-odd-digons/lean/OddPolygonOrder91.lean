import OddPolygonCheckedSmallOrders
import FastOrder91

namespace A359009.OddPolygonOrder91
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check91 : KernelCensus 91 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 91).2=0 := congrArg Prod.snd H
  rcases FastOrder91.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon91 : HasNoDigon 91 :=
  ordered_phase_no_literal_digon 91 (by decide) (by decide) check91

end A359009.OddPolygonOrder91
