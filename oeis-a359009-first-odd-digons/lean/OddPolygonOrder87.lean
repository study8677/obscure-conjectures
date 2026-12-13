import OddPolygonCheckedSmallOrders
import FastOrder87

namespace A359009.OddPolygonOrder87
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check87 : KernelCensus 87 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 87).2=0 := congrArg Prod.snd H
  rcases FastOrder87.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon87 : HasNoDigon 87 :=
  ordered_phase_no_literal_digon 87 (by decide) (by decide) check87

end A359009.OddPolygonOrder87
