import OddPolygonCheckedSmallOrders
import FastOrder147

namespace A359009.OddPolygonOrder147
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check147 : KernelCensus 147 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 147).2=0 := congrArg Prod.snd H
  rcases FastOrder147.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon147 : HasNoDigon 147 :=
  ordered_phase_no_literal_digon 147 (by decide) (by decide) check147

end A359009.OddPolygonOrder147
