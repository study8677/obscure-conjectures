import OddPolygonCheckedSmallOrders
import FastOrder173

namespace A359009.OddPolygonOrder173
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check173 : KernelCensus 173 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 173).2=0 := congrArg Prod.snd H
  rcases FastOrder173.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon173 : HasNoDigon 173 :=
  ordered_phase_no_literal_digon 173 (by decide) (by decide) check173

end A359009.OddPolygonOrder173
