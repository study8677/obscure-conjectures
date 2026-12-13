import OddPolygonCheckedSmallOrders
import FastOrder229

namespace A359009.OddPolygonOrder229
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check229 : KernelCensus 229 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 229).2=0 := congrArg Prod.snd H
  rcases FastOrder229.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon229 : HasNoDigon 229 :=
  ordered_phase_no_literal_digon 229 (by decide) (by decide) check229

end A359009.OddPolygonOrder229
