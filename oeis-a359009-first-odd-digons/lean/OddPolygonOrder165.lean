import OddPolygonCheckedSmallOrders
import FastOrder165

namespace A359009.OddPolygonOrder165
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check165 : KernelCensus 165 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 165).2=0 := congrArg Prod.snd H
  rcases FastOrder165.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon165 : HasNoDigon 165 :=
  ordered_phase_no_literal_digon 165 (by decide) (by decide) check165

end A359009.OddPolygonOrder165
