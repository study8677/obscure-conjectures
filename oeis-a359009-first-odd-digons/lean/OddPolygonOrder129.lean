import OddPolygonCheckedSmallOrders
import FastOrder129

namespace A359009.OddPolygonOrder129
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check129 : KernelCensus 129 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 129).2=0 := congrArg Prod.snd H
  rcases FastOrder129.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon129 : HasNoDigon 129 :=
  ordered_phase_no_literal_digon 129 (by decide) (by decide) check129

end A359009.OddPolygonOrder129
