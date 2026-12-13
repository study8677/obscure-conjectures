import OddPolygonCheckedSmallOrders
import FastOrder161

namespace A359009.OddPolygonOrder161
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check161 : KernelCensus 161 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 161).2=0 := congrArg Prod.snd H
  rcases FastOrder161.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon161 : HasNoDigon 161 :=
  ordered_phase_no_literal_digon 161 (by decide) (by decide) check161

end A359009.OddPolygonOrder161
