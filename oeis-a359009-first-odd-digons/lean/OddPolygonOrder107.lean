import OddPolygonCheckedSmallOrders
import FastOrder107

namespace A359009.OddPolygonOrder107
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check107 : KernelCensus 107 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 107).2=0 := congrArg Prod.snd H
  rcases FastOrder107.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon107 : HasNoDigon 107 :=
  ordered_phase_no_literal_digon 107 (by decide) (by decide) check107

end A359009.OddPolygonOrder107
