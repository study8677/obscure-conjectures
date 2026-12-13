import OddPolygonCheckedSmallOrders
import FastOrder215

namespace A359009.OddPolygonOrder215
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check215 : KernelCensus 215 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 215).2=0 := congrArg Prod.snd H
  rcases FastOrder215.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon215 : HasNoDigon 215 :=
  ordered_phase_no_literal_digon 215 (by decide) (by decide) check215

end A359009.OddPolygonOrder215
