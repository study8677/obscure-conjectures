import OddPolygonCheckedSmallOrders
import FastOrder111

namespace A359009.OddPolygonOrder111
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCheckedSmallOrders

theorem check111 : KernelCensus 111 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 111).2=0 := congrArg Prod.snd H
  rcases FastOrder111.all_reduced Q O A (U 1) Z S a b c I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem hasNoDigon111 : HasNoDigon 111 :=
  ordered_phase_no_literal_digon 111 (by decide) (by decide) check111

end A359009.OddPolygonOrder111
