import UnrestrictedFaces235
import A359009Conclusion
import A359009EveryOrderedPhase
import A359009Kernel235
import OddPolygonLowerThrough233

namespace A359009
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open EveryOrderedPhase
open CapSharedExclude (half)

theorem first_odd_order_and_count : Conclusion.FirstOdd235Exactly470 :=
  Conclusion.first_odd235_exactly470
    (fun n low high odd=>OddPolygonLowerThrough233.complete n low (by omega) odd)
    Kernel235Checked.kernel

theorem all_smaller_odd_regular_phases_have_no_digon (n : Nat) (L : 3≤n) (U : n<235)
    (O : n%2=1) (P : Int→Completion×Completion) (R : RegularPhase n P) :
    ∀ F : Conclusion.Pt→Prop,
      ¬OddPolygonNoDangling.LiteralFace n (OddPolygonCandidate.Pts (half P)) F :=
  no_digon_of_lower_census
    (fun n low high odd=>OddPolygonLowerThrough233.complete n low (by omega) odd)
    n L U O P R

theorem every_235_regular_phase_has_exactly_470 (P : Int→Completion×Completion)
    (R : RegularPhase 235 P) :
    ∃ enum : Fin 470→Conclusion.Pt→Prop,Function.Injective enum ∧
      ∀ F, CapArrangementIso.LiteralFace (CapPhaseIso.PointList (half P)) F↔∃ i,enum i=F :=
  every_order235_phase_has_470_if_kernel Kernel235Checked.kernel P R

end A359009
