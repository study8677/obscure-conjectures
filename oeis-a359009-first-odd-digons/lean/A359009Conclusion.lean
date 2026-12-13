import CapOrder235Assembly
import OddPolygonCheckedSmallOrders

namespace A359009.Conclusion
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapOrder235Assembly OddPolygonCheckedSmallOrders
open CapSharedExclude (half)

abbrev Pt := ComplexPair Completion

def Before235 : Prop := ∀ n : Nat,3≤n→n<235→n%2=1→KernelCensus n

def FirstOdd235Exactly470 : Prop :=
  (∀ n : Nat,3≤n→n<235→n%2=1→HasNoDigon n) ∧
    ∃ Q : Int→Completion×Completion,Q 0=(1,0)∧Q 235=(-1,0)∧
      (∀ i j,Q (i+j)=cmul (Q i) (Q j))∧(∀ i,normSq (Q i).1 (Q i).2=1)∧
      (∀ i : Int,0<i→i<235→0<(Q i).2)∧
      ∃ enum : Fin 470→Pt→Prop,Function.Injective enum∧
        ∀ F,CapArrangementIso.LiteralFace (CapPhaseIso.PointList Q) F↔∃ i,enum i=F

/-- Both independent finite certificate subjects are explicit: the reduced
windows at all smaller odd orders, and the single survivor at order 235. -/
theorem first_odd235_exactly470 (before : Before235) (at235 : Kernel235) :
    FirstOdd235Exactly470 := by
  refine ⟨?_,exact_order235_if_kernel at235⟩
  intro n low high odd
  exact ordered_phase_no_literal_digon n low odd (before n low high odd)

end A359009.Conclusion
