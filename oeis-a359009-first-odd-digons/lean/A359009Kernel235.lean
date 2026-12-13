import A359009EveryOrderedPhase
import FastOrder235

namespace A359009.Kernel235Checked
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapOrder235Assembly CapArrangementIso CapPhaseIso

theorem kernel : Kernel235 := by
  intro Q O A U H S i j k I J K L M N
  have Z : (Q 235).2=0 := congrArg Prod.snd H
  exact FastOrder235.all_reduced Q O A (U 1) Z S i j k I J K L M N

theorem exact_order235 :
    ∃ Q : Int→Completion×Completion, Q 0=(1,0)∧Q 235=(-1,0)∧
      (∀ i j,Q (i+j)=cmul (Q i) (Q j))∧(∀ i,normSq (Q i).1 (Q i).2=1)∧
      (∀ i : Int,0<i→i<235→0<(Q i).2)∧
      ∃ enum : Fin 470→CapOrder235Assembly.Pt→Prop, Function.Injective enum∧
        ∀ F,CapArrangementIso.LiteralFace (CapPhaseIso.PointList Q) F↔∃ i,enum i=F :=
  exact_order235_if_kernel kernel

theorem every_regular_phase_has_470 (P : Int→Completion×Completion)
    (R : EveryOrderedPhase.RegularPhase 235 P) :
    ∃ enum : Fin 470→Conclusion.Pt→Prop, Function.Injective enum∧
      ∀ F, CapArrangementIso.LiteralFace
        (CapPhaseIso.PointList (CapSharedExclude.half P)) F↔∃ i,enum i=F :=
  EveryOrderedPhase.every_order235_phase_has_470_if_kernel kernel P R

end A359009.Kernel235Checked
