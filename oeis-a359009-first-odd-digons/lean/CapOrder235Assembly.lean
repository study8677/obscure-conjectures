import CapExactEnumeration235
namespace A359009.CapOrder235Assembly
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapArrangementIso CapExactEnumeration235 CapPhaseIso CapCensusBridge235
open CapSharedExclude (half half_add)
open Vertices235

abbrev Pt := ComplexPair Completion

def Kernel235 : Prop :=
  ∀ Q : Int→Completion×Completion, Q 0=(1,0)→
    (∀ i j,Q (i+j)=cmul (Q i) (Q j))→(∀ i,normSq (Q i).1 (Q i).2=1)→
    Q 235=(-1,0)→(∀ i : Int,0<i→i<235→0<(Q i).2)→CompleteReduced (PointList Q)

theorem exact_order235_if_kernel (C : Kernel235) :
    ∃ Q : Int→Completion×Completion, Q 0=(1,0)∧Q 235=(-1,0)∧
      (∀ i j,Q (i+j)=cmul (Q i) (Q j))∧(∀ i,normSq (Q i).1 (Q i).2=1)∧
      (∀ i : Int,0<i→i<235→0<(Q i).2)∧
      ∃ enum : Fin 470→Pt→Prop, Function.Injective enum∧
        ∀ F,LiteralFace (PointList Q) F↔∃ i,enum i=F := by
  obtain ⟨P,O,H,A,U,S⟩ := CirclePolynomials.ordered_phase_exists 470 (by decide)
  let Q := half P
  have O' : Q 0=(1,0) := O
  have A' : ∀ i j,Q (i+j)=cmul (Q i) (Q j) := half_add P A
  have H' : Q 235=(-1,0) := H
  have U' (i : Int) : normSq (Q i).1 (Q i).2=1 := U (2*i)
  have S' (i : Int) (I : 0<i) (J : i<235) : 0<(Q i).2 := S (2*i) (by omega) (by omega)
  have Z : (Q 235).2=0 := by rw [H']
  have M := supports Q O' A' (U' 1) Z S'
  exact ⟨Q,O',H',A',U',S',exact_faces_given_complete_census P O A U H S M (C Q O' A' U' H' S')⟩

end A359009.CapOrder235Assembly
