import A359009Conclusion

namespace A359009.EveryOrderedPhase
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open Conclusion CapOrder235Assembly OddPolygonCheckedSmallOrders
open CapSharedExclude (half half_add)

def RegularPhase (n : Nat) (P : Int→Completion×Completion) : Prop :=
  P 0=(1,0) ∧ P ((n:Int)+(n:Int))=(-1,0) ∧
  (∀ i j,P (i+j)=cmul (P i) (P j)) ∧
  (∀ i,normSq (P i).1 (P i).2=1) ∧
  (∀ j : Int,0<j→j<(n:Int)+(n:Int)→0<(P j).2)

theorem no_digon_of_lower_census (before : Before235) (n : Nat)
    (lo : 3≤n) (hi : n<235) (odd : n%2=1)
    (P : Int→Completion×Completion) (R : RegularPhase n P) :
    ∀ F : Conclusion.Pt→Prop,
      ¬OddPolygonNoDangling.LiteralFace n (OddPolygonCandidate.Pts (half P)) F := by
  obtain ⟨O,H,A,U,S⟩ := R
  exact excludes_literal n lo odd (before n lo hi odd) P O A U H S

theorem every_order235_phase_has_470_if_kernel (C : Kernel235)
    (P : Int→Completion×Completion) (R : RegularPhase 235 P) :
    ∃ enum : Fin 470→Conclusion.Pt→Prop,Function.Injective enum ∧
      ∀ F, CapArrangementIso.LiteralFace (CapPhaseIso.PointList (half P)) F↔∃ i,enum i=F := by
  obtain ⟨O,H,A,U,S⟩ := R
  let Q := half P
  have O' : Q 0=(1,0) := O
  have H' : Q 235=(-1,0) := H
  have A' : ∀ i j,Q (i+j)=cmul (Q i) (Q j) := half_add P A
  have U' (i : Int) : normSq (Q i).1 (Q i).2=1 := U (2*i)
  have S' (i : Int) (I : 0<i) (J : i<235) : 0<(Q i).2 := S (2*i) (by omega) (by omega)
  have Z : (Q 235).2=0 := congrArg Prod.snd H'
  have M := Vertices235.supports Q O' A' (U' 1) Z S'
  exact CapExactEnumeration235.exact_faces_given_complete_census P O A U H S M (C Q O' A' U' H' S')

end A359009.EveryOrderedPhase
