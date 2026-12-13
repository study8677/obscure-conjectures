import OddPolygonLiteralExclusion
import FastOrder77
import FastOrder79

namespace A359009.OddPolygonCheckedSmallOrders
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCandidate OddPolygonLiteralExclusion
open OddPolygonNoDangling (LiteralFace)
open CapSharedExclude (half half_add)
open CanonicalRowReplay CanonicalRunReplay

abbrev Pt := ComplexPair Completion

def KernelCensus (n : Nat) : Prop :=
  ∀ (Q : Int→Completion×Completion),Q 0=(1,0)→
    (∀ i j,Q (i+j)=cmul (Q i) (Q j))→(∀ i,normSq (Q i).1 (Q i).2=1)→
    Q n=(-1,0)→(∀ i : Int,0<i→i<n→0<(Q i).2)→
    ∀ i j k : Nat,0<i→i<j→j<k→k<n→firstLabel i j≤k→k<pastLabel n i j→
      CutOrSingle n (Pts Q) i j k

theorem excludes_literal (n : Nat) (N : 3≤n) (Odd : n%2=1) (C : KernelCensus n)
    (P : Int→Completion×Completion) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P ((n:Int)+(n:Int))=(-1,0)) (S : ∀ i,0<i→i<(n:Int)+(n:Int)→0<(P i).2) :
    ∀ F : Pt→Prop, ¬LiteralFace n (Pts (half P)) F := by
  have H' : half P n=(-1,0) := by unfold half; rw [show (2:Int)*n=(n:Int)+n by omega]; exact H
  have U' (i : Int) : normSq (half P i).1 (half P i).2=1 := U (2*i)
  have S' (i : Int) (I : 0<i) (J : i<n) : 0<(half P i).2 := S (2*i) (by omega) (by omega)
  exact no_literal_digon_given_census n N Odd P O A U H S
    (C (half P) O (half_add P A) U' H' S')

theorem check3 : KernelCensus 3 := by
  intro Q O A U H S i j k I J K L M N
  omega

theorem check77 : KernelCensus 77 := by
  intro Q O A U H S i j k I J K L M N
  have Z : (Q 77).2=0 := congrArg Prod.snd H
  rcases FastOrder77.all_reduced Q O A (U 1) Z S i j k I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem check79 : KernelCensus 79 := by
  intro Q O A U H S i j k I J K L M N
  have Z : (Q 79).2=0 := congrArg Prod.snd H
  rcases FastOrder79.all_reduced Q O A (U 1) Z S i j k I J K L M N with H|H
  · exact False.elim (Bool.noConfusion H)
  · exact H

theorem ordered_phase_no_literal_digon (n : Nat) (N : 3≤n) (Odd : n%2=1) (C : KernelCensus n) :
    ∃ P : Int→Completion×Completion, P 0=(1,0) ∧ P ((n:Int)+(n:Int))=(-1,0) ∧
      (∀ i j,P (i+j)=cmul (P i) (P j)) ∧ (∀ i,normSq (P i).1 (P i).2=1) ∧
      (∀ j,0<j→j<(n:Int)+(n:Int)→0<(P j).2) ∧
      ∀ F : Pt→Prop,¬LiteralFace n (Pts (half P)) F := by
  obtain ⟨P,O,H,A,U,S⟩ := CirclePolynomials.ordered_phase_exists (n+n) (by omega)
  have H' : P ((n:Int)+(n:Int))=(-1,0) := by rw [←show ((n+n:Nat):Int)=(n:Int)+(n:Int) by omega]; exact H
  have S' (i : Int) (I : 0<i) (J : i<(n:Int)+(n:Int)) : 0<(P i).2 :=
    S i I (by omega)
  exact ⟨P,O,H',A,U,S',excludes_literal n N Odd C P O A U H' S'⟩

def HasNoDigon (n : Nat) : Prop :=
  ∃ P : Int→Completion×Completion, P 0=(1,0) ∧ P ((n:Int)+(n:Int))=(-1,0) ∧
    (∀ i j,P (i+j)=cmul (P i) (P j)) ∧ (∀ i,normSq (P i).1 (P i).2=1) ∧
    (∀ j,0<j→j<(n:Int)+(n:Int)→0<(P j).2) ∧
    ∀ F : Pt→Prop,¬LiteralFace n (Pts (half P)) F

theorem three_has_no_digon : HasNoDigon 3 :=
    ordered_phase_no_literal_digon 3 (by decide) (by decide) check3

theorem seventy_seven_has_no_digon : HasNoDigon 77 :=
    ordered_phase_no_literal_digon 77 (by decide) (by decide) check77

theorem seventy_nine_has_no_digon : HasNoDigon 79 :=
    ordered_phase_no_literal_digon 79 (by decide) (by decide) check79

end A359009.OddPolygonCheckedSmallOrders
