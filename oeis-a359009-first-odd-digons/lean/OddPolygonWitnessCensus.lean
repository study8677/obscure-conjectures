import OddPolygonNoAlternating
import OddPolygonNormalization

namespace A359009.OddPolygonWitnessCensus
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCandidate OddPolygonArrangement OddPolygonNormalization OddPolygonNoShared OddPolygonNoAlternating
open CapSharedExclude (half half_add)
open CanonicalRunReplay CanonicalRowReplay

theorem no_witnessed_pair_if_census_excludes_all
    (n : Nat) (N : 3≤n) (Odd : n%2=1) (P : Int→Completion×Completion) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P ((n:Int)+(n:Int))=(-1,0)) (S : ∀ i,0<i→i<(n:Int)+(n:Int)→0<(P i).2)
    (C : ∀ i j k : Nat,0<i→i<j→j<k→k<n→firstLabel i j≤k→k<pastLabel n i j→
      CutOrSingle n (Pts (half P)) i j k)
    (a b : Label) (W : WitnessedTwoEdge n (Pts (half P)) a b) (T : WitnessedTwoEdge n (Pts (half P)) b a) :
    False := by
  let Q := half P
  have O' : Q 0=(1,0) := O
  have A' : ∀ i j,Q (i+j)=cmul (Q i) (Q j) := half_add P A
  have H' : Q n=(-1,0) := by unfold Q half; rw [show (2:Int)*n=(n:Int)+n by omega]; exact H
  have S' (i : Int) (L : 0<i) (R : i<n) : 0<(Q i).2 := S (2*i) (by omega) (by omega)
  have U' (i : Int) : normSq (Q i).1 (Q i).2=1 := U (2*i)
  have D := witness_is_candidate W
  have Shared (i : Nat) (K : i=a.1∨i=a.2) (L : i=b.1∨i=b.2) : False :=
    shared_impossible n N Odd P O A U H S a b D i K L
  by_cases E : Noninterleaved a b
  · exact no_noninterleaved_of_census n Q O' A' U' H' a b D E C
  obtain ⟨a,c⟩ := a
  obtain ⟨b,d⟩ := b
  have ⟨Ac,Cn⟩ := D.1
  have ⟨Bd,Dn⟩ := D.2.1
  change a<c at Ac
  change c<n at Cn
  change b<d at Bd
  change d<n at Dn
  have ab : a≠b := by intro J; exact Shared a (Or.inl rfl) (Or.inl J)
  have ad : a≠d := by intro J; exact Shared a (Or.inl rfl) (Or.inr J)
  have cb : c≠b := by intro J; exact Shared c (Or.inr rfl) (Or.inl J)
  have cd : c≠d := by intro J; exact Shared c (Or.inr rfl) (Or.inr J)
  change ¬(c<b∨d<a∨(a<b∧d<c)∨(b<a∧c<d)) at E
  by_cases L : a<b
  · exact alternating_forbidden n Odd Q O' A' U' H' S' a b c d L (by omega) (by omega) Dn T
  · exact alternating_forbidden n Odd Q O' A' U' H' S' b a d c (by omega) (by omega) (by omega) Cn W

end A359009.OddPolygonWitnessCensus
