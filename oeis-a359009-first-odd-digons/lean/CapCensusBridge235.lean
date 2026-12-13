import CapCandidateNormalize
import FastTree235

namespace A359009.CapCensusBridge235
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapArrangement CapPairCandidate CapCandidateNormalize CapPhaseIso CanonicalRowReplay CanonicalRunReplay
open FastTree235

abbrev Pt := ComplexPair Completion

def CompleteReduced (P : Nat→Pt) : Prop :=
  ∀ a b c : Nat,0<a→a<b→b<c→c<235→firstLabel a b≤c→c<pastLabel 235 a b→
    special a b c=true∨CutOrSingle 235 P a b c

theorem special_iff (a b c : Nat) : special a b c=true↔a=2∧b=18∧c=140 := by
  unfold special
  simp [Bool.and_eq_true,and_assoc]

theorem complete_only_seed {P : Nat→Pt} (H : CompleteReduced P)
    (a b c : Nat) (A : 0<a) (B : a<b) (C : b<c) (D : c<235)
    (E : firstLabel a b≤c) (F : c<pastLabel 235 a b)
    (G : Candidate P (0,a) (b,c)) : a=2∧b=18∧c=140 := by
  rcases H a b c A B C D E F with J|J
  · exact (special_iff _ _ _).mp J
  · exact False.elim (cut_rules_out J G)

theorem every_noninterleaved_candidate_reduces_to_seed
    (P : Int→Completion×Completion) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P 235=(-1,0)) (complete : CompleteReduced (PointList P))
    (a b : Label) (C : Candidate (PointList P) a b) (E : Noninterleaved a b) :
    ∃ f, IsDihedral f ∧ MapsPair f a b (0,2) (18,140) := by
  obtain ⟨i,j,k,I,J,K,L,M,N,C',f,T,V⟩ := reduced_of_noninterleaved P O A U H a b C E
  obtain ⟨a',b',c'⟩ := complete_only_seed complete i j k I J K L M N C'
  exact ⟨f,T,by simpa only [a',b',c'] using V⟩

end A359009.CapCensusBridge235
