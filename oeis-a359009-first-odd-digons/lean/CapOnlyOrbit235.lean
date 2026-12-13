import CapSharedExclude
import CapSeedOrbit235

namespace A359009.CapOnlyOrbit235
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapPhaseIso CapArrangement CapPairCandidate CapAlternatingExclude CapSharedExclude
open CapCandidateNormalize CapCensusBridge235 CapSeedOrbit235 OrbitCountRecovery

theorem witnessed_pair_in_orbit (P : Int→Completion×Completion) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P 470=(-1,0)) (S : ∀ j,0<j→j<470→0<(P j).2)
    (complete : CompleteReduced (PointList (half P))) (k l : Label)
    (W : WitnessedTwoEdge (PointList (half P)) k l)
    (T : WitnessedTwoEdge (PointList (half P)) l k) :
    (k,l)∈orbitList ∨ (l,k)∈orbitList := by
  have O' : half P 0=(1,0) := O
  have H' : half P 235=(-1,0) := H
  have S' (j : Int) (Q : 0<j) (R : j<235) : 0<(half P j).2 :=
    S (2*j) (by omega) (by omega)
  have U' (j : Int) : normSq (half P j).1 (half P j).2=1 := U (2*j)
  have C := witness_is_candidate W
  have N (i : Nat) (K : i=k.1∨i=k.2) (L : i=l.1∨i=l.2) : False :=
    shared_impossible P O A U H S k l C i K L
  by_cases E : Noninterleaved k l
  · exact orbit_of_noninterleaved_candidate _ O' (half_add P A) U' H' complete _ _ C E
  obtain ⟨a,c⟩ := k
  obtain ⟨b,d⟩ := l
  have ⟨Ac,Cn⟩ := (label_iff a c).mp C.1
  have ⟨Bd,Dn⟩ := (label_iff b d).mp C.2.1
  have ab : a≠b := by intro J; exact N a (Or.inl rfl) (Or.inl J)
  have ad : a≠d := by intro J; exact N a (Or.inl rfl) (Or.inr J)
  have cb : c≠b := by intro J; exact N c (Or.inr rfl) (Or.inl J)
  have cd : c≠d := by intro J; exact N c (Or.inr rfl) (Or.inr J)
  change ¬(c<b∨d<a∨(a<b∧d<c)∨(b<a∧c<d)) at E
  by_cases L : a<b
  · exact False.elim (alternating_forbidden _ O' (half_add P A) U' H' S'
      a b c d L (by omega) (by omega) Dn T)
  · exact False.elim (alternating_forbidden _ O' (half_add P A) U' H' S'
      b a d c (by omega) (by omega) (by omega) Cn W)
theorem witnessed_pair_maps_to_seed (P : Int→Completion×Completion) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P 470=(-1,0)) (S : ∀ j,0<j→j<470→0<(P j).2)
    (complete : CompleteReduced (PointList (half P))) (k l : Label)
    (W : WitnessedTwoEdge (PointList (half P)) k l)
    (T : WitnessedTwoEdge (PointList (half P)) l k) :
    ∃ f, IsDihedral f ∧ MapsPair f k l (0,2) (18,140) := by
  have O' : half P 0=(1,0) := O
  have H' : half P 235=(-1,0) := H
  have S' (j : Int) (Q : 0<j) (R : j<235) : 0<(half P j).2 :=
    S (2*j) (by omega) (by omega)
  have U' (j : Int) : normSq (half P j).1 (half P j).2=1 := U (2*j)
  have C := witness_is_candidate W
  have N (i : Nat) (K : i=k.1∨i=k.2) (L : i=l.1∨i=l.2) : False :=
    shared_impossible P O A U H S k l C i K L
  by_cases E : Noninterleaved k l
  · exact every_noninterleaved_candidate_reduces_to_seed _ O' (half_add P A) U' H' complete _ _ C E
  obtain ⟨a,c⟩ := k
  obtain ⟨b,d⟩ := l
  have ⟨Ac,Cn⟩ := (label_iff a c).mp C.1
  have ⟨Bd,Dn⟩ := (label_iff b d).mp C.2.1
  have ab : a≠b := by intro J; exact N a (Or.inl rfl) (Or.inl J)
  have ad : a≠d := by intro J; exact N a (Or.inl rfl) (Or.inr J)
  have cb : c≠b := by intro J; exact N c (Or.inr rfl) (Or.inl J)
  have cd : c≠d := by intro J; exact N c (Or.inr rfl) (Or.inr J)
  change ¬(c<b∨d<a∨(a<b∧d<c)∨(b<a∧c<d)) at E
  by_cases L : a<b
  · exact False.elim (alternating_forbidden _ O' (half_add P A) U' H' S'
      a b c d L (by omega) (by omega) Dn T)
  · exact False.elim (alternating_forbidden _ O' (half_add P A) U' H' S'
      b a d c (by omega) (by omega) (by omega) Cn W)
end A359009.CapOnlyOrbit235
