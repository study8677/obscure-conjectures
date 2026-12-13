import CapCensusBridge235
import OrbitCountRecovery

namespace A359009.CapSeedOrbit235
open Lean.Grind Std
open CapArrangement CapLabelPermutation CapCandidateNormalize CapCensusBridge235 OrbitCountRecovery
open A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier

theorem inverse_label (f g : Nat→Nat) (Q : ∀ i, i<235→g (f i)=i)
    (a : Label) (A : a∈labels) : permute g (permute f a)=a := by
  obtain ⟨h,k⟩ := (label_iff a.1 a.2).mp A
  rw [permute_comp]
  change CapLabelPermutation.sorted (g (f a.1)) (g (f a.2))=a
  rw [Q _ (by omega),Q _ k]
  unfold CapLabelPermutation.sorted
  rw [ite_eq_left h]

theorem back_map {f g : Nat→Nat} (Q : ∀ i, i<235→g (f i)=i)
    {a b c d : Label} (A : a∈labels) (B : b∈labels) (H : MapsPair f a b c d) :
    MapsPair g c d a b := by
  have X := inverse_label f g Q a A
  have Y := inverse_label f g Q b B
  rcases H with ⟨I,J⟩|⟨I,J⟩ <;> rw [I] at X <;> rw [J] at Y
  · exact Or.inl ⟨X,Y⟩
  · exact Or.inr ⟨Y,X⟩

theorem dihedral_back_map {f : Nat→Nat} {a b c d : Label} (A : a∈labels) (B : b∈labels)
    (F : IsDihedral f) (H : MapsPair f a b c d) :
    ∃ g, IsDihedral g ∧ MapsPair g c d a b := by
  rcases F with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact ⟨rotate (-t),Or.inl ⟨-t,rfl⟩, back_map (rotate_inv t) A B H⟩
  · exact ⟨CapLabelPermutation.reflect t,Or.inr ⟨t,rfl⟩, back_map (reflect_inv t) A B H⟩

theorem rotate_reduce (t : Int) : rotate t=rotate (idx t : Int) := by
  funext i
  unfold rotate
  rw [idx_cast]
  unfold idx
  rw [Int.add_emod_emod]

theorem reflect_reduce (t : Int) :
    CapLabelPermutation.reflect t=CapLabelPermutation.reflect (idx t : Int) := by
  funext i
  unfold CapLabelPermutation.reflect
  rw [idx_cast]
  unfold idx
  rw [Int.emod_sub_emod]

def seedImage (f : Nat→Nat) : ChordPair :=
  (permute f (0,2),permute f (18,140))

theorem finite_images : ∀ i : Fin 235,
    seedImage (rotate (i.val:Int))∈orbitList ∧
    seedImage (CapLabelPermutation.reflect (i.val:Int))∈orbitList := by
  let p (i : Nat) : Bool := decide (seedImage (rotate (i:Int))∈orbitList ∧
    seedImage (CapLabelPermutation.reflect (i:Int))∈orbitList)
  have check : (List.range 235).all p=true := by decide +kernel
  intro i
  exact _root_.of_decide_eq_true (List.all_eq_true.mp check i.val (List.mem_range.mpr i.isLt))

theorem orbit_of_noninterleaved_candidate
    (P : Int→Completion×Completion) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P 235=(-1,0)) (complete : CompleteReduced (CapPhaseIso.PointList P))
    (a b : Label) (C : CapPairCandidate.Candidate (CapPhaseIso.PointList P) a b)
    (E : Noninterleaved a b) :
    (a,b)∈orbitList ∨ (b,a)∈orbitList := by
  obtain ⟨f,F,M⟩ := every_noninterleaved_candidate_reduces_to_seed P O A U H complete a b C E
  obtain ⟨g,G,N⟩ := dihedral_back_map C.1 C.2.1 F M
  have R : seedImage g∈orbitList := by
    rcases G with ⟨t,rfl⟩|⟨t,rfl⟩
    · rw [rotate_reduce t]
      exact (finite_images ⟨idx t, idx_bound t⟩).1
    · rw [reflect_reduce t]
      exact (finite_images ⟨idx t, idx_bound t⟩).2
  unfold seedImage at R
  rcases N with ⟨V,W⟩|⟨V,W⟩ <;> rw [V,W] at R
  · exact Or.inl R
  · exact Or.inr R

end A359009.CapSeedOrbit235
