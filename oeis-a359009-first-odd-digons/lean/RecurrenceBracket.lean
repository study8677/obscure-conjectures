import FixedPairReplay

namespace A359009.RecurrenceBracket
open Lean.Grind Std OrderedRing

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def rec (t : R) : Nat → R
  | 0 => 1
  | 1 => t
  | j+2 => t*rec t (j+1)-rec t j

def W (t u : R) (j : Nat) : R :=
  rec t (j+1)*rec u j-rec t j*rec u (j+1)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem W_zero (t u : R) : W t u 0=t-u := by
  unfold W
  simp [rec,Semiring.mul_one,Semiring.one_mul]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem W_succ (t u : R) (j : Nat) :
    W t u (j+1)=W t u j+(t-u)*rec t (j+1)*rec u (j+1) := by
  unfold W
  rw [rec,rec]
  grind

theorem positive_above (t u : R) (J : Nat)
    (H : u<t) (P : ∀ j<J,0<rec u j) (Z : rec u J=0) (J0 : 1≤J) :
    ∀ j≤J,0<rec t j := by
  have pair : ∀ j, j<J→0<W t u j∧0<rec t (j+1) := by
    intro j
    induction j with
    | zero =>
      intro h
      have A : 0<W t u 0 := by rw [W_zero]; grind
      have U : 0≤rec u 1 := by
        by_cases B : 1=J
        · rw [B,Z]; exact Std.le_refl _
        · exact Std.le_of_lt (P 1 (by omega))
      have B : 0<rec t 1 := by
        rw [show rec u 1=u from rfl] at U
        change 0<t
        grind
      exact ⟨A,B⟩
    | succ j ih =>
      intro K
      obtain ⟨A,B⟩ := ih (by omega)
      have p : 0<rec u (j+1) := P _ K
      have D : 0<(t-u)*rec t (j+1)*rec u (j+1) :=
        mul_pos (mul_pos (by grind) B) p
      have C : 0<W t u (j+1) := by rw [W_succ]; grind
      have U : 0≤rec u (j+1+1) := by
        by_cases E : j+1+1=J
        · rw [E,Z]; exact Std.le_refl _
        · exact Std.le_of_lt (P _ (by omega))
      have N := mul_nonneg (Std.le_of_lt B) U
      unfold W at C
      have D' : 0<rec t (j+1+1)*rec u (j+1) := by grind
      have R : 0<rec t (j+1+1) := by
        by_cases E : 0<rec t (j+1+1)
        · exact E
        · have PP := mul_le_mul_of_nonneg_right (show rec t (j+1+1)≤0 by grind) (Std.le_of_lt p)
          rw [Semiring.zero_mul] at PP
          grind
      exact ⟨C,R⟩
  intro j hj
  cases j with
  | zero =>
    change 0<(1:R)
    exact OrderedRing.zero_lt_one
  | succ j =>
    exact (pair j (by omega)).2

theorem above_of_positive (t u : R) (J : Nat)
    (P : ∀ j<J,0<rec u j) (Z : rec u J=0) (J0 : 1≤J)
    (T : ∀ j≤J,0<rec t j) : u<t := by
  by_cases H : u<t
  · exact H
  have A : t-u≤0 := by grind
  have B : ∀ j, j<J→W t u j≤0 := by
    intro j
    induction j with
    | zero =>
      intro _
      rwa [W_zero]
    | succ j ih =>
      intro K
      have E := ih (by omega)
      have F : (t-u)*rec t (j+1)≤0 := by
        have F := mul_le_mul_of_nonneg_right A (Std.le_of_lt (T (j+1) (by omega)))
        rwa [Semiring.zero_mul] at F
      have G : (t-u)*rec t (j+1)*rec u (j+1)≤0 := by
        have G := mul_le_mul_of_nonneg_right F (Std.le_of_lt (P _ K))
        rwa [Semiring.zero_mul] at G
      rw [W_succ]
      grind
  obtain ⟨k,rfl⟩ : ∃ k, J=k+1 := ⟨J-1,by omega⟩
  have C := B k (by omega)
  unfold W at C
  rw [Z,Semiring.mul_zero] at C
  have D := mul_pos (T (k+1) (by omega)) (P k (by omega))
  grind

theorem positivity_characterizes_bracket (t u : R) (J : Nat)
    (P : ∀ j<J,0<rec u j) (Z : rec u J=0) (J0 : 1≤J) :
    (∀ j≤J,0<rec t j) ↔ u<t :=
  ⟨above_of_positive t u J P Z J0,fun H=>positive_above t u J H P Z J0⟩

end A359009.RecurrenceBracket
