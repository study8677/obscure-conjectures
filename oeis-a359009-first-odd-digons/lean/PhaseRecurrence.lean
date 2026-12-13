import RecurrenceBracket

namespace A359009.PhaseRecurrence
open Lean.Grind Std A401089 OrderedRing OrderedCircle SupportFourier
open RecurrenceBracket

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem im_step (P : Int→R×R) (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (j : Int) :
    (P (j+1+1)).2=((P 1).1+(P 1).1)*(P (j+1)).2-(P j).2 := by
  rw [A (j+1) 1,A j 1]
  unfold cmul normSq at *
  dsimp
  have E : (P j).2*((P 1).1*(P 1).1+(P 1).2*(P 1).2)=(P j).2 := by
    rw [U,Semiring.mul_one]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sine_rec (P : Int→R×R) (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (j : Nat) :
    (P ((j:Int)+1)).2=RecurrenceBracket.rec ((P 1).1+(P 1).1) j*(P 1).2 := by
  let u := (P 1).1+(P 1).1
  let s := (P 1).2
  have h : ∀ j : Nat, (P ((j:Int)+1)).2=RecurrenceBracket.rec u j*s ∧
      (P ((j:Int)+2)).2=RecurrenceBracket.rec u (j+1)*s := by
    intro j
    induction j with
    | zero =>
      have B := congrArg Prod.snd (A 1 1)
      unfold cmul at B
      dsimp at B
      constructor
      · change s=1*s
        rw [Semiring.one_mul]
      · change (P 2).2=u*s
        unfold u s
        grind
    | succ j ih =>
      have J : (↑(j+1):Int)+1=(j:Int)+2 := by omega
      have K : (↑(j+1):Int)+2=(j:Int)+1+1+1 := by omega
      change (P (↑(j+1)+1)).2=RecurrenceBracket.rec u (j+1)*s ∧ (P (↑(j+1)+2)).2=RecurrenceBracket.rec u (j+1+1)*s
      rw [J,K]
      refine ⟨ih.2,?_⟩
      have H := im_step P A U ((j:Int)+1)
      have L : ((j:Int)+1+1)=(j:Int)+2 := by omega
      rw [L,ih.2,ih.1] at H
      change (P ((j:Int)+2+1)).2=u*(RecurrenceBracket.rec u (j+1)*s)-RecurrenceBracket.rec u j*s at H
      rw [show ((j:Int)+1+1+1)=(j:Int)+2+1 by omega,H,RecurrenceBracket.rec]
      grind
  exact (h j).1

theorem recurrence_at_phase (P : Int→R×R) (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (n : Nat) (N : 2≤n) (U : normSq (P 1).1 (P 1).2=1) (Z : (P (n:Int)).2=0)
    (H : ∀ j : Int,0<j→j<(n:Int)→0<(P j).2) :
    (∀ j<n-1,0<RecurrenceBracket.rec ((P 1).1+(P 1).1) j) ∧ RecurrenceBracket.rec ((P 1).1+(P 1).1) (n-1)=0 := by
  have S : 0<(P 1).2 := H 1 (by omega) (by omega)
  constructor
  · intro j jn
    have E := sine_rec P A U j
    have T := H ((j:Int)+1) (by omega) (by omega)
    by_cases B : 0<RecurrenceBracket.rec ((P 1).1+(P 1).1) j
    · exact B
    · have L := mul_le_mul_of_nonneg_right
        (show RecurrenceBracket.rec ((P 1).1+(P 1).1) j≤0 by grind) (Std.le_of_lt S)
      rw [Semiring.zero_mul,←E] at L
      grind
  · have E := sine_rec P A U (n-1)
    have G : ((↑(n-1):Int)+1)=(n:Int) := by omega
    rw [G,Z] at E
    have W := congrArg (fun x : R=>x*((P 1).2)⁻¹) E
    have K : (P 1).2*((P 1).2)⁻¹=1 := Field.mul_inv_cancel (by grind)
    simp only [Semiring.zero_mul,Semiring.mul_assoc,K,Semiring.mul_one] at W
    exact W.symm

theorem phase_first_coordinate_bound (P : Int→R×R) (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (n : Nat) (N : 2≤n) (U : normSq (P 1).1 (P 1).2=1) (Z : (P (n:Int)).2=0)
    (H : ∀ j : Int,0<j→j<(n:Int)→0<(P j).2) (t : R) :
    (∀ j≤n-1,0<RecurrenceBracket.rec t j) ↔ (P 1).1+(P 1).1<t := by
  obtain ⟨K,L⟩ := recurrence_at_phase P A n N U Z H
  exact positivity_characterizes_bracket t _ (n-1) K L (by omega)

end A359009.PhaseRecurrence
