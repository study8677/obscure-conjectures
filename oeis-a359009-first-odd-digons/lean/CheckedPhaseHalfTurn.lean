import AllPhaseBrackets

namespace A359009.CheckedPhaseHalfTurn
open Lean.Grind Std A401089 OrderedRing OrderedCircle SupportFourier
open ScaledPhaseBracket FixedIntervalRecovery
attribute [local instance] Ring.intCast Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- A pair of positive/negative Boolean certificates bounds the real coordinate
of the unit generator whose first half-turn has positive imaginary parts. -/
theorem actual_bracket (P : Int→R×R) (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (n : Nat) (N : 2≤n) (U : normSq (P 1).1 (P 1).2=1) (Z : (P (n:Int)).2=0)
    (H : ∀ j : Int,0<j→j<(n:Int)→0<(P j).2)
    (s l h : Int) (S : 0<s)
    (L : judge s l (n-1)=false) (B : judge s h (n-1)=true) :
    (l:R)≤(s:R)*((P 1).1+(P 1).1) ∧ (s:R)*((P 1).1+(P 1).1)<(h:R) := by
  have S' : 0<(s:R) := by simpa [Ring.intCast_zero] using (cast_lt' (R:=R) 0 s S)
  let x : R := (l:R)*(s:R)⁻¹
  let y : R := (h:R)*(s:R)⁻¹
  have XI : (s:R)*x=(l:R) := by
    unfold x
    have E : (s:R)*(s:R)⁻¹=1 := Field.mul_inv_cancel (by grind)
    grind
  have YI : (s:R)*y=(h:R) := by
    unfold y
    have E : (s:R)*(s:R)⁻¹=1 := Field.mul_inv_cancel (by grind)
    grind
  rw [judge_eq_test] at L B
  have F := integer_test_bracket P A n N U Z H s l S x XI
  have F' := integer_test_bracket P A n N U Z H s h S y YI
  have NL : x≤(P 1).1+(P 1).1 := by
    have J : ¬(P 1).1+(P 1).1<x := by
      intro K
      have X := F.mpr K
      rw [X] at L
      cases L
    grind
  have NU := F'.mp B
  rw [←XI,←YI]
  exact ⟨mul_le_mul_of_nonneg_left NL (Std.le_of_lt S'),mul_lt_mul_of_pos_left NU S'⟩

end A359009.CheckedPhaseHalfTurn
