import PhaseRecurrence

namespace A359009.ScaledPhaseBracket
open Lean.Grind Std A401089 OrderedRing OrderedCircle SupportFourier
open PhaseRecurrence FixedIntervalRecovery
attribute [local instance] Ring.intCast Semiring.natCast

/-- The signed determinant numerator at scaled argument a/s. -/
def tape (s a : Int) : Nat→Int
  | 0=>1
  | 1=>a
  | j+2=>a*tape s a (j+1)-s*s*tape s a j

def test (s a : Int) (J : Nat) : Bool :=
  (List.range (J+1)).all (fun j=> decide (0<tape s a j))

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem tape_eq (s a : Int) (u : R) (U : (s:R)*u=(a:R)) (j : Nat) :
    (tape s a j:R)=(s:R)^j*RecurrenceBracket.rec u j := by
  have h : ∀ j : Nat,
      (tape s a j:R)=(s:R)^j*RecurrenceBracket.rec u j ∧
      (tape s a (j+1):R)=(s:R)^(j+1)*RecurrenceBracket.rec u (j+1) := by
    intro j
    induction j with
    | zero =>
      constructor
      · rw [tape,RecurrenceBracket.rec,Semiring.pow_zero,Semiring.one_mul,Ring.intCast_one]
      · rw [tape,RecurrenceBracket.rec,Semiring.pow_one,U]
    | succ j ih =>
      refine ⟨ih.2,?_⟩
      rw [tape,RecurrenceBracket.rec,Ring.intCast_sub,Ring.intCast_mul,Ring.intCast_mul,Ring.intCast_mul,ih.1,ih.2,
        ←U,Semiring.pow_succ (s:R) (j+1),Semiring.pow_succ (s:R) j]
      grind
  exact (h j).1

theorem tape_positive_iff (s a : Int) (S : 0<s) (u : R) (U : (s:R)*u=(a:R)) (j : Nat) :
    0<tape s a j ↔ 0<RecurrenceBracket.rec u j := by
  have S' : 0<(s:R) := by simpa [Ring.intCast_zero] using (cast_lt' (R:=R) 0 s S)
  have P : 0<(s:R)^j := by
    induction j with
    | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
    | succ j ih => rw [Semiring.pow_succ]; exact mul_pos ih S'
  constructor
  · intro K
    have E : (0:R)<(tape s a j:R) := by simpa [Ring.intCast_zero] using (cast_lt' (R:=R) 0 _ K)
    rw [tape_eq s a u U j] at E
    by_cases L : 0<RecurrenceBracket.rec u j
    · exact L
    · have W := mul_le_mul_of_nonneg_left
        (show RecurrenceBracket.rec u j≤0 by grind) (Std.le_of_lt P)
      rw [Semiring.mul_zero] at W
      grind
  · intro K
    have E : (0:R)<(tape s a j:R) := by rw [tape_eq s a u U j]; exact mul_pos P K
    have E' : ((0:Int):R)<(tape s a j:R) := by simpa only [Ring.intCast_zero] using E
    exact lt_of_intCast_lt_intCast 0 _ E'

theorem test_iff (s a : Int) (S : 0<s) (u : R) (U : (s:R)*u=(a:R)) (J : Nat) :
    test s a J=true ↔ ∀ j≤J,0<RecurrenceBracket.rec u j := by
  unfold test
  constructor
  · intro T j K
    exact (tape_positive_iff s a S u U j).mp
      (of_decide_eq_true (List.all_eq_true.mp T j (List.mem_range.mpr (by omega))))
  · intro T
    apply List.all_eq_true.mpr
    intro j K
    have J' := List.mem_range.mp K
    exact decide_eq_true ((tape_positive_iff s a S u U j).mpr (T j (by omega)))

theorem integer_test_bracket (P : Int→R×R) (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (n : Nat) (N : 2≤n) (U : normSq (P 1).1 (P 1).2=1) (Z : (P (n:Int)).2=0)
    (H : ∀ j : Int,0<j→j<(n:Int)→0<(P j).2)
    (s a : Int) (S : 0<s) (u : R) (Q : (s:R)*u=(a:R)) :
    test s a (n-1)=true ↔ (P 1).1+(P 1).1<u :=
  (test_iff s a S u Q (n-1)).trans (phase_first_coordinate_bound P A n N U Z H u)


def run (s a : Int) : Nat→Int→Int→Bool
  | 0,x,_=>decide (0<x)
  | k+1,x,y=>decide (0<x) && run s a k y (a*y-s*s*x)

def judge (s a : Int) (J : Nat) : Bool := run s a J 1 a

theorem run_iff (s a : Int) (K j : Nat) :
    run s a K (tape s a j) (tape s a (j+1))=true ↔
    ∀ k≤K,0<tape s a (j+k) := by
  induction K generalizing j with
  | zero =>
    simp only [run,decide_eq_true_eq]
    constructor
    · intro H k K
      have E : k=0 := by omega
      simpa [E] using H
    · intro H
      simpa using H 0 (by omega)
  | succ K ih =>
    rw [run,Bool.and_eq_true,decide_eq_true_eq,←tape,ih]
    constructor
    · rintro ⟨H,T⟩ k J
      by_cases Z : k=0
      · simpa [Z] using H
      · have W := T (k-1) (by omega)
        have E : j+1+(k-1)=j+k := by omega
        rwa [E] at W
    · intro H
      refine ⟨by simpa using H 0 (by omega),?_⟩
      intro k J
      have W := H (k+1) (by omega)
      have E : j+(k+1)=j+1+k := by omega
      rwa [E] at W

theorem judge_eq_test (s a : Int) (J : Nat) : judge s a J=test s a J := by
  apply Bool.eq_iff_iff.mpr
  have H := run_iff s a J 0
  simp only [tape, Nat.zero_add] at H
  unfold judge test
  rw [H,List.all_eq_true]
  constructor
  · intro X j J
    exact decide_eq_true (X j (by have := List.mem_range.mp J; omega))
  · intro X j J
    exact of_decide_eq_true (X j (List.mem_range.mpr (by omega)))

end A359009.ScaledPhaseBracket
