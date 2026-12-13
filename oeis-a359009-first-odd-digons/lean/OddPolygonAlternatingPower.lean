import AlternatingPolygonPower

namespace A359009.OddPolygonAlternatingPower
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open RadicalPower AlternatingPolygonPower

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [IsLinearOrder R] [OrderedRing R] in
theorem real_nonzero (n : Nat) (Odd : n%2=1) (P : Int→R×R)
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (H : P (n:Int)=(-1,0))
    (S : ∀ j,0<j→j<(n:Int)→0<(P j).2) (d : Int) (D : 0<d) (E : d<(n:Int)) :
    (P d).1≠0 := by
  intro r
  have I : (P (d+d)).2=0 := by
    rw [A]
    change (P d).1*(P d).2+(P d).2*(P d).1=0
    simp only [r,Semiring.zero_mul,Semiring.mul_zero,Semiring.add_zero]
  by_cases Q : d+d<(n:Int)
  · have J := S (d+d) (by omega) Q
    rw [I] at J
    exact Std.lt_irrefl J
  · have G := S (d+d-(n:Int)) (by omega) (by omega)
    rw [show d+d=(d+d-(n:Int))+(n:Int) by omega,A,H] at I
    change (P (d+d-(n:Int))).1*0+(P (d+d-(n:Int))).2*(-1)=0 at I
    have V : (P (d+d-(n:Int))).2=0 := by grind
    rw [V] at G
    exact Std.lt_irrefl G

theorem alternating_outer_power (n : Nat) (Odd : n%2=1) (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P (n:Int)=(-1,0)) (S : ∀ j,0<j→j<(n:Int)→0<(P j).2) (a b c d : Int)
    (A0 : 0≤a) (AB : a<b) (BC : b<c) (CD : c<d) (Dn : d<(n:Int)) :
    residual (point P a) (point P c) (point P b+point P b) *
      residual (point P a) (point P c) (point P d+point P d)<0 := by
  rw [outer_power_factor P O A U,outer_power_factor P O A U]
  have L := im_neg P O A U (n:Int) (b-c) S (by omega) (by omega)
  have Q1 := S (b-a) (by omega) (by omega)
  have Q2 := S (d-a) (by omega) (by omega)
  have Q3 := S (d-c) (by omega) (by omega)
  have N := real_nonzero n Odd P A H S (c-a) (by omega) (by omega)
  have Neg := mul_neg_of_pos_of_neg (show (0:R)<16 by grind) (mul_neg_of_pos_of_neg Q1 L)
  have Pos := mul_pos (show (0:R)<16 by grind) (mul_pos Q2 Q3)
  by_cases T : 0<(P (c-a)).1
  · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos Neg T) (mul_pos Pos T)
  · have Z : (P (c-a)).1<0 := by grind
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg Neg Z) (mul_neg_of_pos_of_neg Pos Z)

end A359009.OddPolygonAlternatingPower
