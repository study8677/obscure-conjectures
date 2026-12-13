import SharedAnchorArcBlock
import CapPhaseIso

namespace A359009.AlternatingPolygonPower
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open A359009.RadicalPower A359009.SharedAnchorSigns

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def point (P : Int→R×R) (i : Int) : ComplexPair R := ofPair (P (i+i))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem diff_factor (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (i j : Int) :
    point P i-point P j=ofPair (P (i+j))*⟨0,2*(P (i-j)).2⟩ := by
  unfold point
  rw [show i+i=(i+j)+(i-j) by omega,show j+j=(i+j)+ -(i-j) by omega,A (i+j) (i-j),A (i+j) (-(i-j)),
    unit_phase_conj P O A U,ofPair_mul,ofPair_mul]
  have E : ofPair (P (i-j))-ofPair (cconj (P (i-j)))=(⟨0,2*(P (i-j)).2⟩:ComplexPair R) := by
    apply ComplexPair.ext
    · simp only [re_sub]
      change (P (i-j)).1-(P (i-j)).1=0
      grind
    · simp only [im_sub]
      change (P (i-j)).2- -(P (i-j)).2=2*(P (i-j)).2
      grind
  rw [←E]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem outer_power_factor (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (a b i : Int) :
    residual (point P a) (point P b) (point P i+point P i)=
      16*((P (i-a)).2*(P (i-b)).2)*(P (b-a)).1 := by
  have E (j : Int) : point P i+point P i-(point P j+point P j)=
      ofPair ((2:R),0)*(point P i-point P j) := by
    apply ComplexPair.ext
    · simp only [re_sub,re_add,re_mul,im_sub]
      change _=(2:R)*((point P i).re-(point P j).re)-0*((point P i).im-(point P j).im)
      grind
    · simp only [im_sub,im_add,im_mul,re_sub]
      change _=(2:R)*((point P i).im-(point P j).im)+0*((point P i).re-(point P j).re)
      grind
  have H : conj (ofPair (P (i+a)))*ofPair (P (i+b))=ofPair (P (b-a)) := by
    change ofPair (cconj (P (i+a)))*ofPair (P (i+b))=_
    rw [←unit_phase_conj P O A U,←ofPair_mul,←A]
    congr 2
    omega
  unfold residual
  rw [E a,E b,diff_factor P O A U i a,diff_factor P O A U i b]
  have V (u v : ComplexPair R) : dot (ofPair (2,0)*u) (ofPair (2,0)*v)=4*dot u v := by
    simp only [dot_formula,re_mul,im_mul]
    change ((2:R)*u.re-0*u.im)*((2:R)*v.re-0*v.im)+
      ((2:R)*u.im+0*u.re)*((2:R)*v.im+0*v.re)=_
    grind
  rw [V,dot_mul_move,←Semiring.mul_assoc,H]
  simp only [dot_formula,re_mul,im_mul]
  change 4*((0:R)*_+(2*(P (i-a)).2)*((P (b-a)).1*(2*(P (i-b)).2)+ (P (b-a)).2*0))=_
  grind

theorem im_neg (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (n d : Int) (S : ∀ j,0<j→j<n→0<(P j).2) (D : -n<d) (E : d<0) :
    (P d).2<0 := by
  rw [show d= -(-d) by omega,unit_phase_conj P O A U]
  change -(P (-d)).2<0
  have Q := S (-d) (by omega) (by omega)
  grind

omit [IsLinearOrder R] [OrderedRing R] in
theorem real_nonzero235 (P : Int→R×R)
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (H : P 235=(-1,0))
    (S : ∀ j,0<j→j<235→0<(P j).2) (d : Int) (D : 0<d) (E : d<235) :
    (P d).1≠0 := by
  intro r
  have I : (P (d+d)).2=0 := by
    rw [A]
    change (P d).1*(P d).2+(P d).2*(P d).1=0
    simp only [r,Semiring.zero_mul,Semiring.mul_zero,Semiring.add_zero]
  by_cases Q : d+d<235
  · have J := S (d+d) (by omega) Q
    rw [I] at J
    exact Std.lt_irrefl J
  · have G := S (d+d-235) (by omega) (by omega)
    rw [show d+d=(d+d-235)+235 by omega,A,H] at I
    change (P (d+d-235)).1*0+(P (d+d-235)).2*(-1)=0 at I
    have V : (P (d+d-235)).2=0 := by grind
    rw [V] at G
    exact Std.lt_irrefl G

theorem alternating_outer_power235 (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P 235=(-1,0)) (S : ∀ j,0<j→j<235→0<(P j).2) (a b c d : Int)
    (A0 : 0≤a) (AB : a<b) (BC : b<c) (CD : c<d) (Dn : d<235) :
    residual (point P a) (point P c) (point P b+point P b) *
      residual (point P a) (point P c) (point P d+point P d)<0 := by
  rw [outer_power_factor P O A U,outer_power_factor P O A U]
  have L := im_neg P O A U 235 (b-c) S (by omega) (by omega)
  have Q1 := S (b-a) (by omega) (by omega)
  have Q2 := S (d-a) (by omega) (by omega)
  have Q3 := S (d-c) (by omega) (by omega)
  have N := real_nonzero235 P A H S (c-a) (by omega) (by omega)
  have Neg := mul_neg_of_pos_of_neg (show (0:R)<16 by grind) (mul_neg_of_pos_of_neg Q1 L)
  have Pos := mul_pos (show (0:R)<16 by grind) (mul_pos Q2 Q3)
  by_cases T : 0<(P (c-a)).1
  · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos Neg T) (mul_pos Pos T)
  · have Z : (P (c-a)).1<0 := by grind
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg Neg Z) (mul_neg_of_pos_of_neg Pos Z)

end A359009.AlternatingPolygonPower
