import CircularEdgeObstruction

namespace A359009.UnitCircleEndpoints
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open A359009.RadicalPower CapAlgebra

variable {R : Type} [Field R]

theorem conj_invol (a : ComplexPair R) : conj (conj a)=a := by
  apply ComplexPair.ext <;> simp only [re_conj,im_conj] <;> grind

theorem conjugate_sum_product (a b : ComplexPair R) (A : norm a=1) (B : norm b=1) :
    conj (a+b)*(a*b)=a+b := by
  have L : conj a*a=1 := by rw [CommSemiring.mul_comm,mul_conj,A]; rfl
  have V : conj b*b=1 := by rw [CommSemiring.mul_comm,mul_conj,B]; rfl
  rw [conj_add]
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem unit_sum_rigid (a b x y : ComplexPair R) (A : norm a=1) (B : norm b=1)
    (X : norm x=1) (Y : norm y=1) (E : a+b=x+y) (N : a+b≠0) :
    (x=a∧y=b)∨(x=b∧y=a) := by
  have L := conjugate_sum_product a b A B
  have V := conjugate_sum_product x y X Y
  rw [←E] at V
  have W : conj (a+b)*(a*b-x*y)=0 := by grind
  have J : conj (a+b)≠0 := by
    intro G
    have Q := congrArg conj G
    rw [conj_invol] at Q
    have Z : conj (0:ComplexPair R)=0 := by apply ComplexPair.ext <;> simp only [re_conj,im_conj] <;> grind
    exact N (Q.trans Z)
  have U := (no_zero_divisors _ _ W).resolve_left J
  have T : (x-a)*(x-b)=0 := by grind
  rcases no_zero_divisors _ _ T with z|z
  · exact Or.inl ⟨by grind,by grind⟩
  · exact Or.inr ⟨by grind,by grind⟩

theorem outer_vertex_on_diameter (a b x : ComplexPair R)
    (A : norm a=1) (B : norm b=1) (X : norm x=1) (N : a+b≠0)
    (H : residual a b (x+x)=0) : x=a∨x=b := by
  let y := a+b-x
  have E : a+b=x+y := by unfold y; grind
  have Y : norm y=1 := by
    unfold y residual norm OrderedCircle.normSq at *
    simp only [dot_formula,re_add,im_add,re_sub,im_sub] at *
    grind
  rcases unit_sum_rigid a b x y A B X Y E N with Q|Q
  · exact Or.inl Q.1
  · exact Or.inr Q.1

theorem distinct_diameter_loses_endpoint (a b c d : ComplexPair R)
    (A : norm a=1) (B : norm b=1) (C : norm c=1) (D : norm d=1)
    (Nonantipodal : c+d≠0) (N : a≠b)
    (NotSame : ¬((a=c∧b=d)∨(a=d∧b=c))) :
    residual c d (a+a)≠0∨residual c d (b+b)≠0 := by
  by_cases X : residual c d (a+a)=0
  · by_cases Y : residual c d (b+b)=0
    · have P := outer_vertex_on_diameter c d a C D A Nonantipodal X
      have Q := outer_vertex_on_diameter c d b C D B Nonantipodal Y
      rcases P with P|P <;> rcases Q with Q|Q <;> grind
    · exact Or.inr Y
  · exact Or.inl X

end A359009.UnitCircleEndpoints
