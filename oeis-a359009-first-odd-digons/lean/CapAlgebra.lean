import CanonicalRunReplay

namespace A359009.CapAlgebra
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open A359009.RadicalPower FixedIntervalRecovery FixedPairReplay
open A359009.IntegerCensusBridge CanonicalRowReplay
attribute [local instance] Ring.intCast Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem norm_add (a b : ComplexPair R) : norm (a+b)=norm a+norm b+2*dot a b := by
  unfold norm OrderedCircle.normSq
  simp only [dot_formula,re_add,im_add]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem power_identity (a b p : ComplexPair R) : residual a b p=norm (p-(a+b))-norm (b-a) := by
  unfold residual norm OrderedCircle.normSq
  simp only [dot_formula,re_add,im_add,re_sub,im_sub]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_add_left (a b c : ComplexPair R) : dot (a+b) c=dot a c+dot b c := by
  simp only [dot_formula,re_add,im_add]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem projection_identity (v W : ComplexPair R) :
    dot v W*dot v W+dot v (quarter W)*dot v (quarter W)=norm W*norm v := by
  have D := dot_sq_decomp v W
  grind

def coordX (S W p : ComplexPair R) : R := dot (p-S) W
def coordY (S W p : ComplexPair R) : R := dot (p-S) (quarter W)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem projected_power (S W a b p : ComplexPair R) :
    norm W * residual a b p =
    (coordX S W p+dot (S-(a+b)) W)*(coordX S W p+dot (S-(a+b)) W)+
    (coordY S W p+dot (S-(a+b)) (quarter W))*(coordY S W p+dot (S-(a+b)) (quarter W))-
      norm W*norm (b-a) := by
  have E : p-(a+b)=(p-S)+(S-(a+b)) := by grind
  have J := projection_identity (p-(a+b)) W
  rw [E,dot_add_left,dot_add_left] at J
  rw [power_identity]
  unfold coordX coordY
  have K : norm W * norm (p-(a+b)) =
      (dot (p-S) W+dot (S-(a+b)) W)*(dot (p-S) W+dot (S-(a+b)) W)+
      (dot (p-S) (quarter W)+dot (S-(a+b)) (quarter W)) *
        (dot (p-S) (quarter W)+dot (S-(a+b)) (quarter W)) := by
    rw [E] 
    exact J.symm
  grind

/-- A nonnegative rational lower bound for the projected cap height gives
a common squared bound on the perpendicular cap coordinate. -/
theorem crescent_bounds (S L p : ComplexPair R) (r Rbig h0 : R)
    (Small : norm (p-S)≤r) (Outside : Rbig≤norm (p-L))
    (N0 : 0≤norm (S-L)) (H0 : 0≤h0) (H2 : 2*h0≤Rbig-norm (S-L)-r) :
    h0≤coordX S (S-L) p ∧
    coordX S (S-L) p*coordX S (S-L) p≤norm (S-L)*r ∧
    coordY S (S-L) p*coordY S (S-L) p≤norm (S-L)*r-h0*h0 := by
  let W := S-L
  let X := coordX S W p
  let Y := coordY S W p
  have I : norm (p-L)=norm (p-S)+norm W+2*X := by
    have E : p-L=(p-S)+W := by unfold W; grind
    rw [E,norm_add]
    rfl
  have XL : h0≤X := by
    unfold W at I
    grind
  have NX := mul_le_mul_of_nonneg_left Small N0
  have P : X*X+Y*Y=norm W*norm (p-S) := projection_identity (p-S) W
  have HY := sq_nonneg (a:=Y)
  rw [Semiring.pow_two] at HY
  have HL : h0*h0≤X*X := Std.le_trans (mul_le_mul_of_nonneg_right XL H0)
    (mul_le_mul_of_nonneg_left XL (Std.le_trans H0 XL))
  exact ⟨XL,by grind,by grind⟩

end A359009.CapAlgebra
