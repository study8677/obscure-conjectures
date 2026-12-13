import DigonCutCertificate

namespace A359009.IntegerCensusBridge
open Lean.Grind Std A401089 ComplexPair SupportFourier SupportGeometry UnlabelledChords
open A359009.RadicalPower A359009.ChordSeparation A359009.DigonCutCertificate OrderedRing
attribute [local instance] Ring.intCast Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- A non-positive discriminant cannot support two distinct intersections.
The distinct centers assumption rules out coincident circles. -/
theorem excludes_two_crossings (a b c d x y : ComplexPair R)
    (hn : 0<norm (cutNormal a b c d))
    (hxA : residual a b x=0) (hxB : residual c d x=0)
    (hyA : residual a b y=0) (hyB : residual c d y=0)
    (h : discriminant a b c d≤0) : x=y := by
  by_cases E : x=y
  · exact E
  let n := cutNormal a b c d
  let u := a+b
  let t := cutHeight a b c d
  have X : dot (x-u) n=t := cut_equation a b c d x hxA hxB
  have Y : dot (y-u) n=t := cut_equation a b c d y hyA hyB
  have A : dot (y-u) (quarter n)= -dot (x-u) (quarter n) :=
    opposite_projection x y n u t (norm (b-a)) (by grind) E X Y
      (radial_eq _ _ _ hxA) (radial_eq _ _ _ hyA)
  have S : dot (x-u) (quarter n)*dot (x-u) (quarter n)=discriminant a b c d :=
    transverse_square a b c d x hxA hxB
  have Z : dot (x-u) (quarter n)=0 := by
    have z := sq_nonneg (a:=dot (x-u) (quarter n))
    rw [Semiring.pow_two,S] at z
    grind
  have O : dot (x-y) n=0 := by
    rw [dot_sub]
    rw [dot_sub] at X Y
    grind
  have Q : dot (x-y) (quarter n)=0 := by
    rw [dot_sub]
    rw [Z] at A
    rw [dot_sub] at A Z
    grind
  have H := dot_sq_decomp (x-y) n
  rw [O,Q] at H
  have P := norm_pos_of_ne_zero (x-y) (by intro K; exact E (by grind))
  have M : 0<norm n*norm (x-y) := mul_pos hn P
  grind

def score (a b c d e f : ComplexPair R) : R :=
  let N := cutNormal a b c d
  let M := cutNormal a b e f
  let K := centerTerm N (a+b) M (cutHeight a b c d) (2*(dot a b-dot e f))
  let Q := dot (quarter N) M
  K*K-discriminant a b c d*(Q*Q)

/-- A certified negative upper bound on the separator polynomial implies
strictly opposite third-circle powers at the two base crossings. -/
theorem negative_score_cut (a b c d e f x y : ComplexPair R)
    (hn : 0<norm (cutNormal a b c d)) (H : x≠y)
    (hxA : residual a b x=0) (hxB : residual c d x=0)
    (hyA : residual a b y=0) (hyB : residual c d y=0)
    (neg : score a b c d e f<0) : residual e f x*residual e f y<0 := by
  have I := evaluated_power_product a b c d e f x y (by grind)
    (show norm (a+b-c-d)≠0 from by change norm (cutNormal a b c d)≠0; grind)
    H hxA hxB hyA hyB
  change (norm (cutNormal a b c d)*norm (cutNormal a b c d))*
    (residual e f x*residual e f y) = 4*score a b c d e f at I
  have R' : 4*score a b c d e f<0 :=
    mul_neg_of_pos_of_neg (by grind) neg
  by_cases T : 0≤residual e f x*residual e f y
  · have C := mul_nonneg (mul_nonneg (Std.le_of_lt hn) (Std.le_of_lt hn)) T
    grind
  · grind

end A359009.IntegerCensusBridge
