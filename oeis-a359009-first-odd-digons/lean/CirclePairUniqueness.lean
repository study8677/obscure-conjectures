import ChordSeparation

namespace A359009.CirclePairUniqueness
open Lean.Grind Std A401089 ComplexPair OrderedRing SupportFourier SupportGeometry UnlabelledChords
open RadicalPower ChordSeparation SharedAnchorSigns

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem at_most_two (a b e f x y z : ComplexPair R) (N : a+b-e-f≠0)
    (E : x≠y) (X : residual a b x=0) (Y : residual a b y=0)
    (Z : residual a b z=0) (X' : residual e f x=0) (Y' : residual e f y=0)
    (Z' : residual e f z=0) : z=x∨z=y := by
  let L := a+b-e-f
  let d := y-x
  have L0 : 0<norm L := norm_pos_of_ne_zero _ N
  have dn : d≠0 := by
    intro H
    exact E (by dsimp [d] at H; grind)
  have d0 : 0<norm d := norm_pos_of_ne_zero _ dn
  have A (p : ComplexPair R) (U : residual a b p=0) (V : residual e f p=0) :
      dot (p-x) L=0 := by
    have J := radical_residual a b e f p
    have K := radical_residual a b e f x
    rw [U,V] at J
    rw [X,X'] at K
    rw [dot_sub]
    change 0-0=2*(dot p L-2*(dot a b-dot e f)) at J
    change 0-0=2*(dot x L-2*(dot a b-dot e f)) at K
    grind
  have formula := dot_by_normal d L (z-x) (z-x) (A y Y Y')
  rw [A z Z Z'] at formula
  have zero : det d (z-x)=0 := by
    by_cases Q : det d (z-x)=0
    · exact Q
    exfalso
    have pos := mul_pos d0 L0
    have sq : 0<det d (z-x)*det d (z-x) := by
      by_cases K : 0<det d (z-x)
      · exact mul_pos K K
      · have J : det d (z-x)<0 := by grind
        exact mul_pos_of_neg_of_neg J J
    have bad := mul_pos pos sq
    rw [Semiring.zero_mul,Semiring.mul_zero] at formula
    rw [←formula] at bad
    grind
  exact secant_at_most_two (a+b) x y z (norm (b-a))
    (radial_eq _ _ _ X) (radial_eq _ _ _ Y) (radial_eq _ _ _ Z) E zero

end A359009.CirclePairUniqueness
