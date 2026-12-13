import QuadraticCutForm
import ReducedBoolBounds

namespace A359009.QuadraticCutInterval
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier SupportGeometry
open RadicalPower DigonCutCertificate FixedIntervalRecovery FixedPairReplay ReducedBoolBounds
open QuadraticCutForm
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

noncomputable def scaleBox (u : Box) (N : Vec) : Vec :=
  (mulFast u N.1,mulFast u N.2)

noncomputable def heightLinearBox (A B C D : Vec) : Box :=
  let U := va A B
  let UC := vs U C
  add (sub (SignedPairInterval.twice (dotFast A B)) (dotFast U UC))
    (dotFast (vs UC C) D)

noncomputable def quadraticBox (A B C D E F : Vec) : Box :=
  let N := nbox A B C D
  let M := nbox A B E F
  let v := sub (dotFast (va A B) M) (SignedPairInterval.twice (sub (dotFast A B) (dotFast E F)))
  let t := heightLinearBox A B C D
  let Z := va (scaleBox v N) (scaleBox t M)
  let Q := dotFast (vq N) M
  sub (normBool Z) (mulFast (normBool (vs B A)) (squareBool Q))

theorem fastMul_sound (s t : Int) {A B : Box} {a b : R}
    (X : Holds s A a) (Y : Holds t B b) :
    Holds (s*t) (mulFast A B) (a*b) := by
  rw [mulFast_eq]
  exact RawSignedProduct.signed_sound s t X Y

theorem fastSquare_sound (s : Int) {A : Box} {a : R} (X : Holds s A a) :
    Holds (s*s) (squareBool A) (a*a) := by
  rw [squareBool_eq,ReducedSquareBounds.square_eq]
  exact RawSignedProduct.signed_sound s s X X

theorem fastDot_sound (s t : Int) {A B : Vec} {a b : ComplexPair R}
    (X : Covers s A a) (Y : Covers t B b) :
    Holds (s*t) (dotFast A B) (dot a b) := by
  rw [dotFast_eq]
  exact SignedPairInterval.dot_sound s t X Y

theorem fastNorm_sound (s : Int) {A : Vec} {a : ComplexPair R} (X : Covers s A a) :
    Holds (s*s) (normBool A) (norm a) := by
  rw [normBool_eq,ReducedSquareBounds.normFast_eq]
  exact SignedPairInterval.norm_sound s X

theorem scaleBox_sound (s t : Int) {A : Box} {B : Vec} {a : R} {b : ComplexPair R}
    (X : Holds s A a) (Y : Covers t B b) :
    Covers (s*t) (scaleBox A B) (scaleVec a b) :=
  ⟨fastMul_sound s t X Y.1,fastMul_sound s t X Y.2⟩

theorem heightLinearBox_sound (s : Int) {A B C D : Vec} {a b c d : ComplexPair R}
    (X : Covers s A a) (Y : Covers s B b) (Z : Covers s C c) (W : Covers s D d) :
    Holds (s*s) (heightLinearBox A B C D) (cutHeight a b c d) := by
  have U := va_sound X Y
  have UC := vs_sound U Z
  have H := add_sound _ (sub_sound _ (SignedPairInterval.twice_sound _ (fastDot_sound s s X Y))
    (fastDot_sound s s U UC)) (fastDot_sound s s (vs_sound UC Z) W)
  rw [←cut_height_linear] at H
  exact H

theorem quadraticBox_sound (s : Int) {A B C D E F : Vec} {a b c d e f : ComplexPair R}
    (X : Covers s A a) (Y : Covers s B b) (Z : Covers s C c) (W : Covers s D d)
    (J : Covers s E e) (K : Covers s F f) :
    Holds (((s*s)*s)*((s*s)*s)) (quadraticBox A B C D E F) (quadraticScore a b c d e f) := by
  have N := normal_sound X Y Z W
  have M := normal_sound X Y J K
  have V := sub_sound _ (fastDot_sound s s (va_sound X Y) M)
    (SignedPairInterval.twice_sound _ (sub_sound _ (fastDot_sound s s X Y) (fastDot_sound s s J K)))
  have T := heightLinearBox_sound s X Y Z W
  have Y' := va_sound (scaleBox_sound (s*s) s V N) (scaleBox_sound (s*s) s T M)
  have Q := fastDot_sound s s (vq_sound N) M
  have B' := fastMul_sound (s*s) ((s*s)*(s*s)) (fastNorm_sound s (vs_sound Y X)) (fastSquare_sound (s*s) Q)
  rw [show (s*s)*((s*s)*(s*s))=((s*s)*s)*((s*s)*s) by simp only [Int.mul_assoc]] at B'
  exact sub_sound _ (fastNorm_sound ((s*s)*s) Y') B'

end A359009.QuadraticCutInterval
