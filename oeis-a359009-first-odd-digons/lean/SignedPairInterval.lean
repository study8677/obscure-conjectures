import RawSignedProduct

namespace A359009.SignedPairInterval
open Lean.Grind Std A401089 ComplexPair SupportFourier SupportGeometry UnlabelledChords OrderedRing
open RadicalPower DigonCutCertificate IntegerCensusBridge FixedIntervalRecovery FixedPairReplay
attribute [local instance] Ring.intCast Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def rawDot (a b : Vec) : Box :=
  add (RawSignedProduct.signedMul a.1 b.1) (RawSignedProduct.signedMul a.2 b.2)

theorem dot_sound (s t : Int) {A B : Vec} {a b : ComplexPair R}
    (H : Covers s A a) (K : Covers t B b) : Holds (s*t) (rawDot A B) (dot a b) := by
  rw [dot_formula]
  exact add_sound _ (RawSignedProduct.signed_sound s t H.1 K.1) (RawSignedProduct.signed_sound s t H.2 K.2)

theorem norm_sound (s : Int) {A : Vec} {a : ComplexPair R} (H : Covers s A a) :
    Holds (s*s) (rawDot A A) (norm a) := by
  have J := dot_sound s s H H
  rwa [dot_formula] at J

def twice (a : Box) : Box := add a a

theorem twice_sound (s : Int) {A : Box} {a : R} (H : Holds s A a) :
    Holds s (twice A) (2*a) := by
  have E : (2:R)*a=a+a := by grind
  rw [E]
  exact add_sound s H H

def rawHeight (a b c d : Vec) : Box :=
  let N := nbox a b c d
  sub (twice (sub (rawDot a b) (rawDot c d))) (rawDot (va a b) N)

theorem height_sound (s : Int) {A B C D : Vec} {a b c d : ComplexPair R}
    (X : Covers s A a) (Y : Covers s B b) (Z : Covers s C c) (W : Covers s D d) :
    Holds (s*s) (rawHeight A B C D) (cutHeight a b c d) :=
  sub_sound _ (twice_sound _ (sub_sound _ (dot_sound s s X Y) (dot_sound s s Z W)))
    (dot_sound s s (va_sound X Y) (normal_sound X Y Z W))

def rawDisc (a b c d : Vec) : Box :=
  let N := nbox a b c d
  let W := vs b a
  let T := rawHeight a b c d
  sub (RawSignedProduct.signedMul (rawDot N N) (rawDot W W)) (RawSignedProduct.signedMul T T)

theorem disc_sound (s : Int) {A B C D : Vec} {a b c d : ComplexPair R}
    (X : Covers s A a) (Y : Covers s B b) (Z : Covers s C c) (W : Covers s D d) :
    Holds ((s*s)*(s*s)) (rawDisc A B C D) (discriminant a b c d) := by
  have N := norm_sound s (normal_sound X Y Z W)
  have V := norm_sound s (vs_sound Y X)
  have T := height_sound s X Y Z W
  exact sub_sound _ (RawSignedProduct.signed_sound _ _ N V) (RawSignedProduct.signed_sound _ _ T T)

def rawScore (a b c d e f : Vec) : Box :=
  let N := nbox a b c d
  let M := nbox a b e f
  let U := va a b
  let T := rawHeight a b c d
  let V := twice (sub (rawDot a b) (rawDot e f))
  let L := add (RawSignedProduct.signedMul (rawDot N N) (sub (rawDot U M) V)) (RawSignedProduct.signedMul T (rawDot N M))
  let Q := rawDot (vq N) M
  sub (RawSignedProduct.signedMul L L) (RawSignedProduct.signedMul (rawDisc a b c d) (RawSignedProduct.signedMul Q Q))

theorem score_sound (s : Int) {A B C D E F : Vec} {a b c d e f : ComplexPair R}
    (X : Covers s A a) (Y : Covers s B b) (Z : Covers s C c) (W : Covers s D d)
    (U : Covers s E e) (V : Covers s F f) :
    Holds (((s*s)*(s*s))*((s*s)*(s*s))) (rawScore A B C D E F) (score a b c d e f) := by
  have N := normal_sound X Y Z W
  have M := normal_sound X Y U V
  have O := va_sound X Y
  have T := height_sound s X Y Z W
  have B' := twice_sound _ (sub_sound _ (dot_sound s s X Y) (dot_sound s s U V))
  have L := add_sound _ (RawSignedProduct.signed_sound _ _ (norm_sound s N) (sub_sound _ (dot_sound s s O M) B'))
    (RawSignedProduct.signed_sound _ _ T (dot_sound s s N M))
  have Q := dot_sound s s (vq_sound N) M
  have H := disc_sound s X Y Z W
  exact sub_sound _ (RawSignedProduct.signed_sound _ _ L L) (RawSignedProduct.signed_sound _ _ H (RawSignedProduct.signed_sound _ _ Q Q))

end A359009.SignedPairInterval
