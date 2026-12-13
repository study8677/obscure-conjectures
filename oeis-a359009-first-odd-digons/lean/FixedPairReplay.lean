import FixedIntervalRecovery

namespace A359009.FixedPairReplay
open Lean.Grind Std A401089 ComplexPair SupportFourier SupportGeometry UnlabelledChords OrderedRing
open A359009.RadicalPower A359009.DigonCutCertificate A359009.IntegerCensusBridge FixedIntervalRecovery
attribute [local instance] Ring.intCast Semiring.natCast

abbrev Vec := Box×Box

def exactI (s i : Int) : Box := ⟨s*i,s*i⟩
def va (p q : Vec) : Vec := (add p.1 q.1,add p.2 q.2)
def vs (p q : Vec) : Vec := (sub p.1 q.1,sub p.2 q.2)
def vq (p : Vec) : Vec := (⟨-p.2.hi,-p.2.lo⟩,p.1)
def vd (s : Int) (p q : Vec) : Box := add (mul s p.1 q.1) (mul s p.2 q.2)

def nbox (a b c d : Vec) := vs (vs (va a b) c) d
def hbox (s : Int) (a b c d : Vec) :=
  let N := nbox a b c d
  sub (mul s (exactI s 2) (sub (vd s a b) (vd s c d))) (vd s (va a b) N)

def dbox (s : Int) (a b c d : Vec) :=
  let N := nbox a b c d
  let W := vs b a
  let T := hbox s a b c d
  sub (mul s (vd s N N) (vd s W W)) (mul s T T)

def sbox (s : Int) (a b c d e f : Vec) :=
  let N := nbox a b c d
  let M := nbox a b e f
  let U := va a b
  let T := hbox s a b c d
  let V := mul s (exactI s 2) (sub (vd s a b) (vd s e f))
  let L := add (mul s (vd s N N) (sub (vd s U M) V)) (mul s T (vd s N M))
  let Q := vd s (vq N) M
  sub (mul s L L) (mul s (dbox s a b c d) (mul s Q Q))

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
def Covers (s : Int) (A : Vec) (a : ComplexPair R) : Prop := Holds s A.1 a.re ∧ Holds s A.2 a.im

omit [LT R] [LawfulOrderLT R] [OrderedRing R] in
theorem exact_sound (s i : Int) : Holds s (exactI s i) (i:R) := by
  unfold exactI Holds
  dsimp only
  rw [Ring.intCast_mul]
  exact ⟨Std.le_refl _,Std.le_refl _⟩

theorem va_sound {s : Int} {A B : Vec} {a b : ComplexPair R} (X : Covers s A a) (Y : Covers s B b) :
    Covers s (va A B) (a+b) := ⟨add_sound s X.1 Y.1,add_sound s X.2 Y.2⟩

theorem vs_sound {s : Int} {A B : Vec} {a b : ComplexPair R} (X : Covers s A a) (Y : Covers s B b) :
    Covers s (vs A B) (a-b) := by
  unfold Covers
  rw [re_sub,im_sub]
  exact ⟨sub_sound s X.1 Y.1,sub_sound s X.2 Y.2⟩

theorem vq_sound {s : Int} {A : Vec} {a : ComplexPair R} (X : Covers s A a) :
    Covers s (vq A) (quarter a) := by
  have L := X.2.1
  have U := X.2.2
  refine ⟨?_,X.1⟩
  change ((-A.2.hi:Int):R)≤(s:R)*(-a.im) ∧ (s:R)*(-a.im)≤((-A.2.lo:Int):R)
  rw [Ring.intCast_neg,Ring.intCast_neg]
  constructor <;> grind

theorem vd_sound {s : Int} (P : 0<s) {A B : Vec} {a b : ComplexPair R}
    (X : Covers s A a) (Y : Covers s B b) : Holds s (vd s A B) (dot a b) := by
  rw [dot_formula]
  exact add_sound s (mul_sound s P X.1 Y.1) (mul_sound s P X.2 Y.2)

theorem norm_sound {s : Int} (P : 0<s) {A : Vec} {a : ComplexPair R}
    (X : Covers s A a) : Holds s (vd s A A) (norm a) := by
  have X' := vd_sound P X X
  rwa [dot_formula] at X'

theorem normal_sound {s : Int} {A B C D : Vec} {a b c d : ComplexPair R}
    (X : Covers s A a) (Y : Covers s B b) (Z : Covers s C c) (W : Covers s D d) :
    Covers s (nbox A B C D) (cutNormal a b c d) :=
  vs_sound (vs_sound (va_sound X Y) Z) W

theorem height_sound {s : Int} (P : 0<s) {A B C D : Vec} {a b c d : ComplexPair R}
    (X : Covers s A a) (Y : Covers s B b) (Z : Covers s C c) (W : Covers s D d) :
    Holds s (hbox s A B C D) (cutHeight a b c d) := by
  have K := sub_sound s (vd_sound P X Y) (vd_sound P Z W)
  have U := va_sound X Y
  have N := normal_sound X Y Z W
  have E : (Int.cast (R:=R) 2)=2 := Ring.intCast_ofNat 2
  have E' := mul_sound s P (exact_sound (R:=R) s 2) K
  rw [E] at E'
  exact sub_sound s E' (vd_sound P U N)

theorem disc_sound {s : Int} (P : 0<s) {A B C D : Vec} {a b c d : ComplexPair R}
    (X : Covers s A a) (Y : Covers s B b) (Z : Covers s C c) (W : Covers s D d) :
    Holds s (dbox s A B C D) (discriminant a b c d) := by
  have N := norm_sound P (normal_sound X Y Z W)
  have V := norm_sound P (vs_sound Y X)
  have T := height_sound P X Y Z W
  exact sub_sound s (mul_sound s P N V) (mul_sound s P T T)

theorem score_sound {s : Int} (P : 0<s) {A B C D E F : Vec} {a b c d e f : ComplexPair R}
    (X : Covers s A a) (Y : Covers s B b) (Z : Covers s C c) (W : Covers s D d)
    (U : Covers s E e) (V : Covers s F f) : Holds s (sbox s A B C D E F) (score a b c d e f) := by
  have N := normal_sound X Y Z W
  have M := normal_sound X Y U V
  have O := va_sound X Y
  have T := height_sound P X Y Z W
  have E' : (Int.cast (R:=R) 2)=2 := Ring.intCast_ofNat 2
  have B' := mul_sound s P (exact_sound (R:=R) s 2) (sub_sound s (vd_sound P X Y) (vd_sound P U V))
  rw [E'] at B'
  have L := add_sound s (mul_sound s P (norm_sound P N) (sub_sound s (vd_sound P O M) B'))
    (mul_sound s P T (vd_sound P N M))
  have Q := vd_sound P (vq_sound N) M
  have H := disc_sound P X Y Z W
  exact sub_sound s (mul_sound s P L L) (mul_sound s P H (mul_sound s P Q Q))

end A359009.FixedPairReplay
