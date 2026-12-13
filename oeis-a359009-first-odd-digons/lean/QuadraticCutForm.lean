import IntegerCensusBridge

namespace A359009.QuadraticCutForm
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier SupportGeometry UnlabelledChords
open RadicalPower DigonCutCertificate IntegerCensusBridge

variable {R : Type} [Field R]
attribute [local instance] Ring.intCast Semiring.natCast

def scaleVec (u : R) (X : ComplexPair R) : ComplexPair R :=
  ⟨u*X.re,u*X.im⟩

def factoredScore (N M W : ComplexPair R) (t v : R) : R :=
  let Q := dot (quarter N) M
  norm (scaleVec v N + scaleVec t M) - norm W*(Q*Q)

theorem factor_identity (N M W : ComplexPair R) (t v : R) :
    let K := norm N*v+t*dot N M
    let Q := dot (quarter N) M
    K*K-(norm N*norm W-t*t)*(Q*Q)=norm N*factoredScore N M W t v := by
  unfold factoredScore scaleVec quarter norm OrderedCircle.normSq
  simp only [dot_formula,re_add,im_add]
  grind

def quadraticScore (a b c d e f : ComplexPair R) : R :=
  let N := cutNormal a b c d
  let M := cutNormal a b e f
  let v := dot (a+b) M-2*(dot a b-dot e f)
  factoredScore N M (b-a) (cutHeight a b c d) v

theorem score_factor (a b c d e f : ComplexPair R) :
    score a b c d e f=norm (cutNormal a b c d)*quadraticScore a b c d e f := by
  unfold score quadraticScore centerTerm discriminant
  exact factor_identity _ _ _ _ _

theorem cut_height_linear (a b c d : ComplexPair R) :
    cutHeight a b c d = 2*dot a b - dot (a+b) (a+b-c) + dot (a+b-c-c) d := by
  unfold cutHeight cutNormal
  simp only [dot_formula,re_add,re_sub,im_add,im_sub]
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem quadratic_negative_cut (a b c d e f x y : ComplexPair R)
    (hn : 0<norm (cutNormal a b c d)) (H : x≠y)
    (hxA : residual a b x=0) (hxB : residual c d x=0)
    (hyA : residual a b y=0) (hyB : residual c d y=0)
    (neg : quadraticScore a b c d e f<0) : residual e f x*residual e f y<0 := by
  apply negative_score_cut a b c d e f x y hn H hxA hxB hyA hyB
  rw [score_factor]
  exact mul_neg_of_pos_of_neg hn neg

end A359009.QuadraticCutForm
