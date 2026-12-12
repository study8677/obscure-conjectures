import OrderedCircle

namespace A401089

open Lean.Grind Std
open OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast

structure ComplexPair (R : Type) where
  re : R
  im : R

namespace ComplexPair

@[ext] theorem ext {R : Type} {a b : ComplexPair R} (hr : a.re=b.re)
    (hi : a.im=b.im) : a=b := by
  cases a; cases b; simp_all

section Ring
variable {R : Type} [CommRing R]

def real (a : R) : ComplexPair R := ⟨a,0⟩
def add (a b : ComplexPair R) : ComplexPair R := ⟨a.re+b.re,a.im+b.im⟩
def neg (a : ComplexPair R) : ComplexPair R := ⟨-a.re,-a.im⟩
def mul (a b : ComplexPair R) : ComplexPair R :=
  ⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩
def conj (a : ComplexPair R) : ComplexPair R := ⟨a.re,-a.im⟩

def cpower (a : ComplexPair R) : Nat → ComplexPair R
  | 0 => real 1
  | n+1 => mul (cpower a n) a

instance complexCommRing : CommRing (ComplexPair R) where
  add := add
  neg := neg
  sub a b := add a (neg b)
  mul := mul
  natCast := ⟨fun n => real (NatCast.natCast n : R)⟩
  ofNat n := ⟨real (OfNat.ofNat n : R)⟩
  intCast := ⟨fun n => real (IntCast.intCast n : R)⟩
  nsmul := ⟨fun n a => mul (real (NatCast.natCast n : R)) a⟩
  zsmul := ⟨fun n a => mul (real (IntCast.intCast n : R)) a⟩
  npow := ⟨cpower⟩
  add_zero a := by
    change add a (real 0) = a
    apply ext <;> simp only [add, real] <;> grind
  add_comm a b := by
    change add a b = add b a
    apply ext <;> simp only [add] <;> grind
  add_assoc a b c := by
    change add (add a b) c = add a (add b c)
    apply ext <;> simp only [add] <;> grind
  mul_assoc a b c := by
    change mul (mul a b) c = mul a (mul b c)
    apply ext <;> simp only [mul] <;> grind
  mul_one a := by
    change mul a (real 1) = a
    apply ext <;> simp only [real, mul] <;> grind
  one_mul a := by
    change mul (real 1) a = a
    apply ext <;> simp only [real, mul] <;> grind
  left_distrib a b c := by
    change mul a (add b c) = add (mul a b) (mul a c)
    apply ext <;> simp only [add, mul] <;> grind
  right_distrib a b c := by
    change mul (add a b) c = add (mul a c) (mul b c)
    apply ext <;> simp only [add, mul] <;> grind
  mul_zero a := by
    change mul a (real 0) = real 0
    apply ext <;> simp only [real, mul] <;> grind
  zero_mul a := by
    change mul (real 0) a = real 0
    apply ext <;> simp only [real, mul] <;> grind
  neg_add_cancel a := by
    change add (neg a) a = real 0
    apply ext <;> simp only [add, real, neg] <;> grind
  mul_comm a b := by
    change mul a b = mul b a
    apply ext <;> simp only [mul] <;> grind
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    change real (OfNat.ofNat (n+1) : R) = add (real (OfNat.ofNat n:R)) (real 1)
    apply ext
    · exact Semiring.ofNat_succ n
    · simp only [add,real]; grind
  ofNat_eq_natCast n := congrArg real (Semiring.ofNat_eq_natCast n)
  sub_eq_add_neg _ _ := rfl
  neg_zsmul n a := by
    change mul (real (IntCast.intCast (-n):R)) a =
      neg (mul (real (IntCast.intCast n:R)) a)
    have h : (IntCast.intCast (-n):R)= -(IntCast.intCast n:R) := Ring.intCast_neg n
    rw [h]
    apply ext <;> simp only [mul,real,neg] <;> grind
  zsmul_natCast_eq_nsmul n a := by
    have h : (IntCast.intCast (n:Int):R)=(NatCast.natCast n:R) := Ring.intCast_natCast n
    change mul (real (IntCast.intCast (n:Int):R)) a = mul (real (NatCast.natCast n:R)) a
    rw [h]
  intCast_ofNat n := congrArg real (Ring.intCast_ofNat n)
  intCast_neg n := by
    change real (IntCast.intCast (-n):R) = neg (real (IntCast.intCast n:R))
    apply ext
    · exact Ring.intCast_neg n
    · simp only [real,neg]; grind

@[simp] theorem re_add (a b : ComplexPair R) : (a+b).re=a.re+b.re := rfl
@[simp] theorem im_add (a b : ComplexPair R) : (a+b).im=a.im+b.im := rfl
@[simp] theorem re_sub (a b : ComplexPair R) : (a-b).re=a.re-b.re := by
  change a.re+ -b.re=a.re-b.re
  grind
@[simp] theorem im_sub (a b : ComplexPair R) : (a-b).im=a.im-b.im := by
  change a.im+ -b.im=a.im-b.im
  grind
@[simp] theorem re_mul (a b : ComplexPair R) : (a*b).re=a.re*b.re-a.im*b.im := rfl
@[simp] theorem im_mul (a b : ComplexPair R) : (a*b).im=a.re*b.im+a.im*b.re := rfl
@[simp] theorem re_real (r : R) : (real r).re=r := rfl
@[simp] theorem im_real (r : R) : (real r).im=0 := rfl
@[simp] theorem re_conj (a : ComplexPair R) : (conj a).re=a.re := rfl
@[simp] theorem im_conj (a : ComplexPair R) : (conj a).im= -a.im := rfl

theorem conj_add (a b : ComplexPair R) : conj (a+b)=conj a+conj b := by
  apply ext <;> simp only [re_add,im_add,re_conj,im_conj] <;> grind

theorem conj_mul (a b : ComplexPair R) : conj (a*b)=conj a*conj b := by
  apply ext <;> simp only [re_mul,im_mul,re_conj,im_conj] <;> grind

def norm (a : ComplexPair R) : R := OrderedCircle.normSq a.re a.im

theorem norm_prod (a b : ComplexPair R) : norm (a*b)=norm a*norm b :=
  OrderedCircle.norm_mul a.re a.im b.re b.im

theorem mul_conj (a : ComplexPair R) : a*conj a = real (norm a) := by
  apply ext <;> simp only [norm,OrderedCircle.normSq,re_real,im_real,
    re_mul,im_mul,re_conj,im_conj] <;> grind

theorem real_mul (a : R) (z : ComplexPair R) :
    real a*z = ⟨a*z.re,a*z.im⟩ := by
  apply ext <;> simp only [re_mul,im_mul,re_real,im_real] <;> grind

theorem real_add (a b : R) : real (a+b) = (real a : ComplexPair R)+real b := by
  apply ext <;> simp only [re_add,im_add,re_real,im_real] <;> grind

theorem real_sub (a b : R) : real (a-b) = (real a : ComplexPair R)-real b := by
  apply ext <;> simp only [re_sub,im_sub,re_real,im_real] <;> grind

theorem intCast_nonzero (h : ∀ i : Int, i≠0 → (IntCast.intCast i:R)≠0) (i : Int) (hi : i≠0) :
    (IntCast.intCast i : ComplexPair R)≠0 := by
  intro he
  have hp : (IntCast.intCast i:R)=0 := congrArg ComplexPair.re he
  exact h i hi hp

def ofPair (a : R × R) : ComplexPair R := ⟨a.1,a.2⟩

theorem ofPair_mul (a b : R × R) :
    ofPair (OrderedCircle.cmul a b)=ofPair a*ofPair b := rfl

end Ring

section Ordered
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem zero_of_norm_zero (a : ComplexPair R) (h : norm a=0) : a=0 := by
  unfold norm OrderedCircle.normSq at h
  have hr : 0 ≤ a.re*a.re := by simpa [Semiring.pow_two] using (sq_nonneg (a := a.re))
  have hi : 0 ≤ a.im*a.im := by simpa [Semiring.pow_two] using (sq_nonneg (a := a.im))
  have h1 : a.re*a.re=0 := by grind
  have h2 : a.im*a.im=0 := by grind
  apply ext
  · change a.re=0; grind
  · change a.im=0; grind

theorem no_zero_divisors (a b : ComplexPair R) (h : a*b=0) :
    a=0 ∨ b=0 := by
  have hn : norm (0 : ComplexPair R)=0 := by
    change (0:R)*0+0*0=0
    grind
  have hp := norm_prod a b
  rw [h,hn] at hp
  have h' : norm a=0 ∨ norm b=0 := by grind
  exact h'.imp (zero_of_norm_zero a) (zero_of_norm_zero b)

end Ordered
end ComplexPair
end A401089
