import PrimitivePolynomial

namespace A401089.PolynomialFrobenius
open Lean.Grind PrimitivePolynomial
attribute [local instance] Lean.Grind.Ring.intCast

section Generic
variable {A : Type} [CommRing A]

def sumR (li : List Nat) (f : Nat → A) : A :=
  li.foldr (fun i s => f i+s) 0

theorem sumR_congr (li : List Nat) (f g : Nat → A)
    (h : ∀ i∈li, f i=g i) : sumR li f=sumR li g := by
  induction li with
  | nil => rfl
  | cons a li ih =>
    change f a+sumR li f=g a+sumR li g
    rw [h a (by simp),ih (fun i hi => h i (by simp [hi]))]

theorem sumR_add (li : List Nat) (f g : Nat → A) :
    sumR li (fun i => f i+g i)=sumR li f+sumR li g := by
  induction li with
  | nil => change (0:A)=0+0; grind
  | cons a li ih =>
    change f a+g a+sumR li (fun i => f i+g i)=f a+sumR li f+(g a+sumR li g)
    rw [ih]
    grind

theorem sumR_mul (li : List Nat) (f : Nat → A) (a : A) :
    sumR li (fun i => a*f i)=a*sumR li f := by
  induction li with
  | nil => change 0=a*0; grind
  | cons i li ih =>
    change a*f i+sumR li (fun j => a*f j)=a*(f i+sumR li f)
    rw [ih]
    grind

theorem sumR_append (li lj : List Nat) (f : Nat → A) :
    sumR (li++lj) f=sumR li f+sumR lj f := by
  induction li with
  | nil => change sumR lj f=0+sumR lj f; grind
  | cons i li ih =>
    change f i+sumR (li++lj) f=f i+sumR li f+sumR lj f
    rw [ih]
    grind

theorem sumR_map (li : List Nat) (f : Nat → A) (g : Nat → Nat) :
    sumR (li.map g) f=sumR li (fun i => f (g i)) := by
  induction li with
  | nil => rfl
  | cons i li ih =>
    change f (g i)+sumR (li.map g) f = f (g i)+sumR li (fun j => f (g j))
    rw [ih]

def binTerm (n k : Nat) (a b : A) : A :=
  (binomial n k : A)*a^k*b^(n-k)

theorem generalized_binomial (a b : A) (n : Nat) :
    (a+b)^n=sumR (List.range (n+1)) (fun i => binTerm n i a b) := by
  induction n with
  | zero =>
    change (a+b)^0=binTerm 0 0 a b+0
    simp only [binTerm,binomial_zero,Nat.sub_zero,Semiring.pow_zero]
    grind
  | succ n ih =>
    let E (j : Nat) := (binomial n j : A)*a^j*b^(n+1-j)
    let D (j : Nat) := if j=0 then 0 else (binomial n (j-1) : A)*a^j*b^(n+1-j)
    have hterm (j : Nat) : binTerm (n+1) j a b=E j+D j := by
      cases j with
      | zero =>
        simp only [binTerm,E,D,binomial_zero,ite_true]
        grind
      | succ j =>
        simp only [binTerm,E,D,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
        have h : binomial (n+1) (j+1)=binomial n j+binomial n (j+1) := rfl
        rw [h,Ring.intCast_add]
        grind
    have hE : sumR (List.range (n+1+1)) E=
        b*sumR (List.range (n+1)) (fun j => binTerm n j a b) := by
      conv => lhs; rw [List.range_succ,sumR_append]
      have hlast : sumR [n+1] E=0 := by
        change E (n+1)+0=0
        simp only [E,binomial_above n (n+1) (by omega)]
        grind
      rw [hlast,Semiring.add_zero,← sumR_mul]
      apply sumR_congr
      intro j hj
      have hj' := List.mem_range.mp hj
      have h : n+1-j=(n-j)+1 := by omega
      dsimp [E,binTerm]
      rw [h,Semiring.pow_succ]
      grind
    have hD : sumR (List.range (n+1+1)) D=
        a*sumR (List.range (n+1)) (fun j => binTerm n j a b) := by
      conv => lhs; rw [List.range_succ_eq_map]
      change D 0+sumR ((List.range (n+1)).map Nat.succ) D=_
      have h0 : D 0=0 := rfl
      rw [h0,Semiring.add_comm (0:A),Semiring.add_zero,sumR_map,← sumR_mul]
      apply sumR_congr
      intro j _
      have h : n+1-(j+1)=n-j := by omega
      simp only [D,binTerm,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
      change (binomial n j:A)*a^(j+1)*b^(n+1-(j+1))=
        a*((binomial n j:A)*a^j*b^(n-j))
      rw [h,Semiring.pow_succ]
      grind
    rw [Semiring.pow_succ,ih,sumR_congr _ _ _ (fun j _ => hterm j),sumR_add,hE,hD]
    grind

theorem sumR_multiple (li : List Nat) (f : Nat → A) (a : A)
    (h : ∀ i∈li, ∃ b : A, f i=a*b) : ∃ b : A, sumR li f=a*b := by
  induction li with
  | nil => exact ⟨0,by change 0=a*0; grind⟩
  | cons i li ih =>
    obtain ⟨b,hb⟩ := h i (by simp)
    obtain ⟨d,hd⟩ := ih (fun j hj => h j (by simp [hj]))
    refine ⟨b+d,?_⟩
    change f i+sumR li f=a*(b+d)
    rw [hb,hd]
    grind

theorem frobenius_add_witness (a b : A) (p : Nat) (hp : Prime p) :
    ∃ d : A, (a+b)^p-a^p-b^p=(↑(p:Int):A)*d := by
  have hpp : 0<p := by have := hp.1; omega
  have hn : p=(p-1)+1 := by omega
  have hRange : List.range p=0::(List.range (p-1)).map Nat.succ := by
    conv => lhs; rw [hn,List.range_succ_eq_map]
  rw [generalized_binomial,List.range_succ,sumR_append]
  have hleft : sumR (List.range p) (fun j => binTerm p j a b)
      = b^p+sumR ((List.range (p-1)).map Nat.succ) (fun j => binTerm p j a b) := by
    conv => lhs; rw [hRange]
    change binTerm p 0 a b+sumR ((List.range (p-1)).map Nat.succ)
      (fun j => binTerm p j a b)=_
    have ht : binTerm p 0 a b=b^p := by
      simp only [binTerm,binomial_zero,Semiring.pow_zero,Nat.sub_zero]
      grind
    rw [ht]
  have hright : sumR [p] (fun j => binTerm p j a b)=a^p := by
    change binTerm p p a b+0=a^p
    simp only [binTerm,binomial_top,Nat.sub_self,Semiring.pow_zero]
    grind
  rw [hleft,hright]
  obtain ⟨d,hd⟩ := sumR_multiple ((List.range (p-1)).map Nat.succ) (fun j => binTerm p j a b)
    ((p:Int):A) (by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
      have hkp := List.mem_range.mp hk
      obtain ⟨t,ht⟩ := binomial_mixed_dvd p (k+1) hp (by omega) (by omega)
      refine ⟨(t:A)*a^(k+1)*b^(p-(k+1)),?_⟩
      unfold binTerm
      rw [ht,Ring.intCast_mul]
      grind)
  refine ⟨d,?_⟩
  rw [hd]
  grind

end Generic

structure Series where
  coef : Coeff

namespace Series

@[ext] theorem ext {a b : Series} (h : ∀ j, a.coef j=b.coef j) : a=b := by
  cases a; cases b
  congr
  funext i
  exact h i

def constant (n : Int) : Series := ⟨scale n (monomial 0)⟩
def padd (a b : Series) : Series := ⟨add a.coef b.coef⟩
def pneg (a : Series) : Series := ⟨fun i => -a.coef i⟩
def pmul (a b : Series) : Series := ⟨mul a.coef b.coef⟩
def power (a : Series) : Nat → Series
  | 0 => constant 1
  | n+1 => pmul (power a n) a

theorem constant_has_scale (s : Int) (a : Series) :
    pmul (constant s) a = ⟨scale s a.coef⟩ := by
  apply ext
  intro i
  change mul (scale s (monomial 0)) a.coef i=s*a.coef i
  rw [mul_comm_coeff,mul_monomial]
  simp

theorem constant_add (r s : Int) : constant (r+s)=padd (constant r) (constant s) := by
  apply ext
  intro i
  unfold constant padd add scale
  grind

theorem constant_neg (r : Int) : constant (-r)=pneg (constant r) := by
  apply ext
  intro i
  unfold constant pneg scale
  grind

theorem constant_zero (i : Nat) : (constant 0).coef i=0 := by simp [constant,scale]

theorem constant_one (i : Nat) : (constant 1).coef i=monomial 0 i := by simp [constant,scale]

theorem pmul_comm (a b : Series) : pmul a b=pmul b a := by
  apply ext
  intro i
  exact mul_comm_coeff _ _ _

theorem pmul_one (a : Series) : pmul a (constant 1)=a := by
  rw [pmul_comm,constant_has_scale]
  apply ext
  intro i
  change 1*a.coef i=a.coef i
  omega

theorem pmul_zero (a : Series) : pmul a (constant 0)=constant 0 := by
  rw [pmul_comm,constant_has_scale]
  apply ext
  intro i
  rw [constant_zero]
  change 0*a.coef i=0
  omega

theorem apply_zero (a : Series) : padd a (constant 0)=a := by
  apply ext
  intro i
  change a.coef i+(constant 0).coef i=a.coef i
  rw [constant_zero,Int.add_zero]

instance : CommRing Series where
  add := padd
  mul := pmul
  neg := pneg
  sub a b := padd a (pneg b)
  natCast := ⟨fun n => constant (n:Int)⟩
  ofNat n := ⟨constant (n:Int)⟩
  intCast := ⟨constant⟩
  nsmul := ⟨fun n a => pmul (constant (n:Int)) a⟩
  zsmul := ⟨fun n a => pmul (constant n) a⟩
  npow := ⟨power⟩
  add_zero := apply_zero
  add_comm a b := by
    change padd a b=padd b a
    apply ext
    intro i
    exact Int.add_comm _ _
  add_assoc a b c := by
    change padd (padd a b) c=padd a (padd b c)
    apply ext
    intro i
    exact Int.add_assoc _ _ _
  mul_assoc a b c := by
    change pmul (pmul a b) c=pmul a (pmul b c)
    apply ext
    intro i
    exact mul_assoc_coeff _ _ _ _
  mul_one := pmul_one
  one_mul a := by change pmul (constant 1) a=a; rw [pmul_comm,pmul_one]
  left_distrib a b c := by
    change pmul a (padd b c)=padd (pmul a b) (pmul a c)
    apply ext
    intro i
    exact mul_right_add _ _ _ _
  right_distrib a b c := by
    change pmul (padd a b) c=padd (pmul a c) (pmul b c)
    apply ext
    intro i
    exact mul_left_add _ _ _ _
  zero_mul a := by change pmul (constant 0) a=constant 0; rw [pmul_comm,pmul_zero]
  mul_zero := pmul_zero
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    change constant ((n+1:Nat):Int)=padd (constant (n:Int)) (constant 1)
    rw [Int.natCast_add_one,constant_add]
  neg_add_cancel a := by
    change padd (pneg a) a=constant 0
    apply ext
    intro i
    rw [constant_zero]
    change -a.coef i+a.coef i=0
    omega
  sub_eq_add_neg _ _ := rfl
  neg_zsmul n a := by
    change pmul (constant (-n)) a=pneg (pmul (constant n) a)
    rw [constant_has_scale,constant_has_scale]
    apply ext
    intro i
    change (-n)*a.coef i= -(n*a.coef i)
    exact Int.neg_mul _ _
  intCast_neg n := constant_neg n
  mul_comm := pmul_comm

@[simp] theorem coef_add (a b : Series) (i : Nat) : (a+b).coef i=a.coef i+b.coef i := rfl
@[simp] theorem coef_mul (a b : Series) (i : Nat) : (a*b).coef i=mul a.coef b.coef i := rfl
@[simp] theorem coef_sub (a b : Series) (i : Nat) : (a-b).coef i=a.coef i-b.coef i := by
  change a.coef i+ -b.coef i=a.coef i-b.coef i
  omega

end Series


theorem fermat_int (p : Nat) (hp : Prime p) (x : Int) :
    (p:Int) ∣ x^p-x := by
  have hp' : 0<p := by have := hp.1; omega
  let P (a : Int) := (p:Int)∣a^p-a
  have hs (i : Int) : P (i+1) ↔ P i := by
    have hD : (p:Int) ∣ (i+1)^p-i^p-1 := by
      obtain ⟨d,hd⟩ := frobenius_add_witness i (1:Int) p hp
      refine ⟨d,?_⟩
      change _ = (p:Int)*d at hd
      rwa [Int.one_pow] at hd
    unfold P
    constructor
    · intro h
      have h1 := Int.dvd_sub h hD
      have he : (i+1)^p-(i+1)-((i+1)^p-i^p-1)=i^p-i := by omega
      rwa [he] at h1
    · intro h
      have h1 := Int.dvd_add h hD
      have he : i^p-i+((i+1)^p-i^p-1)=(i+1)^p-(i+1) := by omega
      rwa [he] at h1
  have h0 : P 0 := by
    unfold P
    simp [Int.zero_pow (by omega : p≠0)]
  have fwd (k : Nat) : P (k:Int) := by
    induction k with
    | zero => exact h0
    | succ k ih => rw [Int.natCast_add_one]; exact (hs _).2 ih
  have bwd (k : Nat) : P (-(k:Int)) := by
    induction k with
    | zero => exact h0
    | succ k ih =>
      apply (hs _).1
      rw [show -((k+1:Nat):Int)+1= -(k:Int) by omega]
      exact ih
  change P x
  by_cases hx : 0≤x
  · have he : (x.toNat:Int)=x := by omega
    simpa only [he] using fwd x.toNat
  · have he : -((-x).toNat:Int)=x := by omega
    simpa only [he] using bwd (-x).toNat

namespace Series

def single (j : Nat) : Series := ⟨monomial j⟩

theorem constant_mul (s t : Int) : constant s*constant t=constant (s*t) := by
  change pmul (constant s) (constant t)=_
  rw [constant_has_scale]
  apply ext
  intro i
  change s*(t*monomial 0 i)=s*t*monomial 0 i
  exact (Int.mul_assoc ..).symm

theorem constant_pow (s : Int) (k : Nat) : (constant s)^k=constant (s^k) := by
  induction k with
  | zero => rw [Semiring.pow_zero,Int.pow_zero]; rfl
  | succ k ih => rw [Semiring.pow_succ,ih,constant_mul,Int.pow_succ]

theorem single_mul (a b : Nat) : single a*single b=single (a+b) := by
  apply ext
  intro i
  change mul (monomial a) (monomial b) i=monomial (a+b) i
  have hm : scale 1 (monomial b)=monomial b := by funext i; simp [scale]
  rw [← hm,mul_monomial]
  unfold monomial
  by_cases h : b≤i
  · have eq : i-b=a ↔ i=a+b := by omega
    simp [h,eq]
  · have hi : i≠a+b := by omega
    simp [h,hi]

theorem x_pow (n : Nat) : (single 1)^n=single n := by
  induction n with
  | zero => apply ext; intro i; exact constant_one i
  | succ n ih => rw [Semiring.pow_succ,ih,single_mul]

theorem mul_single_shift (a : Series) (p : Nat) :
    (a*single p).coef=shiftBy p a.coef := by
  funext i
  change mul a.coef (monomial p) i=shiftBy p a.coef i
  have hm : scale 1 (monomial p)=monomial p := by funext i; simp [scale]
  rw [← hm,mul_monomial,shiftBy_apply]
  simp

theorem shift_mul_x (f : Coeff) : (⟨shift f⟩:Series)=(⟨f⟩:Series)*single 1 := by
  apply ext
  intro i
  rw [mul_single_shift]
  rfl

theorem shift_pow (f : Coeff) (p : Nat) :
    (((⟨shift f⟩:Series)^p).coef)=shiftBy p (((⟨f⟩:Series)^p).coef) := by
  rw [shift_mul_x,CommSemiring.mul_pow,x_pow,mul_single_shift]

theorem expand_head (f : Coeff) :
    (⟨f⟩:Series)=constant (f 0)+(⟨shift (tail f)⟩:Series) := by
  apply ext
  intro i
  cases i with
  | zero => change f 0=f 0*1+0; omega
  | succ i => change f (i+1)=f 0*(if i+1=0 then 1 else 0)+f (i+1); simp

end Series

def CoeffCongr (p : Nat) (f g : Coeff) : Prop :=
  ∀ j, (p:Int) ∣ f j-g j

theorem congr_trans (p : Nat) {f g h : Coeff}
    (hf : CoeffCongr p f g) (hg : CoeffCongr p g h) : CoeffCongr p f h := by
  intro j
  have hh := Int.dvd_add (hf j) (hg j)
  have he : f j-g j+(g j-h j)=f j-h j := by omega
  rwa [he] at hh

theorem congr_add (p : Nat) {f g u v : Coeff}
    (hf : CoeffCongr p f g) (hu : CoeffCongr p u v) :
    CoeffCongr p (add f u) (add g v) := by
  intro j
  have h := Int.dvd_add (hf j) (hu j)
  have he : f j-g j+(u j-v j)=add f u j-add g v j := by unfold add; omega
  rwa [he] at h

theorem congr_shiftBy (p k : Nat) {f g : Coeff} (h : CoeffCongr p f g) :
    CoeffCongr p (shiftBy k f) (shiftBy k g) := by
  intro i
  rw [shiftBy_apply,shiftBy_apply]
  by_cases hi : k≤i
  · exact (by simpa [hi] using h (i-k))
  · simp [hi]

theorem congr_constant_fermat (p : Nat) (hp : Prime p) (a : Int) :
    CoeffCongr p (Series.constant (a^p)).coef (Series.constant a).coef := by
  intro i
  have hf := fermat_int p hp a
  change (p:Int)∣a^p*monomial 0 i-a*monomial 0 i
  rw [← Int.sub_mul]
  exact Int.dvd_trans hf (Int.dvd_mul_right _ _)

/-- All integer coefficients of F(X)^p − F(X^p) are divisible by p. -/
theorem polynomial_frobenius (p : Nat) (hp : Prime p) (B : Nat)
    (f : Coeff) (hB : Upper f B) :
    CoeffCongr p (((⟨f⟩:Series)^p).coef) (substitutePower p f) := by
  have hp' : 0<p := by have := hp.1; omega
  induction B generalizing f with
  | zero =>
    have hZ : f=(fun _ => 0) := funext fun j => hB j (Nat.zero_le _)
    subst f
    have h0 : (⟨fun _ => 0⟩:Series)=0 := by
      apply Series.ext
      intro i
      exact (Series.constant_zero i).symm
    have hpow : (0:Series)^p=0 := by
      obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
      rw [hq,Semiring.pow_succ,Semiring.mul_zero]
    rw [h0,hpow]
    intro i
    change (p:Int) ∣ (Series.constant 0).coef i-substitutePower p (fun _ => 0) i
    rw [Series.constant_zero]
    simp [substitutePower]
  | succ B ih =>
    let a := Series.constant (f 0)
    let b : Series := ⟨shift (tail f)⟩
    have hf : (⟨f⟩:Series)=a+b := Series.expand_head f
    have h1 : CoeffCongr p ((a+b)^p).coef (add (a^p).coef (b^p).coef) := by
      obtain ⟨d,hd⟩ := frobenius_add_witness a b p hp
      have hdk : ((p:Int):Series)*d = ⟨scale (p:Int) d.coef⟩ :=
        Series.constant_has_scale (p:Int) d
      rw [hdk] at hd
      intro i
      have hi := congrArg (fun (s:Series) => s.coef i) hd
      simp only [Series.coef_sub] at hi
      refine ⟨d.coef i,?_⟩
      change _ = (p:Int)*d.coef i at hi
      unfold add
      omega
    have h2 : CoeffCongr p (a^p).coef a.coef := by
      unfold a
      rw [Series.constant_pow]
      exact congr_constant_fermat p hp _
    have h3 : CoeffCongr p (b^p).coef (shiftBy p (substitutePower p (tail f))) := by
      unfold b
      rw [Series.shift_pow]
      exact congr_shiftBy p p (ih _ (upper_tail f B hB))
    rw [hf,substitute_head p hp' f]
    exact congr_trans p h1 (congr_add p h2 h3)


theorem congr_mul (p : Nat) {f g u v : Coeff}
    (hf : CoeffCongr p f g) (hu : CoeffCongr p u v) :
    CoeffCongr p (mul f u) (mul g v) := by
  intro n
  have hm (i : Nat) : (p:Int)∣f i*u (n-i)-g i*v (n-i) := by
    have a := Int.dvd_trans (hf i) (Int.dvd_mul_right _ (u (n-i)))
    have b := Int.dvd_trans (hu (n-i)) (Int.dvd_mul_left (g i) _)
    have h := Int.dvd_add a b
    have eq : (f i-g i)*u (n-i)+g i*(u (n-i)-v (n-i))=
      f i*u (n-i)-g i*v (n-i) := by grind
    rwa [eq] at h
  have h := accum_dvd (p:Int) (List.range (n+1))
    (fun i => f i*u (n-i)-g i*v (n-i)) (fun i _ => hm i)
  have eq : accum (List.range (n+1)) (fun i => f i*u (n-i)-g i*v (n-i))=
    mul f u n-mul g v n := by
    have e (i : Nat) : f i*u (n-i)-g i*v (n-i)=
      f i*u (n-i)+(-1:Int)*(g i*v (n-i)) := by omega
    unfold mul
    rw [accum_congr _ _ _ (fun i _ => e i),accum_add,accum_scale]
    omega
  rwa [eq] at h

theorem congr_sub (p : Nat) {f g u v : Coeff}
    (hf : CoeffCongr p f g) (hu : CoeffCongr p u v) :
    CoeffCongr p (sub f u) (sub g v) := by
  intro i
  have h := Int.dvd_sub (hf i) (hu i)
  have e : f i-g i-(u i-v i)=sub f u i-sub g v i := by unfold sub; omega
  rwa [e] at h

namespace Series

def Finite (a : Series) : Prop := ∃ B : Nat, Upper a.coef B

theorem finite_one : Finite (1:Series) :=
  ⟨1, fun i hi => by change (constant 1).coef i=0; rw [constant_one]; exact upper_monomial 0 i hi⟩

theorem finite_add {a b : Series} (ha : Finite a) (hb : Finite b) : Finite (a+b) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  exact ⟨max A B, fun i hi => by rw [coef_add,hA i (by omega),hB i (by omega)]; omega⟩

theorem finite_sub {a b : Series} (ha : Finite a) (hb : Finite b) : Finite (a-b) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  exact ⟨max A B, fun i hi => by rw [coef_sub,hA i (by omega),hB i (by omega)]; omega⟩

theorem finite_mul {a b : Series} (ha : Finite a) (hb : Finite b) : Finite (a*b) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  exact ⟨A+B,upper_mul _ _ _ _ hA hB⟩

theorem finite_pow {a : Series} (ha : Finite a) (n : Nat) : Finite (a^n) := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact finite_one
  | succ n ih => rw [Semiring.pow_succ]; exact finite_mul ih ha

def geom (a : Series) : Nat → Series
  | 0 => 0
  | n+1 => 1+a*geom a n

theorem geom_factor (a : Series) (n : Nat) : a^n-1=(a-1)*geom a n := by
  induction n with
  | zero => simp only [Semiring.pow_zero,geom]; grind
  | succ n ih =>
    rw [Semiring.pow_succ]
    change a^n*a-1=(a-1)*(1+a*geom a n)
    calc
      _ = a*(a^n-1)+(a-1) := by grind
      _ = _ := by rw [ih]; grind

theorem finite_geom {a : Series} (ha : Finite a) (n : Nat) : Finite (geom a n) := by
  induction n with
  | zero =>
    have he : geom a 0=1-1 := by change 0=1-1; grind
    rw [he]
    exact finite_sub finite_one finite_one
  | succ n ih => exact finite_add finite_one (finite_mul ha ih)

def Modp (p : Nat) (a b : Series) : Prop := CoeffCongr p a.coef b.coef

theorem mod_refl (p : Nat) (a : Series) : Modp p a a := by
  intro i
  exact ⟨0,by omega⟩

theorem mod_symm {p : Nat} {a b : Series} (h : Modp p a b) : Modp p b a := by
  intro i
  obtain ⟨k,hk⟩ := h i
  exact ⟨-k,by rw [Int.mul_neg]; omega⟩

theorem mod_trans {p : Nat} {a b c : Series} (ha : Modp p a b) (hb : Modp p b c) :
    Modp p a c := congr_trans p ha hb

theorem mod_mul {p : Nat} {a b c d : Series} (ha : Modp p a b) (hb : Modp p c d) :
    Modp p (a*c) (b*d) := congr_mul p ha hb

theorem mod_sub {p : Nat} {a b c d : Series} (ha : Modp p a b) (hb : Modp p c d) :
    Modp p (a-c) (b-d) := congr_sub p ha hb

end Series

open Series

theorem modular_inverse_obstruction (p : Nat) (hp : Prime p)
    (F G U V Q : Series) (d : Nat) (hd : 0<d)
    (hmonic : F.coef d=1) (hF : Upper F.coef (d+1))
    (hG : Finite G) (hU : Finite U) (hV : Finite V) (hQ : Finite Q)
    (hInv : Modp p (U*G) (1+F*V)) (hDiv : Modp p (G^p) (F*Q)) : False := by
  let H := U*G
  let S := geom H p
  have h0 : Modp p (H-1) (F*V) := by
    have h := mod_sub hInv (mod_refl p 1)
    have e : (1+F*V)-1=F*V := by grind
    rw [e] at h
    exact h
  have h1 : Modp p (H^p-1) (F*(V*S)) := by
    rw [geom_factor]
    have h := mod_mul h0 (mod_refl p S)
    rw [show (F*V)*S=F*(V*S) by grind] at h
    exact h
  have h2 : Modp p (H^p) (F*(U^p*Q)) := by
    unfold H
    rw [CommSemiring.mul_pow]
    have h := mod_mul (mod_refl p (U^p)) hDiv
    rw [show U^p*(F*Q)=F*(U^p*Q) by grind] at h
    exact h
  have h3 := mod_sub h2 h1
  rw [show H^p-(H^p-1)=1 by grind,
    show F*(U^p*Q)-F*(V*S)=F*(U^p*Q-V*S) by grind] at h3
  have hs : Finite S := finite_geom (finite_mul hU hG) p
  obtain ⟨B,hB⟩ := finite_sub (finite_mul (finite_pow hU p) hQ) (finite_mul hV hs)
  have hp' : (1:Int)<p := by have := hp.1; omega
  apply monic_not_divides_one_mod (p:Int) hp' F.coef (U^p*Q-V*S).coef d B hd hmonic hF hB
  intro i
  have hh := mod_symm h3 i
  change (p:Int)∣mul F.coef (U^p*Q-V*S).coef i-(constant 1).coef i at hh
  rwa [constant_one] at hh


theorem inverse_is_modular (p N : Nat) (f g : Coeff) (s t : Int)
    (hfac : ∀ n, mul f g n=sub (monomial N) (monomial 0) n)
    (hst : s*(N:Int)=1+t*(p:Int)) :
    Modp p ((⟨scale s (euler f)⟩:Series)*(⟨g⟩:Series))
      (1+(⟨f⟩:Series)*(⟨sub g (scale s (euler g))⟩:Series)) := by
  intro n
  have hh := integer_inverse_identity f g N s t (p:Int) hfac hst n
  change (p:Int) ∣ mul (scale s (euler f)) g n -
    ((Series.constant 1).coef n+mul f (sub g (scale s (euler g))) n)
  rw [Series.constant_one,hh]
  refine ⟨t*monomial N n,?_⟩
  grind

theorem upper_euler (f : Coeff) (n : Nat) (hf : Upper f n) : Upper (euler f) n := by
  intro j hj
  simp [euler,hf j hj]

section Transfer
variable {A : Type} [CommRing A]

theorem pow_swap (x : A) (k p : Nat) : (x^k)^p=(x^p)^k := by
  induction k with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero,Semiring.one_pow]
  | succ k ih =>
    conv => lhs; rw [Semiring.pow_succ,CommSemiring.mul_pow,ih]
    rw [Semiring.pow_succ]

theorem pow_power (x : A) (k p : Nat) : (x^k)^p=x^(k*p) := by
  induction p with
  | zero => rw [Semiring.pow_zero,Nat.mul_zero,Semiring.pow_zero]
  | succ p ih => rw [Semiring.pow_succ,ih,Nat.mul_succ,Semiring.pow_add]

theorem zeroAt_bound (x : A) (f : Coeff) (B : Nat) (hB : Upper f B)
    (hz : ZeroAt x f) : horner x f B=0 := by
  obtain ⟨C,hC,h0⟩ := hz
  have h1 := horner_pad x f B (max B C) hB (Nat.le_max_left _ _)
  have h2 := horner_pad x f C (max B C) hC (Nat.le_max_right _ _)
  exact h1.symm.trans (h2.trans h0)

theorem zeroAt_factor (x : A) (N : Nat) (hx : x^N=1)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f g : Coeff) (B C : Nat) (hf : Upper f B) (hg : Upper g C)
    (hfac : ∀ n, mul f g n=sub (monomial N) (monomial 0) n) :
    ZeroAt x f ∨ ZeroAt x g := by
  have he : mul f g=sub (monomial N) (monomial 0) := funext hfac
  have hz : ZeroAt x (mul f g) := he ▸ root_zero_test x N hx
  have h := zeroAt_bound x _ (B+C) (upper_mul _ _ _ _ hf hg) hz
  rw [horner_mul x f g B C hf hg] at h
  rcases dom _ _ h with h | h
  · exact Or.inl ⟨B,hf,h⟩
  · exact Or.inr ⟨C,hg,h⟩

theorem prime_minimal_root_transfer (x : A) (N p d C : Nat)
    (hx : x^N=1) (hp : Prime p) (hpn : ¬ p∣N)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f g : Coeff) (hd : 0<d) (hm : f d=1) (hf : Upper f (d+1)) (hg : Upper g C)
    (hfac : ∀ n, mul f g n=sub (monomial N) (monomial 0) n)
    (least : ∀ B H, Upper H B → ZeroAt x H → ∃ q, Upper q B ∧ ∀ n, H n=mul f q n) :
    ZeroAt (x^p) f := by
  classical
  apply Classical.byContradiction
  intro hn
  have hy : (x^p)^N=1 := by rw [pow_swap,hx,Semiring.one_pow]
  have hzg := (zeroAt_factor (x^p) N hy dom f g (d+1) C hf hg hfac).resolve_left hn
  have hpp : 0<p := by have := hp.1; omega
  have hz := zero_substitute_power x p hpp g hzg
  obtain ⟨q,hq,hdiv⟩ := least (p*C) (substitutePower p g) (upper_substitute p C hpp g hg) hz
  obtain ⟨s,t,hst⟩ := prime_inverse_scalars p N hp hpn
  let F : Series := ⟨f⟩
  let G : Series := ⟨g⟩
  let U : Series := ⟨scale s (euler f)⟩
  let V : Series := ⟨sub g (scale s (euler g))⟩
  let Q : Series := ⟨q⟩
  have hD : Modp p (G^p) (F*Q) := by
    intro n
    have hh := polynomial_frobenius p hp C g hg n
    rw [hdiv n] at hh
    exact hh
  have hI : Modp p (U*G) (1+F*V) := inverse_is_modular p N f g s t hfac hst
  have hUf := upper_scale (euler f) (d+1) (upper_euler f (d+1) hf) s
  have hVf := upper_sub g (scale s (euler g)) C C hg
    (upper_scale (euler g) C (upper_euler g C hg) s)
  exact modular_inverse_obstruction p hp F G U V Q d hd hm hf
    ⟨C,hg⟩ ⟨d+1,hUf⟩ ⟨max C C,hVf⟩ ⟨p*C,hq⟩ hI hD

theorem prime_root_transfer (x : A) (N p : Nat) (hN : 0<N)
    (hx : x^N=1) (hp : Prime p) (hpn : ¬ p∣N)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (H : Coeff) (hz : ZeroAt x H) :
    ZeroAt (x^p) H := by
  obtain ⟨d,f,g,hd,hm,hf,_,hdN,_,hg,hfac,least⟩ :=
    root_monic_annihilator x N hN hx hInt dom
  have hfz := prime_minimal_root_transfer x N p d (N-d+1) hx hp hpn dom
    f g hd hm hf hg hfac least
  obtain ⟨B,hB,hH⟩ := hz
  obtain ⟨q,hq,he⟩ := least B H hB ⟨B,hB,hH⟩
  have hprod : H=mul f q := funext he
  rw [hprod]
  exact (horner_zeroTest (x^p) hInt dom).mulClosed f q B hfz hq

/-- The forward primitive conjugacy implication, for arbitrary bounded
integer coefficients and any characteristic-zero coefficient domain. -/
theorem coprime_root_transfer (x : A) (N : Nat) (hN : 0<N) (hx : x^N=1)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (a : Nat) (ha : 0<a) (hco : Nat.Coprime a N)
    (H : Coeff) (hz : ZeroAt x H) : ZeroAt (x^a) H := by
  let P (k : Nat) := ZeroAt (x^k) H
  have h1 : P 1 := by unfold P; rw [Semiring.pow_one]; exact hz
  have hstep (k p : Nat) (hk : P k) (hp : Prime p) (hpn : ¬p∣N) : P (k*p) := by
    have hh : (x^k)^N=1 := by rw [pow_swap,hx,Semiring.one_pow]
    have he := prime_root_transfer (x^k) N p hN hh hp hpn hInt dom H hk
    rw [pow_power] at he
    exact he
  exact prime_iteration P N h1 hstep a ha hco


theorem nat_coprime_inverse (a N : Nat) (ha : 0<a) (hN : 1<N)
    (hco : Nat.Coprime a N) :
    ∃ b k : Nat, 0<b ∧ Nat.Coprime b N ∧ a*b=1+N*k := by
  obtain ⟨u,v,huv⟩ := bezout a N
  have hcop : Nat.gcd a N=1 := hco
  rw [hcop] at huv
  let b := (u % (N:Int)).toNat
  have hN' : (0:Int)<N := by omega
  have hnz : (N:Int)≠0 := by omega
  have hm0 := Int.emod_nonneg u hnz
  have hcast : (b:Int)=u%(N:Int) := by dsimp [b]; omega
  have hEq := Int.emod_add_mul_ediv u (N:Int)
  rw [← hcast] at hEq
  let j := -(u/(N:Int)*(a:Int)+v)
  have he : (a:Int)*(b:Int)=1+(N:Int)*j := by dsimp [j]; grind
  have hb : 0<b := by
    by_cases h : b=0
    · have hh' := he
      rw [h] at hh'
      have eq : (N:Int)*j = -1 := by simp at hh'; omega
      have hD : (N:Int)∣(-1:Int) := ⟨j,eq.symm⟩
      have hn : N∣1 := by
        have hd : (N:Int)∣(1:Int) := by simpa using Int.dvd_neg.mpr hD
        exact Int.natCast_dvd_natCast.mp hd
      have := Nat.eq_one_of_dvd_one hn
      omega
    · omega
  have hgc : Nat.Coprime b N := by
    let d := Nat.gcd b N
    have hdb : (d:Int)∣(b:Int) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left b N)
    have hdN : (d:Int)∣(N:Int) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right b N)
    have hl := Int.dvd_trans hdb (Int.dvd_mul_left (a:Int) (b:Int))
    have hr := Int.dvd_trans hdN (Int.dvd_mul_right (N:Int) j)
    have hh' := Int.dvd_sub hl hr
    have e : (a:Int)*(b:Int)-(N:Int)*j=(1:Int) := by omega
    rw [e] at hh'
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hh')
  have hj : 0≤j := by
    by_cases hn : 0≤j
    · exact hn
    · have hn' : j≤ -1 := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hn' (by omega : (0:Int)≤N)
      have hab : (0:Int) < (a:Int)*(b:Int) :=
        Int.mul_pos (by omega) (by omega)
      omega
  refine ⟨b,j.toNat,hb,hgc,?_⟩
  have ht : (j.toNat:Int)=j := by omega
  have he' : (a:Int)*(b:Int)=1+(N:Int)*(j.toNat:Int) := by rw [ht]; exact he
  exact_mod_cast he'

theorem coprime_root_iff (x : A) (N : Nat) (hN : 1<N) (hx : x^N=1)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (a : Nat) (ha : 0<a) (hco : Nat.Coprime a N) (H : Coeff) :
    ZeroAt x H ↔ ZeroAt (x^a) H := by
  constructor
  · exact coprime_root_transfer x N (by omega) hx hInt dom a ha hco H
  · intro hz
    obtain ⟨b,k,hb,hco',hab⟩ := nat_coprime_inverse a N ha hN hco
    have hyp : (x^a)^N=1 := by rw [pow_swap,hx,Semiring.one_pow]
    have h := coprime_root_transfer (x^a) N (by omega) hyp hInt dom b hb hco' H hz
    rw [pow_power,hab,Semiring.pow_add,← pow_power,hx,Semiring.one_pow,
      Semiring.pow_one,Semiring.mul_one] at h
    exact h

end Transfer

end A401089.PolynomialFrobenius
