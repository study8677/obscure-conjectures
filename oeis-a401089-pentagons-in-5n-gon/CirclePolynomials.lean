import RationalCauchy
import OrderedCircle

namespace A401089.CirclePolynomials

open Lean.Grind Std
open A401089.RationalCauchy
open OrderedRing

theorem const_mul (x y : Rat) : const (x*y) = const x*const y := by
  apply classOf_eq_of_pointwise
  intro n
  rfl

theorem horner_const (x : Rat) (p : List Rat) :
    Horner (const x) (p.map const) = const (Horner x p) := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,Horner,ih]
    rw [const_add,const_mul]
    rfl

theorem lift_positive (r : Rat) (hr : 0 < r) : 0 < const r :=
  (positive_iff_zero_lt _).mp ((positive_const_iff _).mpr hr)

/-- A positive linear coefficient dominates the higher terms near zero.
The witness is chosen rational inside an arbitrary positive real interval. -/
theorem positive_linear_near_zero (c : Rat) (p : List Rat) (hc : 0<c) (z : Completion)
    (hz : 0<z) :
    ∃ t : Completion, 0<t ∧ t<z ∧ 0<Horner t ((0::c::p).map const) := by
  revert hz
  refine Quotient.inductionOn z (fun z hz => ?_)
  obtain ⟨G,hG,A,hA⟩ := (const_lt_class_iff 0 z).mp hz
  let B := hornerRad 1 p
  have hB : 0 ≤ B := hornerRad_nonnegative _ (by grind) _
  obtain ⟨r,hr,hr'⟩ := shrink (c/2) B (by grind) hB
  let t := min r (min 1 (G/2))
  have ht : 0 < t := by dsimp [t]; grind
  have ht1 : t ≤ 1 := by dsimp [t]; grind
  have htG : t ≤ G/2 := by dsimp [t]; grind
  have htr : t ≤ r := by dsimp [t]; grind
  have hsmall : B*t ≤ c/2 := le_trans (mul_le_mul_of_nonneg_left htr hB) hr'
  have hzt : const t < classOf z := by
    apply (const_lt_class_iff _ _).mpr
    refine ⟨G/2,by grind,A,fun n hn => ?_⟩
    have ha : G ≤ z.seq n - 0 := hA n hn
    change G/2 ≤ z.seq n-t
    grind
  have hp := (hornerRad_bounds 1 t (by grind) (by unfold Bound; grind) p).1
  change -B ≤ Horner t p at hp
  have hlo := mul_le_mul_of_nonneg_left hp (show 0 ≤ t by grind)
  have hpos : 0 < c+t*Horner t p := by grind
  have h : 0 < Horner t (0::c::p) := by
    have hprod := mul_pos ht hpos
    simp only [Horner]
    grind
  refine ⟨const t,lift_positive _ ht,hzt,?_⟩
  rw [horner_const]
  exact lift_positive _ h


def addCoeffs : List Rat → List Rat → List Rat
  | [], bs => bs
  | as, [] => as
  | a::as, b::bs => (a+b)::addCoeffs as bs

theorem horner_addCoeffs (x : Completion) (p q : List Rat) :
    Horner x ((addCoeffs p q).map const) = Horner x (p.map const)+Horner x (q.map const) := by
  induction p generalizing q with
  | nil => change _ = 0 + _; simp only [addCoeffs]; grind
  | cons a as ih =>
    cases q with
    | nil => change _ = _ + 0; simp only [addCoeffs]; grind
    | cons b bs =>
      simp only [addCoeffs,List.map_cons,Horner,const_add,ih]
      change (const a+const b)+x*(Horner x (as.map const)+Horner x (bs.map const)) = _
      grind

theorem horner_scaleCoeffs (x : Completion) (r : Rat) (p : List Rat) :
    Horner x ((p.map (fun c => r*c)).map const) = const r*Horner x (p.map const) := by
  induction p with
  | nil => simp only [List.map_nil,Horner]; grind
  | cons c cs ih =>
    simp only [List.map_cons,Horner,const_mul,ih]
    grind

structure Coeffs where
  c : Rat
  l : Rat
  tail : List Rat

def Coeffs.list (a : Coeffs) : List Rat := a.c::a.l::a.tail

def eval (x : Completion) (a : Coeffs) := Horner x (a.list.map const)

def cadd (a b : Coeffs) : Coeffs :=
  ⟨a.c+b.c,a.l+b.l,addCoeffs a.tail b.tail⟩

def cscale (r : Rat) (a : Coeffs) : Coeffs :=
  ⟨r*a.c,r*a.l,a.tail.map (fun c => r*c)⟩

def cshift (a : Coeffs) : Coeffs := ⟨0,a.c,a.l::a.tail⟩

theorem eval_cadd (x : Completion) (a b : Coeffs) : eval x (cadd a b) = eval x a+eval x b := by
  change Horner x ((addCoeffs a.list b.list).map const) = _
  exact horner_addCoeffs x a.list b.list

theorem eval_cscale (x : Completion) (r : Rat) (a : Coeffs) :
    eval x (cscale r a) = const r*eval x a := by
  change Horner x ((a.list.map (fun c => r*c)).map const) = _
  exact horner_scaleCoeffs x r a.list

theorem eval_cshift (x : Completion) (a : Coeffs) : eval x (cshift a) = x*eval x a := by
  change 0+x*eval x a = _
  grind

def polyStep (p : Coeffs × Coeffs) : Coeffs × Coeffs :=
  (cadd (cadd p.1 (cscale (-1) (cshift (cshift p.1)))) (cscale (-2) (cshift p.2)),
   cadd (cadd p.2 (cscale (-1) (cshift (cshift p.2)))) (cscale 2 (cshift p.1)))

def circlePowers : Nat → Coeffs × Coeffs
  | 0 => (⟨1,0,[]⟩,⟨0,0,[]⟩)
  | k+1 => polyStep (circlePowers k)

theorem circle_constant_linear (k : Nat) :
    (circlePowers k).1.c=1 ∧ (circlePowers k).2.c=0 ∧ (circlePowers k).2.l=2*(k:Rat) := by
  induction k with
  | zero => simp only [circlePowers]; grind
  | succ k ih =>
    have hk : ((k+1 : Nat):Rat) = (k:Rat)+1 := Semiring.ofNat_succ (α := Rat) k
    simp only [circlePowers,polyStep,cadd,cscale,cshift,hk]
    grind

def unscaled (t : Completion) : Completion × Completion :=
  (1-t*t,2*t)

theorem circle_polynomial_eval (t : Completion) (k : Nat) :
    (eval t (circlePowers k).1,eval t (circlePowers k).2) =
    A401089.OrderedCircle.cpow (unscaled t) k := by
  induction k with
  | zero =>
    apply Prod.ext
    · change (1:Completion) + t*(0+t*0) = 1; grind
    · change (0:Completion) + t*(0+t*0) = 0; grind
  | succ k ih =>
    change (_,_) = A401089.OrderedCircle.cmul (A401089.OrderedCircle.cpow (unscaled t) k) (unscaled t)
    rw [← ih]
    have hneg : const (-1:Rat) = (-1:Completion) := by rw [const_neg]; rfl
    have hneg2 : const (-2:Rat) = (-2:Completion) := by rw [const_neg]; rfl
    have htwo : const (2:Rat) = (2:Completion) := rfl
    apply Prod.ext <;>
      simp only [circlePowers,polyStep,eval_cadd,eval_cscale,eval_cshift,hneg,hneg2,htwo,
        A401089.OrderedCircle.cmul,unscaled] <;> grind

theorem im_power_positive_near (k : Nat) (hk : 0<k) (z : Completion) (hz : 0<z) :
    ∃ t : Completion, 0<t ∧ t<z ∧ 0<eval t (circlePowers k).2 := by
  have hv := circle_constant_linear k
  have kn : (0:Rat)<(k:Rat) := Rat.natCast_lt_natCast.mpr hk
  have hp : (0:Rat)<2*(k:Rat) := by grind
  obtain ⟨t,ht,htz,hp'⟩ := positive_linear_near_zero _ (circlePowers k).2.tail hp z hz
  refine ⟨t,ht,htz,?_⟩
  unfold eval Coeffs.list
  rw [hv.2.1,hv.2.2]
  exact hp'


open A401089.OrderedCircle
open Lean.Grind.Field.IsOrdered

def scalePair (r : Completion) (a : Completion × Completion) : Completion × Completion :=
  (a.1*r,a.2*r)

theorem cmul_scale (r s : Completion) (a b : Completion × Completion) :
    cmul (scalePair r a) (scalePair s b) = scalePair (r*s) (cmul a b) := by
  apply Prod.ext <;> simp only [cmul,scalePair] <;> grind

theorem scale_power (r : Completion) (a : Completion × Completion) (k : Nat) :
    cpow (scalePair r a) k = scalePair (r^k) (cpow a k) := by
  induction k with
  | zero =>
    rw [Semiring.pow_zero]
    apply Prod.ext <;> simp only [cpow,scalePair] <;> grind
  | succ k ih => rw [cpow,cpow,ih,cmul_scale,Semiring.pow_succ]

theorem pow_pos_completion {r : Completion} (h : 0 < r) (k : Nat) : 0<r^k := by
  induction k with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
  | succ k ih => rw [Semiring.pow_succ]; exact mul_pos ih h

theorem scaled_im (t : Completion) (k : Nat) :
    (cpow (rationalParam t) k).2 =
      eval t (circlePowers k).2*((1+t*t)⁻¹)^k := by
  have ht : rationalParam t = scalePair ((1+t*t)⁻¹) (unscaled t) := rfl
  rw [ht,scale_power, ← circle_polynomial_eval]
  rfl

theorem im_pos_iff (t : Completion) (k : Nat) :
    0 < (cpow (rationalParam t) k).2 ↔ 0 < eval t (circlePowers k).2 := by
  rw [scaled_im]
  have h := pow_pos_completion (inv_pos_iff.mpr (param_denom t)) k
  constructor
  · intro hp
    by_cases hn : 0 < eval t (circlePowers k).2
    · exact hn
    · have hn' : eval t (circlePowers k).2 ≤ 0 := by grind
      have ht := mul_nonpos_of_nonpos_of_nonneg hn' (by grind : 0 ≤ ((1+t*t)⁻¹)^k)
      grind
  · intro hp
    exact mul_pos hp h

theorem im_zero_iff (t : Completion) (k : Nat) :
    (cpow (rationalParam t) k).2 = 0 ↔ eval t (circlePowers k).2 = 0 := by
  rw [scaled_im]
  have h := pow_pos_completion (inv_pos_iff.mpr (param_denom t)) k
  grind

theorem im_neg_iff (t : Completion) (k : Nat) :
    (cpow (rationalParam t) k).2 < 0 ↔ eval t (circlePowers k).2 < 0 := by
  rw [scaled_im]
  have h := pow_pos_completion (inv_pos_iff.mpr (param_denom t)) k
  constructor
  · intro hp
    by_cases hn : eval t (circlePowers k).2 < 0
    · exact hn
    · have hn' : 0 ≤ eval t (circlePowers k).2 := by grind
      have ht := mul_nonneg hn' (by grind : 0 ≤ ((1+t*t)⁻¹)^k)
      grind
  · intro hp
    exact mul_neg_of_neg_of_pos hp h

theorem poly_ne_zero (k : Nat) (hk : 0<k) :
    ∃ w : Completion, eval w (circlePowers k).2 ≠ 0 := by
  obtain ⟨w,_,_,h⟩ := im_power_positive_near k hk 1 OrderedRing.zero_lt_one
  exact ⟨w,by grind⟩

theorem base_param_at_one : rationalParam (1:Completion) = (0,1) := by
  have hh : ((2:Completion) * (2:Completion)⁻¹) = 1 :=
    Field.mul_inv_cancel (by grind)
  apply Prod.ext
  · change ((1:Completion)-1*1)*(1+1*1)⁻¹=0
    grind
  · change (2:Completion)*1*(1+1*1)⁻¹=1
    have he : (1:Completion)+1*1=2 := by grind
    rw [he]
    grind

theorem cpow_one (a : Completion × Completion) : cpow a 1 = a := one_cmul a

theorem early_second (t : Completion) (h : 0<t) (h1 : t<1) :
    0 < (cpow (rationalParam t) 2).2 := by
  have ht1 := mul_lt_mul_of_pos_left h1 h
  have hreal : 0 < (rationalParam t).1 := by
    apply mul_pos _ (inv_pos_iff.mpr (param_denom t))
    grind
  have him := param_positive t h
  have hprod := mul_pos hreal him
  change 0 < (cmul (cpow (rationalParam t) 1) (rationalParam t)).2
  rw [cpow_one]
  unfold cmul
  grind

theorem circle_half_turn (k : Nat) (hk : 2≤k) :
    ∃ t : Completion, 0<t ∧ cpow (rationalParam t) k = (-1,0) ∧
      (∀ j : Nat, 0<j → j<k → 0<(cpow (rationalParam t) j).2) ∧
      ∀ x : Completion, 0<x → x<t →
        ∀ j : Nat, 0<j → j≤k → 0<(cpow (rationalParam x) j).2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases htwo : k+1=2
    · rw [htwo]
      refine ⟨1,OrderedRing.zero_lt_one,?_,?_,?_⟩
      · rw [base_param_at_one]
        change cmul (cpow ((0,1) : Completion × Completion) 1) (0,1) = (-1,0)
        rw [cpow_one]
        apply Prod.ext <;> simp only [cmul] <;> grind
      · intro j hj hj2
        have h : j=1 := by omega
        rw [h,cpow_one]
        exact param_positive 1 OrderedRing.zero_lt_one
      · intro x hx hxt j hj hj2
        by_cases h : j=1
        · rw [h,cpow_one]
          exact param_positive x hx
        · have h' : j=2 := by omega
          rw [h']
          exact early_second x hx hxt
    · have hk' : 2≤k := by omega
      obtain ⟨t,ht,hhalf,_,hearly⟩ := ih hk'
      have hneg := (im_neg_iff t (k+1)).mp
        (next_power_negative _ _ hhalf (param_positive t ht))
      obtain ⟨u,hu,hut,hup⟩ := im_power_positive_near (k+1) (by omega) t ht
      obtain ⟨y,huy,hyt,hy0⟩ := polynomial_ivp_descending
        (circlePowers (k+1)).2.list u t hut hup hneg
      have hy : 0<y := complete_lt_trans hu huy
      obtain ⟨w,hw,hw0,hfirst⟩ := least_positive_root
        ((circlePowers (k+1)).2.list.map const)
        (poly_ne_zero _ (by omega)) ⟨y,hy,hy0⟩
      have hwy := hfirst y hy hy0
      have hwt : w<t := Preorder.lt_of_le_of_lt hwy hyt
      have hwk := hearly w hw hwt k (by omega) (by omega)
      refine ⟨w,hw,param_first_real_power w k hw ((im_zero_iff w (k+1)).mpr hw0) hwk,?_,?_⟩
      · intro j hj hjk
        exact hearly w hw hwt j hj (by omega)
      · intro x hx hxw j hj hjk
        by_cases h : j=k+1
        · rw [h]
          apply (im_pos_iff x (k+1)).mpr
          exact positive_before_first_zero ((circlePowers (k+1)).2.list) w hfirst
            (im_power_positive_near (k+1) (by omega)) x hx hxw
        · exact hearly x hx (complete_lt_trans hxw hwt) j hj (by omega)


def phaseFrom (p : Completion × Completion) (n : Nat) (j : Int) :
    Completion × Completion := cpow p ((j%(2*(n:Int))).toNat)

theorem phaseFrom_add (p : Completion × Completion) (n : Nat) (hn : 0<n)
    (hPeriod : cpow p (2*n)=(1,0)) (a b : Int) :
    phaseFrom p n (a+b)=cmul (phaseFrom p n a) (phaseFrom p n b) := by
  let M : Int := 2*(n:Int)
  have hM : 0<M := by dsimp [M]; omega
  have hm : M≠0 := by omega
  let aa := a%M
  let bb := b%M
  let S := aa+bb
  have h0a : 0≤aa := Int.emod_nonneg a hm
  have h0b : 0≤bb := Int.emod_nonneg b hm
  have ha : aa<M := Int.emod_lt_of_pos a hM
  have hb : bb<M := Int.emod_lt_of_pos b hM
  have hsum : S.toNat=aa.toNat+bb.toNat := by dsimp [S]; omega
  change cpow p (((a+b)%M).toNat)=cmul (cpow p aa.toNat) (cpow p bb.toNat)
  rw [← cpow_add,← hsum,Int.add_emod]
  change cpow p ((S%M).toNat)=cpow p S.toNat
  by_cases h : S<M
  · rw [Int.emod_eq_of_lt (by dsimp [S]; omega) h]
  · have hS : S-M<M := by dsimp [S] at *; omega
    have h0S : 0≤S-M := by omega
    have hResidue : S%M=S-M := by
      calc
        S%M = (S-M+M)%M := by congr 1; omega
        _ = (S-M)%M := Int.add_emod_right _ _
        _ = S-M := Int.emod_eq_of_lt h0S hS
    rw [hResidue]
    have hs : S.toNat=(S-M).toNat+2*n := by dsimp [M] at *; omega
    conv => rhs; rw [hs,cpow_add,hPeriod,cmul_one]

theorem ordered_phase_exists (n : Nat) (hn : 2≤n) :
    ∃ P : Int → Completion × Completion,
      P 0=(1,0) ∧ P (n:Int)=(-1,0) ∧
      (∀ a b, P (a+b)=cmul (P a) (P b)) ∧
      (∀ a, normSq (P a).1 (P a).2=1) ∧
      (∀ j : Int, 0<j → j<(n:Int) → 0<(P j).2) := by
  obtain ⟨t,ht,hhalf,hpos,_⟩ := circle_half_turn n hn
  let p := rationalParam t
  have hPeriod : cpow p (2*n)=(1,0) := by
    have he : 2*n=n+n := by omega
    rw [he,cpow_add]
    change cmul (cpow (rationalParam t) n) (cpow (rationalParam t) n) = _
    rw [hhalf]
    apply Prod.ext <;> simp only [cmul] <;> grind
  refine ⟨phaseFrom p n,?_,?_,?_,?_,?_⟩
  · simp [phaseFrom,cpow]
  · have he : (n:Int)%(2*(n:Int)) = (n:Int) := Int.emod_eq_of_lt (by omega) (by omega)
    unfold phaseFrom
    rw [he,Int.toNat_natCast]
    exact hhalf
  · intro a b
    exact phaseFrom_add p n (by omega) hPeriod a b
  · intro a
    exact cpow_unit p _ (param_unit t)
  · intro j hj hjn
    have he : j%(2*(n:Int))=j := Int.emod_eq_of_lt (by omega) (by omega)
    unfold phaseFrom
    rw [he]
    exact hpos j.toNat (by omega) (by omega)


theorem phase_exact_order (P : Int → Completion × Completion) (n : Nat)
    (hN : P (n:Int)=(-1,0))
    (ha : ∀ a b, P (a+b)=cmul (P a) (P b))
    (hs : ∀ j : Int, 0<j → j<(n:Int) → 0<(P j).2) :
    P (2*(n:Int))=(1,0) ∧ ∀ j : Int, 0<j → j<2*(n:Int) → P j≠(1,0) := by
  constructor
  · have hsum : 2*(n:Int)=(n:Int)+(n:Int) := by omega
    rw [hsum,ha,hN]
    apply Prod.ext <;> simp only [cmul] <;> grind
  · intro j hj hjN he
    by_cases h : j=(n:Int)
    · rw [h,hN] at he
      have he' := congrArg Prod.fst he
      change (-1:Completion)=1 at he'
      grind
    · by_cases h' : j<(n:Int)
      · have hum := hs j hj h'
        rw [he] at hum
        change (0:Completion)<0 at hum
        grind
      · have ji : j=(n:Int)+(j-(n:Int)) := by omega
        have hmul : P j = cmul ((-1,0) : Completion × Completion) (P (j-(n:Int))) := by
          conv => lhs; rw [ji,ha,hN]
        have hz := hs (j-(n:Int)) (by omega) (by omega)
        have he' := congrArg Prod.snd (he.symm.trans hmul)
        change (0:Completion) = (-1:Completion)*(P (j-(n:Int))).2+0*(P (j-(n:Int))).1 at he'
        grind

/-- Every order at least two admits the same oriented unit-phase model used
by the chord intersection theorem, now with no analytical hypothesis. -/
theorem exists_primitive_ordered_phase (n : Nat) (hn : 2≤n) :
    ∃ P : Int → Completion × Completion,
      P 0=(1,0) ∧ P (n:Int)=(-1,0) ∧
      (∀ a b, P (a+b)=cmul (P a) (P b)) ∧
      (∀ a, normSq (P a).1 (P a).2=1) ∧
      (∀ j : Int, 0<j → j<(n:Int) → 0<(P j).2) ∧
      P (2*(n:Int))=(1,0) ∧ (∀ j : Int, 0<j → j<2*(n:Int) → P j≠(1,0)) := by
  obtain ⟨P,h0,hN,ha,hu,hs⟩ := ordered_phase_exists n hn
  exact ⟨P,h0,hN,ha,hu,hs,phase_exact_order P n hN ha hs⟩

end A401089.CirclePolynomials
