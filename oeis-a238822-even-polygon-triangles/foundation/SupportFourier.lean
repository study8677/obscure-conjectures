import ComplexPair

namespace A401089.SupportFourier

open Lean.Grind Std ComplexPair OrderedRing

def sum5 {R : Type} [Add R] (f : Int → R) : R := f 0+f 1+f 2+f 3+f 4

theorem sum5_congr {R : Type} [Add R] {f g : Int → R}
    (h : ∀ j : Int, 0≤j → j<5 → f j=g j) : sum5 f=sum5 g := by
  unfold sum5
  rw [h 0 (by omega) (by omega),h 1 (by omega) (by omega),
      h 2 (by omega) (by omega),h 3 (by omega) (by omega),h 4 (by omega) (by omega)]

theorem sum5_swap {R : Type} [CommRing R] (f : Int → Int → R) :
    sum5 (fun j => sum5 (fun k => f j k)) =
    sum5 (fun k => sum5 (fun j => f j k)) := by
  unfold sum5
  grind

theorem sum5_mul_left {R : Type} [CommRing R] (a : R) (f : Int → R) :
    a*sum5 f = sum5 (fun j => a*f j) := by unfold sum5; grind

theorem sum5_mul_right {R : Type} [CommRing R] (f : Int → R) (a : R) :
    sum5 f*a = sum5 (fun j => f j*a) := by unfold sum5; grind

theorem sum5_add {R : Type} [CommRing R] (f g : Int → R) :
    sum5 (fun j => f j+g j) = sum5 f+sum5 g := by unfold sum5; grind

theorem sum5_conj {R : Type} [CommRing R] (f : Int → ComplexPair R) :
    conj (sum5 f)=sum5 (fun j => conj (f j)) := by
  simp only [sum5,conj_add]

section Ordered
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

structure Phase5 (R : Type) [CommRing R] where
  atIndex : Int → ComplexPair R
  zero : atIndex 0=1
  add : ∀ i j, atIndex (i+j)=atIndex i*atIndex j
  period : atIndex 5=1
  nontrivial : atIndex 1≠1
  conjugate : ∀ j, conj (atIndex j)=atIndex (-j)

def mode (w : Phase5 R) (h : Int → R) (r : Int) : ComplexPair R :=
  sum5 (fun j => real (h j)*w.atIndex (j*r))

theorem fifth_sum_zero (w : Phase5 R) : sum5 w.atIndex=0 := by
  let W := w.atIndex
  have h (j : Int) : W (j+1)=W j*W 1 := w.add j 1
  have h0 : W 0=1 := w.zero
  have h5 : W 5=1 := w.period
  have e : (1-W 1)*sum5 W=0 := by
    have h1 : W 1=W 0*W 1 := h 0
    have h2 : W 2=W 1*W 1 := h 1
    have h3 : W 3=W 2*W 1 := h 2
    have h4 : W 4=W 3*W 1 := h 3
    have h5' : W 5=W 4*W 1 := h 4
    unfold sum5
    grind
  exact (no_zero_divisors _ _ e).resolve_left (by
    intro hz
    have he : W 1=1 := by grind
    exact w.nontrivial he)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem phase5_add_period (w : Phase5 R) (i : Int) : w.atIndex (i+5)=w.atIndex i := by
  rw [w.add,w.period]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem phase5_sub_period (w : Phase5 R) (i : Int) : w.atIndex (i-5)=w.atIndex i := by
  have h := phase5_add_period w (i-5)
  rwa [show i-5+5=i by omega,eq_comm] at h

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem phase5_period_multiple (w : Phase5 R) (i q : Int) :
    w.atIndex (i+5*q)=w.atIndex i := by
  have hp (n : Nat) : w.atIndex (5*(n:Int))=1 := by
    induction n with
    | zero => exact w.zero
    | succ n ih =>
      have e : 5*((n+1:Nat):Int)=5*(n:Int)+5 := by omega
      rw [e,phase5_add_period,ih]
  have h : w.atIndex (5*q)=1 := by
    by_cases hq : 0≤q
    · have e : (q.toNat:Int)=q := by omega
      simpa [e] using hp q.toNat
    · have e : ((-q).toNat:Int)= -q := by omega
      have he := hp (-q).toNat
      rw [e] at he
      have hc := w.conjugate (5 * (-q))
      rw [he, show -(5*(-q))=5*q by omega] at hc
      have hone : conj (1:ComplexPair R)=1 := by
        apply ComplexPair.ext
        · rfl
        · change -(0:R)=0; grind
      rw [hone] at hc
      exact hc.symm
  rw [w.add,h]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem phase5_reduce (w : Phase5 R) (i : Int) : w.atIndex i=w.atIndex (i%5) := by
  conv => lhs; rw [← Int.emod_add_mul_ediv i 5,phase5_period_multiple]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem phase5_eq_of_mod (w : Phase5 R) {i j : Int} (h : i%5=j%5) :
    w.atIndex i=w.atIndex j := by rw [phase5_reduce w i,phase5_reduce w j,h]

theorem phase5_kernel (w : Phase5 R) (m : Int) :
    sum5 (fun r => w.atIndex (r*m)) = if m%5=0 then 5 else 0 := by
  let t := m%5
  have h (r : Int) : w.atIndex (r*m)=w.atIndex (r*t) := by
    apply phase5_eq_of_mod w
    dsimp [t]
    rw [Int.mul_emod r m]
    rw [Int.mul_emod r (m%5)]
    simp
  rw [sum5_congr (fun j _ _ => h j)]
  have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by dsimp [t]; omega
  have hs := fifth_sum_zero w
  rcases ht with h0|h1|h2|h3|h4
  · have he : m%5=0 := h0
    rw [he,ite_eq_left rfl,h0]
    simp only [sum5,Int.mul_zero,w.zero]
    grind
  · have he : m%5≠0 := by change t≠0; omega
    rw [ite_eq_right he,h1]
    simpa only [Int.mul_one] using hs
  · have he : m%5≠0 := by change t≠0; omega
    rw [ite_eq_right he,h2]
    change w.atIndex 0+w.atIndex 2+w.atIndex 4+w.atIndex 6+w.atIndex 8=0
    rw [show w.atIndex 6=w.atIndex 1 by apply phase5_eq_of_mod w; decide,
      show w.atIndex 8=w.atIndex 3 by apply phase5_eq_of_mod w; decide]
    unfold sum5 at hs
    grind
  · have he : m%5≠0 := by change t≠0; omega
    rw [ite_eq_right he,h3]
    change w.atIndex 0+w.atIndex 3+w.atIndex 6+w.atIndex 9+w.atIndex 12=0
    rw [show w.atIndex 6=w.atIndex 1 by apply phase5_eq_of_mod w; decide,
      show w.atIndex 9=w.atIndex 4 by apply phase5_eq_of_mod w; decide,
      show w.atIndex 12=w.atIndex 2 by apply phase5_eq_of_mod w; decide]
    unfold sum5 at hs
    grind
  · have he : m%5≠0 := by change t≠0; omega
    rw [ite_eq_right he,h4]
    change w.atIndex 0+w.atIndex 4+w.atIndex 8+w.atIndex 12+w.atIndex 16=0
    rw [show w.atIndex 8=w.atIndex 3 by apply phase5_eq_of_mod w; decide,
      show w.atIndex 12=w.atIndex 2 by apply phase5_eq_of_mod w; decide,
      show w.atIndex 16=w.atIndex 1 by apply phase5_eq_of_mod w; decide]
    unfold sum5 at hs
    grind

theorem inverse (w : Phase5 R) (h : Int → R) (j : Int) (hj0 : 0≤j) (hj5 : j<5) :
    sum5 (fun r => w.atIndex (-(r*j))*mode w h r) = 5*real (h j) := by
  unfold mode
  have expand (r : Int) :
      w.atIndex (-(r*j))*sum5 (fun k => real (h k)*w.atIndex (k*r)) =
        sum5 (fun k => real (h k)*w.atIndex (r*(k-j))) := by
    rw [sum5_mul_left]
    apply sum5_congr
    intro k _ _
    have hEq : r*(k-j) = -(r*j)+k*r := by grind
    rw [hEq,w.add]
    grind
  simp only [expand]
  rw [sum5_swap]
  have recovery (k : Int) (hk : 0≤k) (hk5 : k<5) :
      sum5 (fun r => real (h k)*w.atIndex (r*(k-j))) =
        if k=j then 5*real (h j) else 0 := by
    rw [← sum5_mul_left,phase5_kernel]
    by_cases he : k=j
    · subst k
      simp only [Int.sub_self,Int.zero_emod,ite_true]
      grind
    · have hne : (k-j)%5≠0 := by omega
      rw [ite_eq_right hne,ite_eq_right he]
      grind
  rw [sum5_congr recovery]
  have casesJ : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases casesJ with rfl|rfl|rfl|rfl|rfl <;> simp [sum5,Semiring.add_zero]; all_goals grind


omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mode_conj (w : Phase5 R) (h : Int → R) (r : Int) :
    conj (mode w h r) = mode w h (-r) := by
  unfold mode
  rw [sum5_conj]
  apply sum5_congr
  intro j _ _
  rw [conj_mul,w.conjugate]
  have hr : conj (real (h j)) = real (h j) := by
    apply ComplexPair.ext
    · rfl
    · change -(0:R)=0; grind
  rw [hr,show -(j*r)=j*(-r) by grind]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mode_add5 (w : Phase5 R) (h : Int → R) (r : Int) :
    mode w h (r+5)=mode w h r := by
  unfold mode
  apply sum5_congr
  intro j _ _
  rw [show j*(r+5)=j*r+5*j by grind,phase5_period_multiple]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mode_zero (w : Phase5 R) (h : Int → R) :
    mode w h 0=real (sum5 h) := by
  unfold mode sum5
  simp only [Int.mul_zero,w.zero,Semiring.mul_one,real_add]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mode_mirror (w : Phase5 R) (h : Int → R) (r : Int) :
    mode w h (5-r)=conj (mode w h r) := by
  rw [mode_conj,show 5-r=-r+5 by omega,mode_add5]

def dot (a b : ComplexPair R) : R := (a*conj b).re

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem re_doubling (v : ComplexPair R) : real (2*v.re) = v+conj v := by
  apply ComplexPair.ext <;>
    simp only [re_real,im_real,re_add,im_add,re_conj,im_conj] <;> grind

theorem inverse_support (w : Phase5 R) (h : Int → R) (hzero : mode w h 2=0)
    (j : Int) (hj0 : 0≤j) (hj5 : j<5) :
    5*h j = sum5 h+2*dot (mode w h 1) (w.atIndex j) := by
  have e3 : mode w h 3=conj (mode w h 2) := mode_mirror w h 2
  have e4 : mode w h 4=conj (mode w h 1) := mode_mirror w h 1
  have conjzero : conj (0:ComplexPair R)=0 := by
    apply ComplexPair.ext
    · rfl
    · change -(0:R)=0; grind
  rw [hzero,conjzero] at e3
  have h4 : w.atIndex (-(4*j))=w.atIndex j := by
    rw [show -(4*j)=j+5*(-j) by omega,phase5_period_multiple]
  have hInv := inverse w h j hj0 hj5
  unfold sum5 at hInv
  simp only [Int.zero_mul,Int.neg_zero,w.zero,hzero,e3,e4,h4,
    Semiring.mul_zero,Semiring.one_mul,Semiring.add_zero,mode_zero] at hInv
  have hphase : conj (w.atIndex (-j)) = w.atIndex j := by
    rw [w.conjugate,Int.neg_neg]
  have hcon : w.atIndex j*conj (mode w h 1)=conj (w.atIndex (-j)*mode w h 1) := by
    rw [conj_mul,hphase]
  rw [hcon] at hInv
  have hr := congrArg ComplexPair.re hInv
  simp only [re_add,re_conj,re_real] at hr
  have hfive : (5:ComplexPair R)=real (5:R) := rfl
  rw [hfive,real_mul] at hr
  simp only [re_real] at hr
  change _ = (5:R)*_ at hr
  unfold dot
  rw [w.conjugate]
  rw [CommSemiring.mul_comm (mode w h 1)]
  grind

theorem recovered_support (w : Phase5 R) (h : Int → R) (hzero : mode w h 2=0) :
    let radius := sum5 h / 5
    let center := real ((2:R)/5)*mode w h 1
    ∀ j : Int, 0≤j → j<5 → h j=radius+dot center (w.atIndex j) := by
  dsimp only
  intro j hj0 hj5
  have hInv := inverse_support w h hzero j hj0 hj5
  have h5 : (5:R)≠0 := by grind
  have inv5 : (5:R)*(5:R)⁻¹=1 := Field.mul_inv_cancel h5
  unfold dot at *
  rw [show ((real ((2:R)/5)*mode w h 1)*conj (w.atIndex j)) =
      real ((2:R)/5)*(mode w h 1*conj (w.atIndex j)) by grind]
  rw [real_mul]
  change h j=sum5 h/5+(2:R)/5*(mode w h 1*conj (w.atIndex j)).re
  simp only [Field.div_eq_mul_inv]
  calc
    h j = (5*h j)*(5:R)⁻¹ := by grind
    _ = _ := by rw [hInv]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem support_cycle_modes (w : Phase5 R) (h : Int → R) (ρ : R) (c : ComplexPair R)
    (hs : ∀ j : Int, 0≤j → j<5 → h j=ρ+dot c (w.atIndex j)) (r : Int) :
    real (2:R)*mode w h r =
      real (2*ρ)*sum5 (fun j => w.atIndex (j*r)) +
      c*sum5 (fun j => w.atIndex (j*(r-1))) +
      conj c*sum5 (fun j => w.atIndex (j*(r+1))) := by
  unfold mode
  rw [sum5_mul_left,sum5_mul_left,sum5_mul_left,sum5_mul_left,
    ← sum5_add, ← sum5_add]
  apply sum5_congr
  intro j h0 h5
  rw [hs j h0 h5]
  have e1 : j*(r-1)= -j+j*r := by grind
  have e2 : j*(r+1)= j+j*r := by grind
  rw [e1,e2,w.add,w.add]
  have hh : real (2:R)*real (ρ+dot c (w.atIndex j)) =
      real (2*ρ)+c*w.atIndex (-j)+conj c*w.atIndex j := by
    have hw : conj (w.atIndex (-j))=w.atIndex j := by rw [w.conjugate,Int.neg_neg]
    have hdot : real (2*dot c (w.atIndex j)) =
        c*w.atIndex (-j)+conj c*w.atIndex j := by
      unfold dot
      rw [w.conjugate,re_doubling,conj_mul,hw]
    have hl : real (2:R)*real (ρ+dot c (w.atIndex j)) =
        real (2*ρ)+real (2*dot c (w.atIndex j)) := by
      rw [real_mul, ← real_add]
      apply ComplexPair.ext
      · change (2:R)*(ρ+dot c (w.atIndex j))=2*ρ+2*dot c (w.atIndex j)
        grind
      · change (2:R)*0=0; grind
    rw [hl,hdot]
    grind
  have e3 : real (2:R)*(real (ρ+dot c (w.atIndex j))*w.atIndex (j*r)) =
      (real (2:R)*real (ρ+dot c (w.atIndex j)))*w.atIndex (j*r) := by grind
  rw [e3,hh]
  grind

theorem mode2_iff_support (w : Phase5 R) (h : Int → R) :
    mode w h 2=0 ↔ ∃ ρ : R, ∃ c : ComplexPair R,
      ∀ j : Int, 0≤j → j<5 → h j=ρ+dot c (w.atIndex j) := by
  constructor
  · intro h0
    exact ⟨sum5 h/5,real ((2:R)/5)*mode w h 1,recovered_support w h h0⟩
  · rintro ⟨ρ,c,hs⟩
    have h2 := support_cycle_modes w h ρ c hs 2
    have hk (r : Int) (hr : r%5≠0) : sum5 (fun j => w.atIndex (j*r))=0 := by
      rw [phase5_kernel,ite_eq_right hr]
    rw [hk 2 (by decide),hk (2-1) (by decide),hk (2+1) (by decide)] at h2
    have hp : real (2:R)*mode w h 2 = 0 := by
      simpa only [Semiring.mul_zero,Semiring.add_zero] using h2
    exact (no_zero_divisors _ _ hp).resolve_left (by
      intro hzero
      have he := congrArg ComplexPair.re hzero
      change (2:R)=0 at he
      grind)


theorem support_mean (w : Phase5 R) (h : Int → R) (ρ : R) (c : ComplexPair R)
    (hs : ∀ j : Int, 0≤j → j<5 → h j=ρ+dot c (w.atIndex j)) :
    sum5 h=5*ρ := by
  have h0 := support_cycle_modes w h ρ c hs 0
  have hz : sum5 (fun j => w.atIndex (j*0))=5 := by rw [phase5_kernel]; rfl
  have h1 : sum5 (fun j => w.atIndex (j*(0-1)))=0 := by rw [phase5_kernel]; rfl
  have h2 : sum5 (fun j => w.atIndex (j*(0+1)))=0 := by rw [phase5_kernel]; rfl
  rw [hz,h1,h2,mode_zero] at h0
  simp only [Semiring.mul_zero,Semiring.add_zero] at h0
  have hs := congrArg ComplexPair.re h0
  have h5 : (5:ComplexPair R)=real (5:R) := rfl
  rw [h5,real_mul,real_mul] at hs
  change 2*sum5 h=2*ρ*5 at hs
  grind

end Ordered
end A401089.SupportFourier
