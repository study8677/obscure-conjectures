import OrbitComplement
import IntegerGeometry

namespace A401089.GenericTemplateGeometry
open Lean.Grind Std OrderedRing RationalCauchy ComplexPair SupportGeometry SupportFourier UnlabelledChords
open GeometryResidueBridge OddCount OrbitComplement
attribute [local instance] Ring.intCast Semiring.natCast

def signed (a u j : Int) : Int :=
  if j%5=0 then u else if j%5=1 then u-4*a else if j%5=2 then u-6*a else
    if j%5=3 then 5*a else u+2*a

def template (a u j : Int) : Int :=
  if j%5=0 then u else if j%5=1 then IntGeometry.phase4 a u else if j%5=2 then IntGeometry.phase6 a u else
    if j%5=3 then 5*a else IntGeometry.phase8 a u

theorem template_period (a u j : Int) : template a u (j+5)=template a u j := by
  unfold template
  rw [show (j+5)%5=j%5 by omega]

theorem circleZ_neg_re (P : Int→Completion×Completion)
    (h0 : P 0=(1,0)) (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1) (e : Int) :
    (circleZ P (-e)).re=(circleZ P e).re := by rw [← circleZ_conj P h0 ha hu,re_conj]

theorem template_re (P : Int→Completion×Completion) (a u j : Int)
    (h0 : P 0=(1,0)) (hN : P (20*a)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1) :
    (circleZ P (template a u j)).re=(circleZ P (signed a u j)).re := by
  have n2 : P (10*a+10*a)=(-1,0) := by rwa [show 10*a+10*a=20*a by omega]
  unfold template signed
  split
  · rfl
  split
  · unfold IntGeometry.phase4
    split
    · rw [show 4*a-u= -(u-4*a) by omega,circleZ_neg_re P h0 ha hu]
    · rfl
  split
  · unfold IntGeometry.phase6
    split
    · rw [show 6*a-u= -(u-6*a) by omega,circleZ_neg_re P h0 ha hu]
    · rfl
  split
  · rfl
  · unfold IntGeometry.phase8
    split
    · rw [Int.add_comm]
    · rw [show 18*a-u= -(u+2*a)+2*(10*a) by omega,
        full_turn_circleZ P (10*a) _ n2 ha,circleZ_neg_re P h0 ha hu]

theorem harmonic_term_double (P : Int→Completion×Completion)
    (h0 : P 0=(1,0)) (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1) (a t : Int) :
    (2:C)*(real (circleZ P t).re*circleZ P a)=
      circleZ P (a+t)+circleZ P (a-t) := by
  change _=circleZ P (a+t)+circleZ P (a+ -t)
  rw [circleZ_add P ha,circleZ_add P ha,← circleZ_conj P h0 ha hu,
    ← Semiring.left_distrib,← double_re]
  grind

theorem generic_fourier_zero (P : Int→Completion×Completion) (a u : Int) (ha0 : 0<a)
    (h0 : P 0=(1,0)) (hN : P (20*a)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<20*a → 0<(P j).2) :
    let n := 2*a
    let w := unitPhase5 P n (by omega) h0 (by rwa [show 10*n=20*a by omega]) ha hu (by
      intro j hj hB; exact hs j hj (by omega))
    mode w (fun j => (circleZ P (template a u j)).re) 2=0 := by
  let n := 2*a
  let w := unitPhase5 P n (by omega) h0 (by rwa [show 10*n=20*a by omega]) ha hu (by
    intro j hj hB; exact hs j hj (by omega))
  let Z := circleZ P
  have n2 : P (10*a+10*a)=(-1,0) := by rwa [show 10*a+10*a=20*a by omega]
  have half (j : Int) : Z (j+10*a)= -Z j := half_turn_circleZ P (10*a) j n2 ha
  have per (j : Int) : Z (j+20*a)=Z j := by
    have h := full_turn_circleZ P (10*a) j n2 ha
    rwa [show j+2*(10*a)=j+20*a by omega] at h
  have dbl (j : Int) :
      (2:C)*(real (Z (template a u j)).re*w.atIndex (j*2)) =
        Z (8*a*j+signed a u j)+Z (8*a*j-signed a u j) := by
    have hw : w.atIndex (j*2)=Z (8*a*j) := by unfold w unitPhase5 Z circleZ n; congr 2; grind
    rw [hw,template_re P a u j h0 hN ha hu,harmonic_term_double P h0 ha hu]
  let S := mode w (fun j => (Z (template a u j)).re) 2
  have hs' : (2:C)*S=0 := by
    unfold S mode
    rw [sum5_mul_left,sum5_congr (fun j _ _ => dbl j)]
    have e0 : signed a u 0=u := by simp [signed]
    have e1 : signed a u 1=u-4*a := by simp [signed]
    have e2 : signed a u 2=u-6*a := by simp [signed]
    have e3 : signed a u 3=5*a := by simp [signed]
    have e4 : signed a u 4=u+2*a := by simp [signed]
    simp only [sum5,e0,e1,e2,e3,e4,Int.mul_zero,Int.mul_one]
    rw [show (0:Int)+u=u by omega,show (0:Int)-u= -u by omega,
      show 8*a+(u-4*a)=u+4*a by omega,show 8*a-(u-4*a)=2*a-u+10*a by omega,
      show 8*a*2+(u-6*a)=u+10*a by omega,show 8*a*2-(u-6*a)=2*a-u+20*a by omega,
      show 8*a*3+5*a=(8*a*3-5*a)+10*a by omega,
      show 8*a*4+(u+2*a)=(u+4*a+10*a)+20*a by omega,
      show 8*a*4-(u+2*a)=(-u+10*a)+20*a by omega]
    rw [per,per,per,half,half,half,half,half]
    grind
  exact (no_zero_divisors _ _ hs').resolve_left (PhasePolynomial.cauchy_complex_int_nonzero 2 (by decide))


theorem circle_re_pair (P : Int→Completion×Completion)
    (h0 : P 0=(1,0)) (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1) (x y : Int) :
    (circleZ P (x+y)).re+(circleZ P (x-y)).re=
      ((circleZ P x).re+(circleZ P x).re)*(circleZ P y).re := by
  change (circleZ P (x+y)).re+(circleZ P (x+ -y)).re=_
  rw [circleZ_add P ha,circleZ_add P ha,← circleZ_conj P h0 ha hu]
  simp only [re_mul,re_conj,im_conj]
  grind

theorem center_offset_re_zero (P : Int→Completion×Completion) (a : Int)
    (h0 : P 0=(1,0)) (hN : P (20*a)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1) :
    (circleZ P (5*a)).re=0 := by
  have h := complement_circle_offset P (2*a) h0 (by rwa [show 10*(2*a)=20*a by omega]) ha hu (5*a)
  rw [show 5*(2*a)-5*a=5*a by omega] at h
  have hh := congrArg ComplexPair.re h
  change (circleZ P (5*a)).re= -(circleZ P (5*a)).re at hh
  grind

theorem generic_mean (P : Int→Completion×Completion) (a u : Int)
    (h0 : P 0=(1,0)) (hN : P (20*a)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1) :
    sum5 (fun j => (circleZ P (template a u j)).re)=
      ((circleZ P (u-2*a)).re+(circleZ P (u-2*a)).re)*
        ((circleZ P (2*a)).re+(circleZ P (4*a)).re) := by
  let Z := circleZ P
  have S := sum5_congr (fun j _ _ => template_re P a u j h0 hN ha hu)
  rw [S]
  have e0 : signed a u 0=u := by simp [signed]
  have e1 : signed a u 1=u-4*a := by simp [signed]
  have e2 : signed a u 2=u-6*a := by simp [signed]
  have e3 : signed a u 3=5*a := by simp [signed]
  have e4 : signed a u 4=u+2*a := by simp [signed]
  simp only [sum5,e0,e1,e2,e3,e4,center_offset_re_zero P a h0 hN ha hu,Semiring.add_zero]
  have h1 := circle_re_pair P h0 ha hu (u-2*a) (2*a)
  have h2 := circle_re_pair P h0 ha hu (u-2*a) (4*a)
  rw [show u-2*a+2*a=u by omega,show u-2*a-2*a=u-4*a by omega] at h1
  rw [show u-2*a+4*a=u+2*a by omega,show u-2*a-4*a=u-6*a by omega] at h2
  grind

theorem generic_mean_positive_range (P : Int→Completion×Completion) (a u : Int) (ha0 : 0<a)
    (h0 : P 0=(1,0)) (hN : P (20*a)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<20*a → 0<(P j).2) (hLo : 0≤u) (hHi : u≤10*a) :
    (IntGeometry.templateFits a u ∧ 0<sum5 (fun j => (circleZ P (template a u j)).re)) ↔
      a≤u ∧ u≤3*a := by
  rw [IntGeometry.fitted_phase a u ha0 hLo hHi,generic_mean P a u h0 hN ha hu]
  let R (i : Int) := (circleZ P i).re
  have degree (i : Int) (hI : 0<i ∧ i<5*a) : 0<R i := by
    apply (circleZ_real_positive P (2*a) i h0 (by rwa [show 10*(2*a)=20*a by omega]) ha
      (fun j hj hi => hs j hj (by omega)) (by omega)).mpr
    omega
  have hF : 0<R (2*a)+R (4*a) := by
    have h := degree (2*a) (by omega)
    have k := degree (4*a) (by omega)
    grind
  constructor
  · rintro ⟨H,hM⟩
    rcases H with H | H
    · exact H
    · rw [H,show 7*a-2*a=5*a by omega,center_offset_re_zero P a h0 hN ha hu] at hM
      grind
  · intro H
    refine ⟨Or.inl H,?_⟩
    have hR : 0<R (u-2*a) := by
      rcases (show u<2*a ∨ u=2*a ∨ 2*a<u by omega) with h | h | h
      · have k := degree (2*a-u) (by omega)
        unfold R at k ⊢
        rw [show u-2*a= -(2*a-u) by omega,circleZ_neg_re P h0 ha hu]
        exact k
      · unfold R circleZ; rw [h,show 2*a-2*a+(2*a-2*a)=0 by omega,h0]
        change (0:Completion)<1
        grind
      · exact degree _ (by omega)
    exact mul_pos (by grind : 0<R (u-2*a)+R (u-2*a)) hF

theorem template_index (a u j : Int) : template a u j=template a u (j%5) := by
  unfold template
  simp

theorem template_fit_all (a u : Int) :
    IntGeometry.templateFits a u ↔ ∀ j:Int, IntGeometry.fits (4*a) (20*a) (template a u j) (template a u (j+1)) := by
  have e0 : template a u 0=u := by simp [template]
  have e1 : template a u 1=IntGeometry.phase4 a u := by simp [template]
  have e2 : template a u 2=IntGeometry.phase6 a u := by simp [template]
  have e3 : template a u 3=5*a := by simp [template]
  have e4 : template a u 4=IntGeometry.phase8 a u := by simp [template]
  have e5 : template a u 5=u := by rw [show (5:Int)=0+5 by decide,template_period,e0]
  unfold IntGeometry.templateFits
  constructor
  · rintro ⟨h0,h1,h2,h3,h4⟩ j
    rw [template_index a u j,template_index a u (j+1),
      show (j+1)%5=(j%5+1)%5 by omega]
    have r : j%5=0 ∨ j%5=1 ∨ j%5=2 ∨ j%5=3 ∨ j%5=4 := by omega
    rcases r with r | r | r | r | r <;> rw [r] <;> simp [e0,e1,e2,e3,e4] <;> assumption
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    change IntGeometry.fits (4*a) (20*a) _ (template a u 1) at h0
    change IntGeometry.fits (4*a) (20*a) _ (template a u 2) at h1
    change IntGeometry.fits (4*a) (20*a) _ (template a u 3) at h2
    change IntGeometry.fits (4*a) (20*a) _ (template a u 4) at h3
    change IntGeometry.fits (4*a) (20*a) _ (template a u 5) at h4
    rw [e0,e1] at h0; rw [e1,e2] at h1; rw [e2,e3] at h2; rw [e3,e4] at h3; rw [e4,e5] at h4
    exact ⟨h0,h1,h2,h3,h4⟩


theorem generic_template_offsets (P : Int→Completion×Completion) (a u s : Int) (ha0 : 0<a)
    (h0 : P 0=(1,0)) (hN : P (20*a)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<20*a → 0<(P j).2) (hLo : 0≤u) (hHi : u≤10*a) :
    let n := 2*a
    let w := unitPhase5 P n (by omega) h0 (by rwa [show 10*n=20*a by omega]) ha hu (by
      intro j hj hB; exact hs j hj (by omega))
    OffsetData P n w s (template a u) ↔
      (0≤s ∧ s<4*a ∧ a≤u ∧ u≤3*a ∧ u%2=a%2 ∧ s%2=a%2) := by
  dsimp only
  have M := generic_mean_positive_range P a u ha0 h0 hN ha hu hs hLo hHi
  constructor
  · rintro ⟨hS0,hS,hU,_,hP,_,hF⟩
    have f := (template_fit_all a u).mpr (fun j => by
      unfold IntGeometry.fits
      have H := hF j
      omega)
    have hInterval := M.mp ⟨f,hP⟩
    have hP0 := (hU 0).2.2
    have hP3 := (hU 3).2.2
    have u0 : template a u 0=u := by simp [template]
    have u3 : template a u 3=5*a := by simp [template]
    rw [u0] at hP0
    rw [u3] at hP3
    exact ⟨hS0,by omega,hInterval.1,hInterval.2,by omega,by omega⟩
  · rintro ⟨hS0,hS,hL,hR,hP,hSP⟩
    obtain ⟨hFit,hMean⟩ := M.mpr ⟨hL,hR⟩
    refine ⟨hS0,by omega,?_,template_period a u,hMean,
      generic_fourier_zero P a u ha0 h0 hN ha hu hs,?_⟩
    · intro j
      rw [template_index a u j]
      have hs4 : u≤4*a := by omega
      have hs6 : u≤6*a := by omega
      have hs8 : u≤8*a := by omega
      have h : j%5=0 ∨ j%5=1 ∨ j%5=2 ∨ j%5=3 ∨ j%5=4 := by omega
      rcases h with h|h|h|h|h <;>
        simp [h,template,IntGeometry.phase4,IntGeometry.phase6,IntGeometry.phase8,hs4,hs6,hs8] <;> omega
    · intro j
      have H := (template_fit_all a u).mp hFit j
      unfold IntGeometry.fits at H
      have E : 2*(2*a)=4*a := by omega
      have F : 8*(2*a)=20*a-4*a := by omega
      rwa [E,F]

end A401089.GenericTemplateGeometry
