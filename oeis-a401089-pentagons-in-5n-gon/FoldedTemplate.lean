import GenericTemplateGeometry
import GeometryOrbitActions

namespace A401089.FoldedTemplate
open Lean.Grind Std OrderedRing RationalCauchy ComplexPair SupportGeometry SupportFourier UnlabelledChords
open GeometryResidueBridge GenericTemplateGeometry GeometryOrbitActions OrbitComplement
attribute [local instance] Ring.intCast Semiring.natCast

def fold (a e : Int) : Int :=
  let r := e%(20*a)
  if r≤10*a then r else 20*a-r

def folded (a u j : Int) : Int := fold a (signed a u j)

theorem fold_bounds (a e : Int) (ha : 0<a) : 0≤fold a e ∧ fold a e≤10*a := by
  unfold fold
  have h := Int.emod_nonneg e (show 20*a≠0 by omega)
  have h2 := Int.emod_lt_of_pos e (show 0<20*a by omega)
  by_cases hr : e%(20*a)≤10*a <;> simp [hr] <;> omega

theorem fold_periodic (a e : Int) (_ha : 0<a) : fold a (e+20*a)=fold a e := by
  unfold fold
  rw [show (e+20*a)%(20*a)=e%(20*a) by simp]

theorem circleZ_mod_equal (P : Int→Completion×Completion) (a x y : Int)
    (hN : P (20*a)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b)) (h : x%(20*a)=y%(20*a)) :
    circleZ P x=circleZ P y := by
  have M : P (10*a+10*a)=(-1,0) := by rwa [show 10*a+10*a=20*a by omega]
  have h1 := circleZ_reduce P (10*a) x M ha
  have h2 := circleZ_reduce P (10*a) y M ha
  rw [show 2*(10*a)=20*a by omega] at h1 h2
  rw [h1,h2,h]

theorem fold_re (P : Int→Completion×Completion) (a e : Int)
    (h0 : P 0=(1,0)) (hN : P (20*a)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1) :
    (circleZ P (fold a e)).re=(circleZ P e).re := by
  let r := e%(20*a)
  have h : circleZ P e=circleZ P r := circleZ_mod_equal P a e r hN ha (by simp [r])
  change (circleZ P (if r≤10*a then r else 20*a-r)).re=_
  by_cases hr : r≤10*a
  · rw [ite_eq_left hr,h]
  · rw [ite_eq_right hr,h]
    have hh : circleZ P (20*a-r)=circleZ P (-r) :=
      circleZ_mod_equal P a _ _ hN ha (by rw [show 20*a-r= -r+20*a by omega]; simp)
    rw [hh,circleZ_neg_re P h0 ha hu]

theorem real_pos_unit_at_endpoint (P : Int→Completion×Completion) (a e : Int)
    (h0 : P 0=(1,0)) (hN : P (20*a)=(-1,0))
    (hu : ∀ j, OrderedCircle.normSq (P j).1 (P j).2=1)
    (hs : ∀ j, 0<j → j<20*a → 0<(P j).2)
    (he : 0<e ∧ e<10*a) :
    (circleZ P e).re≠(circleZ P 0).re ∧
      (circleZ P e).re≠(circleZ P (10*a)).re := by
  have hv := hu (e+e)
  have hI := hs (e+e) (by omega) (by omega)
  have A : (circleZ P 0).re=(1:Completion) := by unfold circleZ; rw [show (0:Int)+0=0 by decide,h0]; rfl
  have B : (circleZ P (10*a)).re=(-1:Completion) := by
    unfold circleZ; rw [show 10*a+10*a=20*a by omega,hN]; rfl
  change (P (e+e)).1≠_ ∧ (P (e+e)).1≠_
  rw [A,B]
  constructor <;> intro h
  all_goals
    unfold OrderedCircle.normSq at hv
    rw [h] at hv
    have hh : (P (e+e)).2*(P (e+e)).2=0 := by grind
    have p := OrderedRing.mul_pos hI hI
    rw [hh] at p
    grind

theorem circleZ_closed_injective (P : Int→Completion×Completion) (a e f : Int) (_ha0 : 0<a)
    (h0 : P 0=(1,0)) (hN : P (20*a)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<20*a → 0<(P j).2)
    (he : 0≤e ∧ e≤10*a) (hf : 0≤f ∧ f≤10*a)
    (h : (circleZ P e).re=(circleZ P f).re) : e=f := by
  have H (t : Int) (ht : 0≤t ∧ t≤10*a) : t=0 ∨ t=10*a ∨ (0<t ∧ t<10*a) := by omega
  have Hr : (circleZ P 0).re≠(circleZ P (10*a)).re := by
    unfold circleZ
    rw [show (0:Int)+0=0 by decide,show 10*a+10*a=20*a by omega,h0,hN]
    change (1:Completion)≠-1
    grind
  rcases H e he with he' | he' | he' <;> rcases H f hf with hf' | hf' | hf'
  · omega
  · rw [he',hf'] at h
    exact False.elim (Hr h)
  · rw [he'] at h
    exact False.elim ((real_pos_unit_at_endpoint P a f h0 hN hu hs hf').1 h.symm)
  · rw [he',hf'] at h
    exact False.elim (Hr h.symm)
  · omega
  · rw [he'] at h
    exact False.elim ((real_pos_unit_at_endpoint P a f h0 hN hu hs hf').2 h.symm)
  · rw [hf'] at h
    exact False.elim ((real_pos_unit_at_endpoint P a e h0 hN hu hs he').1 h)
  · rw [hf'] at h
    exact False.elim ((real_pos_unit_at_endpoint P a e h0 hN hu hs he').2 h)
  · exact chord_offset_unique P (20*a) e f h0 hN ha hu hs he'.1 hf'.1 (by omega) (by omega) h

theorem signed_shift_half (a u j : Int) (_ha : 0<a) :
    signed a (u+10*a) j= signed a u j+10*a ∨ j%5=3 := by
  unfold signed
  split <;> try (left; omega)
  split <;> try (left; omega)
  split <;> try (left; omega)
  split <;> omega

theorem fold_half_complement (P : Int→Completion×Completion) (a e : Int) (ha0 : 0<a)
    (h0 : P 0=(1,0)) (hN : P (20*a)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<20*a → 0<(P j).2) :
    fold a (e+10*a)=10*a-fold a e := by
  have hF := fold_bounds a e ha0
  apply circleZ_closed_injective P a _ _ ha0 h0 hN ha hu hs (fold_bounds a _ ha0) (by omega)
  rw [fold_re P a _ h0 hN ha hu]
  have hm : P (10*a+10*a)=(-1,0) := by rwa [show 10*a+10*a=20*a by omega]
  rw [half_turn_circleZ P (10*a) e hm ha]
  have hC := complement_circle_offset P (2*a) h0 (by rwa [show 10*(2*a)=20*a by omega]) ha hu (fold a e)
  rw [show 5*(2*a)=10*a by omega] at hC
  rw [hC]
  change -(circleZ P e).re= -(circleZ P (fold a e)).re
  rw [fold_re P a e h0 hN ha hu]

theorem folded_eq_template (P : Int→Completion×Completion) (a u : Int) (ha0 : 0<a)
    (h0 : P 0=(1,0)) (hN : P (20*a)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<20*a → 0<(P j).2) (hl : 0≤u) (hh : u≤10*a) :
    folded a u=template a u := by
  funext j
  have B : 0≤template a u j ∧ template a u j≤10*a := by
    unfold template IntGeometry.phase4 IntGeometry.phase6 IntGeometry.phase8
    split <;> omega
  apply circleZ_closed_injective P a _ _ ha0 h0 hN ha hu hs (fold_bounds a _ ha0) B
  rw [fold_re P a _ h0 hN ha hu,template_re P a u j h0 hN ha hu]


theorem folded_half_shift (P : Int→Completion×Completion) (a u : Int) (ha0 : 0<a)
    (h0 : P 0=(1,0)) (hN : P (20*a)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<20*a → 0<(P j).2) :
    folded a (u+10*a)=fun j => 10*a-folded a u j := by
  funext j
  unfold folded
  rcases signed_shift_half a u j ha0 with H | H
  · rw [H,fold_half_complement P a _ ha0 h0 hN ha hu hs]
  · have he (v : Int) : signed a v j=5*a := by simp [signed,H]
    have hF : fold a (5*a)=5*a := by
      unfold fold
      dsimp only
      rw [Int.emod_eq_of_lt (by omega : 0≤5*a) (by omega : 5*a<20*a),ite_eq_left (by omega)]
    rw [he,he,hF]
    omega

theorem folded_positive_lower (P : Int→Completion×Completion) (a u s : Int) (ha0 : 0<a)
    (h0 : P 0=(1,0)) (hN : P (20*a)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<20*a → 0<(P j).2) (hLo : 0≤u) (hHi : u<20*a)
    (hd : OffsetData P (2*a)
      (unitPhase5 P (2*a) (by omega) h0 (by rwa [show 10*(2*a)=20*a by omega]) ha hu (by
        intro j hj hB; exact hs j hj (by omega))) s (folded a u)) :
    (a≤u ∧ u≤3*a) ∧ folded a u=template a u := by
  by_cases hL : u≤10*a
  · have he := folded_eq_template P a u ha0 h0 hN ha hu hs hLo hL
    have H := (generic_template_offsets P a u s ha0 h0 hN ha hu hs hLo hL).mp (he ▸ hd)
    exact ⟨⟨H.2.2.1,H.2.2.2.1⟩,he⟩
  · exfalso
    let v := u-10*a
    have lo : 0≤v := by unfold v; omega
    have hi : v≤10*a := by unfold v; omega
    have eq : u=v+10*a := by unfold v; omega
    have hT : folded a u=fun j => 10*a-template a v j := by
      rw [eq,folded_half_shift P a v ha0 h0 hN ha hu hs,
        folded_eq_template P a v ha0 h0 hN ha hu hs lo hi]
    have hmean := hd.2.2.2.2.1
    have hfit := hd.2.2.2.2.2.2
    rw [hT] at hmean hfit
    have hFit : IntGeometry.templateFits a v := by
      apply (template_fit_all a v).mpr
      intro j
      have H := hfit j
      dsimp only at H
      unfold IntGeometry.fits
      omega
    have hMean := complement_geom_mean P (2*a) h0 (by rwa [show 10*(2*a)=20*a by omega]) ha hu (template a v)
    rw [show 5*(2*a)=10*a by omega] at hMean
    rw [hMean] at hmean
    rcases (IntGeometry.fitted_phase a v ha0 lo hi).mp hFit with hi' | hv
    · have p := (generic_mean_positive_range P a v ha0 h0 hN ha hu hs lo hi).mpr hi'
      grind
    · rw [generic_mean P a v h0 hN ha hu,hv,show 7*a-2*a=5*a by omega,
        center_offset_re_zero P a h0 hN ha hu] at hmean
      grind

end A401089.FoldedTemplate
