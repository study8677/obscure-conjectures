import CircularStereographic

namespace A359009.CircularArcConnected
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open Field.IsOrdered A359009.ChordSeparation
open CapAlgebra CapLocalContinuity CapIntervalConnected CapConnected CapArcGraph CircularStereographic

abbrev F := Completion
abbrev Pt := ComplexPair Completion

theorem close_div_products (x d m : F) (D : 0<d) (M : 1≤m)
    (H : Close d (x*m)) : Close d x := by
  have Q := mul_le_mul_of_nonneg_left M (Std.le_of_lt D)
  have P : 0<m := by grind
  unfold Close at *
  constructor
  · by_cases E : -d<x
    · exact E
    · have W := mul_le_mul_of_nonneg_right (show x≤ -d by grind) (Std.le_of_lt P)
      grind
  · by_cases E : x<d
    · exact E
    · have W := mul_le_mul_of_nonneg_right (show d≤x by grind) (Std.le_of_lt P)
      grind

theorem denom_ge_one (t : F) : 1≤denom t := by
  have H := sq_nonneg (a:=t)
  rw [Semiring.pow_two] at H
  unfold denom
  grind

theorem coefficient_variation (t v : F) :
    (coefficient v-coefficient t)*(denom v*denom t)=(v-t)*(2*(v+t)) := by
  have A := coeff_eq v
  have B := coeff_eq t
  unfold denom at *
  grind

theorem perpendicular_variation (t v : F) :
    (perpendicular v-perpendicular t)*(denom v*denom t)=(v-t)*(2*(1-v*t)) := by
  have A := perp_eq v
  have B := perp_eq t
  unfold denom at *
  grind

theorem coord_cont (t e : F) (E : 0<e) :
    ∃ δ : F,0<δ∧∀ v,Close δ (v-t)→
      Close e (coefficient v-coefficient t)∧Close e (perpendicular v-perpendicular t) := by
  let m := mag t
  let K := 2*(2*m+1)+2*(1+(m+1)*m)
  have M := mag_spec t
  have K0 : 0<K := by
    have J : 0≤(m+1)*m := mul_nonneg (by grind) (by grind)
    unfold K
    grind
  obtain ⟨δ,D,D1,L⟩ := small_parameter e K E K0
  refine ⟨δ,D,?_⟩
  intro v V
  have H : -δ<v-t∧v-t<δ := V
  have Kprod : 0≤(m+1)*m := mul_nonneg (by grind) (by grind)
  have J : -K≤2*(v+t)∧2*(v+t)≤K := by unfold K; grind
  have T : Close (m+1) v := by unfold Close; grind
  have pt : -(m+1)*m≤v*t∧v*t≤(m+1)*m := by
    by_cases Q : 0≤t
    · have t0 : t≤m := by grind
      have x1 := mul_le_mul_of_nonneg_right (show -(m+1)≤v by unfold Close at T; grind) Q
      have x2 := mul_le_mul_of_nonneg_right (show v≤m+1 by unfold Close at T; grind) Q
      have x3 := mul_le_mul_of_nonneg_left t0 (show 0≤m+1 by grind)
      grind
    · have t0 : 0≤ -t := by grind
      have x1 := mul_le_mul_of_nonneg_right (show -(m+1)≤v by unfold Close at T; grind) t0
      have x2 := mul_le_mul_of_nonneg_right (show v≤m+1 by unfold Close at T; grind) t0
      have x3 := mul_le_mul_of_nonneg_left (show -t≤m by grind) (show 0≤m+1 by grind)
      grind
  have J' : -K≤2*(1-v*t)∧2*(1-v*t)≤K := by unfold K; grind
  have L1 := close_mono (Std.le_of_lt L) (close_times D K0 V J)
  have L2 := close_mono (Std.le_of_lt L) (close_times D K0 V J')
  rw [←coefficient_variation] at L1
  rw [←perpendicular_variation] at L2
  have Q : 1≤denom v*denom t := by
    have H := mul_le_mul_of_nonneg_right (denom_ge_one v) (show 0≤denom t by have := denom_pos t; grind)
    have I := denom_ge_one t
    grind
  exact ⟨close_div_products _ _ _ E Q L1,close_div_products _ _ _ E Q L2⟩

theorem stereo_cont (c u : Pt) (N : 0<norm u) (t e : F) (E : 0<e) :
    ∃ δ : F,0<δ∧∀ v,Close δ (v-t)→Near e (point c u t) (point c u v) := by
  let p := point c u t
  obtain ⟨d,D,C⟩ := frame_near c u (coordX c u p) (coordY c u p) e E
  have K : 0<norm u+1 := by grind
  obtain ⟨a,a0,_,A⟩ := small_parameter d (norm u+1) D K
  obtain ⟨δ,δ0,H⟩ := coord_cont t a a0
  refine ⟨δ,δ0,?_⟩
  intro v V
  let q := point c u v
  have ⟨H1,H2⟩ := H v V
  have X : -(norm u+1)≤norm u∧norm u≤norm u+1 := by grind
  have X1 := close_mono (Std.le_of_lt A) (close_times a0 K H1 X)
  have X2 := close_mono (Std.le_of_lt A) (close_times a0 K H2 X)
  have G1 := (point_coords c u t)
  have G2 := (point_coords c u v)
  have J : Close d (coordX c u q-coordX c u p) := by
    change Close d (coordX c u (point c u v)-coordX c u (point c u t))
    rw [G1.1,G2.1]
    have J : norm u*coefficient v-norm u*coefficient t=(coefficient v-coefficient t)*norm u := by grind
    rwa [J]
  have L : Close d (coordY c u q-coordY c u p) := by
    change Close d (coordY c u (point c u v)-coordY c u (point c u t))
    rw [G1.2,G2.2]
    have J : norm u*perpendicular v-norm u*perpendicular t=(perpendicular v-perpendicular t)*norm u := by grind
    rwa [J]
  have W := C _ _ J L
  rwa [frame_eq_point c u p N,frame_eq_point c u q N] at W

def Sector (c u : Pt) (t : F) (b : Bool) (p : Pt) : Prop :=
    norm (p-c)=norm u ∧ if b then 0<side (c+u) (point c u t) p else side (c+u) (point c u t) p<0

theorem side_parameter_iff (c u : Pt) (t v : F) (N : 0<norm u) :
    (0<side (c+u) (point c u t) (point c u v)↔v<t) ∧
    (side (c+u) (point c u t) (point c u v)<0↔t<v) := by
  have D := chord_side c u t v
  have A : 0<denom t*denom v := mul_pos (denom_pos t) (denom_pos v)
  have B : 0<4*norm u := mul_pos (by grind) N
  constructor
  · constructor
    · intro J
      have E := mul_pos J A
      rw [D] at E
      by_cases K : v<t
      · exact K
      · have Q := mul_le_mul_of_nonneg_left (show t-v≤0 by grind) (Std.le_of_lt B)
        rw [Semiring.mul_zero] at Q
        grind
    · intro J
      have E := mul_pos B (show 0<t-v by grind)
      rw [←D] at E
      by_cases K : 0<side (c+u) (point c u t) (point c u v)
      · exact K
      · have W := mul_le_mul_of_nonneg_right (show side (c+u) (point c u t) (point c u v)≤0 by grind) (Std.le_of_lt A)
        rw [Semiring.zero_mul] at W
        grind
  · constructor
    · intro J
      have E := mul_neg_of_neg_of_pos J A
      rw [D] at E
      by_cases K : t<v
      · exact K
      · have Q := mul_nonneg (Std.le_of_lt B) (show 0≤t-v by grind)
        grind
    · intro J
      have E := mul_neg_of_pos_of_neg B (show t-v<0 by grind)
      rw [←D] at E
      by_cases K : side (c+u) (point c u t) (point c u v)<0
      · exact K
      · have Q := mul_nonneg (show 0≤side (c+u) (point c u t) (point c u v) by grind) (Std.le_of_lt A)
        grind


theorem side_cont (a b p : Pt) (e : F) (E : 0<e) :
    ∃ δ : F,0<δ∧∀ q,Near δ p q→Close e (side a b q-side a b p) := by
  let K := mag ((b-a).re)+mag ((b-a).im)+1
  have Mr := mag_spec ((b-a).re)
  have Mi := mag_spec ((b-a).im)
  have K0 : 0<K := by unfold K; grind
  obtain ⟨δ,D,_,L⟩ := small_parameter e (K+K) E (by grind)
  refine ⟨δ,D,?_⟩
  intro q Q
  have A := close_times D K0 Q.2 (show -K≤(b-a).re∧(b-a).re≤K by unfold K; grind)
  have B := close_times D K0 Q.1 (show -K≤ -(b-a).im∧ -(b-a).im≤K by unfold K; grind)
  have X : side a b q-side a b p=
      (q.im-p.im)*(b-a).re+(q.re-p.re)*(-(b-a).im) := by
    unfold side SupportGeometry.det
    simp only [im_sub,re_sub]
    grind
  rw [X]
  exact close_mono (show δ*K+δ*K≤e by grind) (close_sum A B)

theorem side_pos_open (S : Pt→Prop) (a b : Pt) : OpenIn S (fun p=>0<side a b p) := by
  intro p _ H
  obtain ⟨δ,D,T⟩ := side_cont a b p _ H
  refine ⟨δ,D,fun q _ Q=>?_⟩
  have W := (T q Q).1
  grind

theorem side_neg_open (S : Pt→Prop) (a b : Pt) : OpenIn S (fun p=>side a b p<0) := by
  intro p _ H
  obtain ⟨δ,D,T⟩ := side_cont a b p _ (show 0< -side a b p by grind)
  refine ⟨δ,D,fun q _ Q=>?_⟩
  have W := (T q Q).2
  grind

theorem sector_connected (c u : Pt) (t : F) (b : Bool) (N : 0<norm u) :
    Connected (Sector c u t b) := by
  intro U V oU oV cover disj p q P Q Up Vq
  have notpole (p : Pt) (P : Sector c u t b p) : p≠c+u := by
    intro E
    rw [E] at P
    have G : side (c+u) (point c u t) (c+u)=0 := by
      unfold side SupportGeometry.det
      simp only [re_sub,im_sub]
      grind
    have H := P.2
    rw [G] at H
    cases b <;> grind
  obtain ⟨a,Ea⟩ := all_except_pole c u p N P.1 (notpole p P)
  obtain ⟨r,Er⟩ := all_except_pole c u q N Q.1 (notpole q Q)
  let f := fun x : F=>point c u ((1-x)*a+x*r)
  have Support (x : F) (X : CapIntervalConnected.Unit x) : Sector c u t b (f x) := by
    have P' := P.2
    have Q' := Q.2
    rw [←Ea] at P'
    rw [←Er] at Q'
    unfold CapIntervalConnected.Unit at X
    refine ⟨on_circle c u _,?_⟩
    change (if b then 0<side (c+u) (point c u t) (point c u ((1-x)*a+x*r))
      else side (c+u) (point c u t) (point c u ((1-x)*a+x*r))<0)
    cases b
    · have A := (side_parameter_iff c u t a N).2.mp P'
      have B := (side_parameter_iff c u t r N).2.mp Q'
      change side (c+u) (point c u t) (point c u ((1-x)*a+x*r))<0
      apply (side_parameter_iff c u t _ N).2.mpr
      by_cases X0 : x=1
      · rw [X0]; grind
      · have H := mul_lt_mul_of_pos_left A (show 0<1-x by grind)
        have J := mul_le_mul_of_nonneg_left (Std.le_of_lt B) X.1
        grind
    · have A := (side_parameter_iff c u t a N).1.mp P'
      have B := (side_parameter_iff c u t r N).1.mp Q'
      change 0<side (c+u) (point c u t) (point c u ((1-x)*a+x*r))
      apply (side_parameter_iff c u t _ N).1.mpr
      by_cases X0 : x=1
      · rw [X0]; grind
      · have H := mul_lt_mul_of_pos_left A (show 0<1-x by grind)
        have J := mul_le_mul_of_nonneg_left (Std.le_of_lt B) X.1
        grind
  have pull (W : Pt→Prop) (H : OpenIn (Sector c u t b) W) :
      Open01 (fun s=>W (f s)) := by
    intro s S Q
    obtain ⟨e,E,L⟩ := H _ (Support s S) Q
    obtain ⟨δ,D,Y⟩ := stereo_cont c u N ((1-s)*a+s*r) e E
    let K := mag (r-a)+1
    have T := mag_spec (r-a)
    have K0 : 0<K := by unfold K; grind
    obtain ⟨d,d0,_,Z⟩ := small_parameter δ K D K0
    refine ⟨d,d0,?_⟩
    intro w W' J
    apply L _ (Support w W')
    apply Y
    have E : (1-w)*a+w*r-((1-s)*a+s*r)=(w-s)*(r-a) := by grind
    rw [E]
    exact close_mono (Std.le_of_lt Z) (close_times d0 K0 J (by unfold K; grind))
  have f0 : f 0=p := by
    unfold f
    have T : (1-(0:F))*a+0*r=a := by grind
    rwa [T]
  have f1 : f 1=q := by
    unfold f
    have T : (1-(1:F))*a+1*r=r := by grind
    rwa [T]
  exact interval01_connected _ _ (pull U oU) (pull V oV)
    (fun x X=>cover _ (Support x X)) (fun x X=>disj _ (Support x X))
    (f0.symm ▸ Up) (f1.symm ▸ Vq)

end A359009.CircularArcConnected
