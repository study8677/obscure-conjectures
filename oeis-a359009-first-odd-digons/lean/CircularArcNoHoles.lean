import CircularArcConnected

namespace A359009.CircularArcNoHoles
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open Field.IsOrdered A359009.RadicalPower A359009.ChordSeparation CapAlgebra
open CapLocalContinuity CapIntervalConnected CapConnected CircularStereographic CircularArcConnected

abbrev F := Completion
abbrev Pt := ComplexPair F

theorem local_coordX (c u p : Pt) (e : F) (E : 0<e) :
    ∃ δ : F,0<δ∧∀ q,Near δ p q→Close e (coordX c u q-coordX c u p) := by
  let K := mag u.re+mag u.im+1
  have A := mag_spec u.re
  have B := mag_spec u.im
  have K0 : 0<K := by unfold K; grind
  obtain ⟨δ,D,_,L⟩ := small_parameter e (K+K) E (by grind)
  refine ⟨δ,D,?_⟩
  intro q Q
  have X := close_times D K0 Q.1 (show -K≤u.re∧u.re≤K by unfold K; grind)
  have Y := close_times D K0 Q.2 (show -K≤u.im∧u.im≤K by unfold K; grind)
  have H : coordX c u q-coordX c u p=(q.re-p.re)*u.re+(q.im-p.im)*u.im := by
    unfold coordX
    simp only [dot_formula,re_sub,im_sub]
    grind
  rw [H]
  exact close_mono (show δ*K+δ*K≤e by grind) (close_sum X Y)

theorem pole_not_in_closure (S : Pt→Prop) (c u : Pt) (N : 0<norm u) (m : F) (_M : 0≤m)
    (param : ∀ p,S p→∃ v,point c u v=p∧-m≤v∧v≤m) : ¬Closure S (c+u) := by
  let d := norm u*(denom m)⁻¹
  have D : 0<d := mul_pos N (inv_pos_iff.mpr (denom_pos m))
  have DE : denom m*(denom m)⁻¹=1 := Field.mul_inv_cancel (by have := denom_pos m; grind)
  have W : d*denom m=norm u := by unfold d; grind
  obtain ⟨δ,δ0,V⟩ := local_coordX c u (c+u) d D
  intro Pole
  obtain ⟨p,Q,X⟩ := Pole δ δ0
  obtain ⟨v,rfl,A,B⟩ := param p Q
  have E : denom v≤denom m := by
    have a : 0≤(m-v)*(m+v) := mul_nonneg (by grind) (by grind)
    unfold denom
    grind
  have Y := (point_coords c u v).1
  have L : coordX c u (c+u)=norm u := by
    unfold coordX norm OrderedCircle.normSq
    simp only [dot_formula,re_sub,im_sub,re_add,im_add]
    grind
  have Y' := (V (point c u v) X).1
  rw [Y,L] at Y'
  have C : 0<norm u-norm u*coefficient v := by
    have D := denom_pos v
    have E := coeff_eq v
    have F : 0<1-coefficient v := by
      by_cases H : coefficient v<1
      · grind
      · have G := mul_nonneg (show 0≤coefficient v-1 by grind) (Std.le_of_lt D)
        grind
    have T := mul_pos N F
    grind
  have D' : (norm u-norm u*coefficient v)*denom v=2*norm u := by
    have E := coeff_eq v
    grind
  have X' := mul_le_mul_of_nonneg_left E (Std.le_of_lt C)
  have A' : norm u-norm u*coefficient v<d := by grind
  have B' := mul_lt_mul_of_pos_right A' (denom_pos m)
  grind

theorem side_sign_rigid_pos (S : Pt→Prop) (C : Connected S) (a b x y : Pt)
    (NZ : ∀ p,S p→side a b p≠0) (X : S x) (Y : S y) (H : 0<side a b x) :
    0<side a b y := by
  by_cases E : 0<side a b y
  · exact E
  · have W := NZ y Y
    have B : side a b y<0 := by grind
    have Cov (p : Pt) (P : S p) : 0<side a b p∨side a b p<0 := by have := NZ p P; grind
    exact False.elim (C _ _ (side_pos_open S a b) (side_neg_open S a b) Cov
      (fun _ _ X Y=>by grind) _ _ X Y H B)

theorem side_sign_rigid_neg (S : Pt→Prop) (C : Connected S) (a b x y : Pt)
    (NZ : ∀ p,S p→side a b p≠0) (X : S x) (Y : S y) (H : side a b x<0) :
    side a b y<0 := by
  by_cases E : side a b y<0
  · exact E
  · have W := NZ y Y
    have B : 0<side a b y := by grind
    have T := side_sign_rigid_pos S C a b y x NZ Y X B
    grind

theorem sector_no_holes (S : Pt→Prop) (c u : Pt) (t : F) (b : Bool) (N : 0<norm u)
    (C : Connected S) (Sub : ∀ p,S p→Sector c u t b p)
    (X : Closure S (c+u)) (Y : Closure S (point c u t)) :
    ∀ p : Pt,Sector c u t b p→S p := by
  intro z Z
  by_cases H : S z
  · exact H
  · have side_pole (w : Pt) : side (c+u) w (c+u)=0 := by
      unfold side SupportGeometry.det
      simp only [re_sub,im_sub]
      grind
    have notpole (p : Pt) (P : Sector c u t b p) : p≠c+u := by
      intro E
      rw [E] at P
      have W := P.2
      rw [side_pole] at W
      cases b <;> grind
    obtain ⟨w,rfl⟩ := all_except_pole c u z N Z.1 (notpole z Z)
    have represent (p : Pt) (P : S p) : ∃ v : F,point c u v=p :=
      all_except_pole c u p N (Sub p P).1 (notpole p (Sub p P))
    have NZ (p : Pt) (P : S p) : side (c+u) (point c u w) p≠0 := by
      intro K
      obtain ⟨v,rfl⟩ := represent p P
      have L := chord_side c u w v
      rw [K,Semiring.zero_mul] at L
      have N' : 0<4*norm u := mul_pos (by grind) N
      have E : w=v := by grind
      exact H (E.symm ▸ P)
    let m := mag t+mag w
    have m0 : 0≤m := by have := mag_spec t; have := mag_spec w; unfold m; grind
    have T := mag_spec t
    have W := mag_spec w
    exfalso
    apply pole_not_in_closure S c u N m m0 _ X
    cases b
    · have Z' : t<w := (side_parameter_iff c u t w N).2.mp Z.2
      have H' : 0<side (c+u) (point c u w) (point c u t) :=
        (side_parameter_iff c u w t N).1.mpr Z'
      obtain ⟨δ,E,G⟩ := side_pos_open (fun _=>True) (c+u) (point c u w) (point c u t) trivial H'
      obtain ⟨q,Q,L⟩ := Y δ E
      have Sign := G q trivial L
      intro p P
      obtain ⟨v,rfl⟩ := represent p P
      have A := (side_parameter_iff c u t v N).2.mp (Sub _ P).2
      have B := (side_parameter_iff c u w v N).1.mp
        (side_sign_rigid_pos S C _ _ q _ NZ Q P Sign)
      exact ⟨v,rfl,by unfold m; grind,by unfold m; grind⟩
    · have Z' : w<t := (side_parameter_iff c u t w N).1.mp Z.2
      have H' : side (c+u) (point c u w) (point c u t)<0 :=
        (side_parameter_iff c u w t N).2.mpr Z'
      obtain ⟨δ,E,G⟩ := side_neg_open (fun _=>True) (c+u) (point c u w) (point c u t) trivial H'
      obtain ⟨q,Q,L⟩ := Y δ E
      have Sign := G q trivial L
      intro p P
      obtain ⟨v,rfl⟩ := represent p P
      have A := (side_parameter_iff c u t v N).1.mp (Sub _ P).2
      have B := (side_parameter_iff c u w v N).2.mp
        (side_sign_rigid_neg S C _ _ q _ NZ Q P Sign)
      exact ⟨v,rfl,by unfold m; grind,by unfold m; grind⟩

end A359009.CircularArcNoHoles
