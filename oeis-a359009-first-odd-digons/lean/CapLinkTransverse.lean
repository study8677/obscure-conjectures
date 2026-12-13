import CapGapSmallLink
import ChordSeparation

namespace A359009.CapLinkTransverse
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open RadicalPower CapConnected CapLocalContinuity CapIntervalConnected CapTopoIso CircularStereographic CircularArcConnected
open ChordSeparation CapAlgebra

abbrev F := Completion
abbrev Pt := ComplexPair F

theorem re_neg (a : Pt) : (-a).re= -a.re := rfl
theorem im_neg (a : Pt) : (-a).im= -a.im := rfl

theorem dot_quarter_left (d n : Pt) : dot (quarter d) n=SupportGeometry.det d n := by
  rw [dot_symm]
  exact SharedAnchorSigns.dot_quarter_det _ _

theorem link_orthogonal_nonzero (c p z : Pt) (r : F)
    (P : norm (p-c)=r) (Z : norm (z-c)=r)
    (D : 0<norm (z-p)) (U : norm (z-p)<4*r) :
    dot (quarter (z-p)) (p-c)≠0 := by
  let d := z-p
  let n := p-c
  have Eq : d+n=z-c := by unfold d n; grind
  have G := norm_add d n
  rw [Eq,Z] at G
  have J : norm n=r := P
  rw [J] at G
  have H : norm d+2*dot d n=0 := by grind
  intro T
  have K := dot_sq_decomp n d
  rw [dot_symm n d,dot_symm n (quarter d)] at K
  change dot (quarter d) n=0 at T
  rw [T,J] at K
  have W : norm d*(norm d-4*r)=0 := by grind
  have D' : 0<norm d := D
  have U' : norm d<4*r := U
  have X := mul_neg_of_pos_of_neg D' (show norm d-4*r<0 by grind)
  grind

theorem link_expression (c p z : Pt) (r t : F)
    (P : norm (p-c)=r) (Z : norm (z-c)=r) :
    (norm (point p (-(z-p)) t-c)-r)*denom t =
      (-4)*t*(t*dot (z-p) (p-c)+dot (quarter (z-p)) (p-c)) := by
  let d := z-p
  let n := p-c
  let q := point p (-d) t
  change (norm (q-c)-r)*denom t= (-4)*t*(t*dot d n+dot (quarter d) n)
  have Eq : d+n=z-c := by unfold d n; grind
  have G := norm_add d n
  rw [Eq,Z] at G
  have J : norm n=r := P
  rw [J] at G
  have H : norm d+2*dot d n=0 := by grind
  have E : q-c=(q-p)+n := by unfold n; grind
  have L := on_circle p (-d) t
  change norm (q-p)=norm (-d) at L
  have Ln : norm (-d)=norm d := by
    unfold norm OrderedCircle.normSq
    simp only [re_neg,im_neg]
    grind
  rw [Ln] at L
  have Dq : dot (q-p) n= -(coefficient t)*dot d n-(perpendicular t)*dot (quarter d) n := by
    unfold q point
    simp only [dot_formula,re_sub,im_sub,re_add,im_add,real_mul,quarter,re_neg,im_neg]
    grind
  rw [E,norm_add,L,J,Dq]
  have Co := coeff_eq t
  have Pe := perp_eq t
  unfold denom at Co Pe ⊢
  grind

theorem link_zero_param (p z : Pt) : point p (-(z-p)) 0=z := by
  have D : denom (0:F)=1 := by unfold denom; grind
  have I : (1:F)⁻¹=1 := by
    have E := Field.mul_inv_cancel (a:=(1:F)) (by grind)
    grind
  unfold point coefficient perpendicular
  rw [D,I]
  apply ComplexPair.ext
  · simp only [re_add,re_neg,re_sub,real_mul,quarter]
    grind
  · simp only [im_add,im_neg,im_sub,real_mul,quarter]
    grind

theorem link_crossing_arbitrarily_near (c p z : Pt) (r e : F)
    (P : norm (p-c)=r) (Z : norm (z-c)=r) (D : 0<norm (z-p)) (U : norm (z-p)<4*r)
    (E : 0<e) :
    ∃ a b, Near e z a∧Near e z b∧
      norm (a-p)=norm (z-p)∧norm (b-p)=norm (z-p)∧norm (a-c)<r∧r<norm (b-c) := by
  classical
  let d := z-p
  let n := p-c
  let A := dot d n
  let B := dot (quarter d) n
  have B0 : B≠0 := link_orthogonal_nonzero c p z r P Z D U
  have U0 : 0<norm (-d) := by
    unfold norm OrderedCircle.normSq at D ⊢
    simp only [re_neg,im_neg]
    change 0<d.re*d.re+d.im*d.im at D
    grind
  obtain ⟨δ,δ0,Q⟩ := stereo_cont p (-d) U0 0 e E
  let K := mag A+1
  have KA := mag_spec A
  have KP : 0<K := by unfold K; grind
  have mP : 0<mag B := by unfold mag; split <;> grind
  obtain ⟨s,s0,_,Ls⟩ := small_parameter (mag B) K mP KP
  let t := if h : s<δ then s else δ/2
  have t0 : 0<t := by unfold t; split <;> grind
  have tδ : t<δ := by unfold t; split <;> grind
  have ts : t≤s := by unfold t; split <;> grind
  have Sm : t*K<mag B := by have := mul_le_mul_of_nonneg_right ts (Std.le_of_lt KP); grind
  have P1 : Near e z (point p (-d) t) := by
    have W := Q t (by unfold Close; grind)
    rwa [link_zero_param] at W
  have P2 : Near e z (point p (-d) (-t)) := by
    have W := Q (-t) (by unfold Close; grind)
    rwa [link_zero_param] at W
  have Ln : norm (-d)=norm d := by
    unfold norm OrderedCircle.normSq
    simp only [re_neg,im_neg]
    grind
  have Cir (v : F) : norm (point p (-d) v-p)=norm d := (on_circle p (-d) v).trans Ln
  have Lp := link_expression c p z r t P Z
  have Lm := link_expression c p z r (-t) P Z
  change (norm (point p (-d) t-c)-r)*denom t=(-4)*t*(t*A+B) at Lp
  change (norm (point p (-d) (-t)-c)-r)*denom (-t)=(-4)*(-t)*((-t)*A+B) at Lm
  have A1 := mul_le_mul_of_nonneg_left (show A≤K by unfold K; grind) (Std.le_of_lt t0)
  have A2 := mul_le_mul_of_nonneg_left (show -K≤A by unfold K; grind) (Std.le_of_lt t0)
  have Dp := denom_pos t
  have Dm := denom_pos (-t)
  have Fn : (-4:F)*t<0 := mul_neg_of_neg_of_pos (by grind) t0
  have Fp : 0<(-4:F)*(-t) := mul_pos_of_neg_of_neg (by grind) (by grind)
  by_cases S : 0<B
  · have Mag : mag B=B := by unfold mag; split <;> grind
    rw [Mag] at Sm
    have Neg := mul_neg_of_neg_of_pos Fn (show 0<t*A+B by grind)
    have Pos := mul_pos Fp (show 0<(-t)*A+B by grind)
    refine ⟨point p (-d) t,point p (-d) (-t),P1,P2,Cir t,Cir (-t),?_,?_⟩
    · by_cases H : norm (point p (-d) t-c)<r
      · exact H
      · have X := mul_nonneg (show 0≤norm (point p (-d) t-c)-r by grind) (Std.le_of_lt Dp)
        grind
    · by_cases H : r<norm (point p (-d) (-t)-c)
      · exact H
      · have X := mul_le_mul_of_nonneg_right (show norm (point p (-d) (-t)-c)-r≤0 by grind) (Std.le_of_lt Dm)
        grind
  · have Mag : mag B= -B := by unfold mag; split <;> grind
    rw [Mag] at Sm
    have Pos := mul_pos_of_neg_of_neg Fn (show t*A+B<0 by grind)
    have Neg := mul_neg_of_pos_of_neg Fp (show (-t)*A+B<0 by grind)
    refine ⟨point p (-d) (-t),point p (-d) t,P2,P1,Cir (-t),Cir t,?_,?_⟩
    · by_cases H : norm (point p (-d) (-t)-c)<r
      · exact H
      · have X := mul_nonneg (show 0≤norm (point p (-d) (-t)-c)-r by grind) (Std.le_of_lt Dm)
        grind
    · by_cases H : r<norm (point p (-d) t-c)
      · exact H
      · have X := mul_le_mul_of_nonneg_right (show norm (point p (-d) t-c)-r≤0 by grind) (Std.le_of_lt Dp)
        grind

end A359009.CapLinkTransverse
