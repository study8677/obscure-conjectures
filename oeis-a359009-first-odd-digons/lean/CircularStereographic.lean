import CapCandidateNormalize
import CapArcConnected

namespace A359009.CircularStereographic
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier SupportGeometry UnlabelledChords
open Field.IsOrdered A359009.RadicalPower A359009.ChordSeparation CapAlgebra CapCorners
open CapLocalContinuity CapIntervalConnected

abbrev F := Completion
abbrev Pt := ComplexPair F

def denom (t : F) : F := 1+t*t
noncomputable def coefficient (t : F) : F := (t*t-1)*(denom t)⁻¹
noncomputable def perpendicular (t : F) : F := (2*t)*(denom t)⁻¹
noncomputable def point (c u : Pt) (t : F) : Pt := c+(real (coefficient t)*u+real (perpendicular t)*quarter u)

theorem denom_pos (t : F) : 0<denom t := by
  have H := sq_nonneg (a:=t)
  rw [Semiring.pow_two] at H
  unfold denom
  grind

theorem coeff_eq (t : F) : (coefficient t-1)*denom t= -2 := by
  have H : denom t*(denom t)⁻¹=1 := Field.mul_inv_cancel (by have := denom_pos t; grind)
  unfold coefficient denom at *
  grind

theorem perp_eq (t : F) : perpendicular t*denom t=2*t := by
  have H : denom t*(denom t)⁻¹=1 := Field.mul_inv_cancel (by have := denom_pos t; grind)
  unfold perpendicular
  grind

theorem coeff_unit (t : F) : coefficient t*coefficient t+perpendicular t*perpendicular t=1 := by
  have X := coeff_eq t
  have Y := perp_eq t
  have A : denom t*(denom t)⁻¹=1 := Field.mul_inv_cancel (by have := denom_pos t; grind)
  have B : coefficient t*denom t=t*t-1 := by unfold denom at X ⊢; grind
  have C : (coefficient t*coefficient t+perpendicular t*perpendicular t)*(denom t*denom t)
      = (coefficient t*denom t)*(coefficient t*denom t)+(perpendicular t*denom t)*(perpendicular t*denom t) := by grind
  rw [B,Y] at C
  have D : (t*t-1)*(t*t-1)+2*t*(2*t)=denom t*denom t := by unfold denom; grind
  rw [D] at C
  have E := congrArg (fun x : F=>x*((denom t)⁻¹*(denom t)⁻¹)) C
  grind

theorem on_circle (c u : Pt) (t : F) : norm (point c u t-c)=norm u := by
  have E := coeff_unit t
  unfold point norm OrderedCircle.normSq at *
  simp only [re_sub,im_sub,re_add,im_add,real_mul,quarter]
  grind

theorem point_coords (c u : Pt) (t : F) :
    coordX c u (point c u t)=norm u*coefficient t ∧
    coordY c u (point c u t)=norm u*perpendicular t := by
  unfold point coordX coordY norm OrderedCircle.normSq
  simp only [dot_formula,re_sub,im_sub,re_add,im_add,real_mul,quarter]
  constructor <;> grind

theorem not_pole (c u : Pt) (t : F) (N : 0<norm u) : point c u t≠c+u := by
  intro E
  have X := (point_coords c u t).1
  rw [E] at X
  have L : coordX c u (c+u)=norm u := by
    unfold coordX norm OrderedCircle.normSq
    simp only [dot_formula,re_sub,im_sub,re_add,im_add]
    grind
  rw [L] at X
  have D : norm u*(norm u)⁻¹=1 := Field.mul_inv_cancel (by grind)
  have K := congrArg (fun w : F=>w*(norm u)⁻¹) X
  have H := coeff_eq t
  grind

theorem pole_dot_strict (c u x : Pt) (_N : 0<norm u) (X : norm (x-c)=norm u)
    (H : x≠c+u) : coordX c u x<norm u := by
  have P : 0<norm ((x-c)-u) := norm_pos_of_ne_zero _ (by intro E; exact H (by grind))
  unfold norm OrderedCircle.normSq coordX at *
  simp only [dot_formula,re_sub,im_sub] at *
  grind

theorem coordinate_id (N X Y : F) (H : 0<N-X) (Q : X*X+Y*Y=N*N) :
    let t := Y*(N-X)⁻¹
    X=N*coefficient t∧Y=N*perpendicular t := by
  let t := Y*(N-X)⁻¹
  change X=N*coefficient t∧Y=N*perpendicular t
  have I : (N-X)*(N-X)⁻¹=1 := Field.mul_inv_cancel (by grind)
  have V : t*(N-X)=Y := by unfold t; grind
  have U : t*t*(N-X)=N+X := by
    have E : t*t*(N-X)*(N-X)=(N+X)*(N-X) := by grind
    have D := congrArg (fun x : F=>x*(N-X)⁻¹) E
    grind
  have D : denom t*(N-X)=2*N := by unfold denom; grind
  have A : X*denom t=N*(t*t-1) := by
    have E : (X*denom t)*(N-X)=(N*(t*t-1))*(N-X) := by grind
    have Q := congrArg (fun x : F=>x*(N-X)⁻¹) E
    grind
  have B : Y*denom t=N*(2*t) := by grind
  have E : denom t*(denom t)⁻¹=1 := Field.mul_inv_cancel (by have := denom_pos t; grind)
  have A1 := congrArg (fun w : F=>w*(denom t)⁻¹) A
  have B1 := congrArg (fun w : F=>w*(denom t)⁻¹) B
  unfold coefficient perpendicular
  exact ⟨by grind,by grind⟩

theorem all_except_pole (c u x : Pt) (N : 0<norm u) (X : norm (x-c)=norm u) (H : x≠c+u) :
    ∃ t : F,point c u t=x := by
  let A := coordX c u x
  let B := coordY c u x
  have I : 0<norm u-A := by have := pole_dot_strict c u x N X H; grind
  have Q := projection_identity (x-c) u
  change A*A+B*B=norm u*norm (x-c) at Q
  rw [X] at Q
  let t := B*(norm u-A)⁻¹
  obtain ⟨G,J⟩ := coordinate_id (norm u) A B I Q
  obtain ⟨K,L⟩ := point_coords c u t
  refine ⟨t,CapArcGraph.frame_injective_at c u _ _ N ?_ ?_⟩
  · exact K.trans G.symm
  · exact L.trans J.symm

theorem chord_side (c u : Pt) (t v : F) :
    side (c+u) (point c u t) (point c u v)*(denom t*denom v)=4*norm u*(t-v) := by
  have A := coeff_eq t
  have B := coeff_eq v
  have C := perp_eq t
  have D := perp_eq v
  unfold side point norm OrderedCircle.normSq det
  simp only [real_mul,re_sub,re_add,im_sub,im_add,quarter]
  grind

end A359009.CircularStereographic
