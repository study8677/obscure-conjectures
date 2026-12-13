import CapEdgeCornerExact
import CapPuncturedLink

namespace A359009.CapGapSmallLink
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open RadicalPower CapConnected CapLocalContinuity CapStereoIntervals CapFiniteNeighbors CapEdgeInterval235
open CircularStereographic CircularArcConnected CapEdgeCornerExact CapTopoIso CapIntervalConnected

abbrev F := Completion
abbrev Pt := ComplexPair F

theorem distance_from_pole (c u : Pt) (t : F) :
    norm (point c u t-(c+u))*denom t=4*norm u := by
  have Eq : point c u t-(c+u)=real (coefficient t-1)*u+real (perpendicular t)*quarter u := by
    unfold point
    apply ComplexPair.ext <;> simp only [re_sub,im_sub,re_add,im_add,real_mul,quarter] <;> grind
  rw [Eq]
  have G : norm (real (coefficient t-1)*u+real (perpendicular t)*quarter u)=
      ((coefficient t-1)*(coefficient t-1)+perpendicular t*perpendicular t)*norm u := by
    unfold norm OrderedCircle.normSq
    simp only [re_add,im_add,real_mul,quarter]
    grind
  rw [G]
  have C := coeff_unit t
  have D := coeff_eq t
  have E : (coefficient t-1)*(coefficient t-1)+perpendicular t*perpendicular t =
      -2*(coefficient t-1) := by grind
  rw [E]
  grind

theorem pole_distance_same_parameter (c u : Pt) (N : 0<norm u) (a b : F)
    (D : norm (point c u a-(c+u))=norm (point c u b-(c+u))) :
    a=b∨a= -b := by
  have H := distance_from_pole c u a
  have J := distance_from_pole c u b
  rw [D] at H
  have Q : 0<norm (point c u b-(c+u)) := norm_pos_of_ne_zero _
    (fun E=>not_pole c u b N (by grind))
  have Eq : norm (point c u b-(c+u))*(denom a-denom b)=0 := by grind
  have DenEq : denom a=denom b := by
    have M := Field.mul_inv_cancel (a:=norm (point c u b-(c+u))) (by grind)
    have Z := congrArg (fun t : F=>((norm (point c u b-(c+u)))⁻¹)*t) Eq
    grind
  unfold denom at DenEq
  have G : (a-b)*(a+b)=0 := by grind
  by_cases E : a=b
  · exact Or.inl E
  · have M := Field.mul_inv_cancel (a:=a-b) (by grind)
    have Z := congrArg (fun t : F=>(a-b)⁻¹*t) G
    right
    grind

theorem small_link_meets_gap_once (c u : Pt) (N : 0<norm u) (T : List F) (Has : ∃ t,t∈T)
    (x : F) (X : x∉T) (C : Closure (ParamArc c u (SameGap T x)) (c+u)) (e : F) (E : 0<e) :
    ∃ z, ParamArc c u (SameGap T x) z ∧ Near (e/2) (c+u) z ∧
      0<norm (z-(c+u)) ∧ norm (z-(c+u))<e*e ∧
      (∀ w,ParamArc c u (SameGap T x) w→norm (w-(c+u))=norm (z-(c+u))→w=z) := by
  obtain ⟨δ,δ0,Approx⟩ := pole_approx c u (e/2) (by grind)
  rcases nearest_left T x with ⟨a,A,Ax,Max⟩|NoL <;> rcases nearest_right T x with ⟨b,B,Xb,Min⟩|NoR
  · exact False.elim (bounded_gap_not_pole c u N T x a b A B Ax Xb C)
  · let t := δ+mag a+mag x+1
    have Fa := mag_spec a
    have Fx := mag_spec x
    have Xt : x<t := by unfold t; grind
    have Y : δ<t := by unfold t; grind
    have G : -t<a := by unfold t; grind
    have Z : SameGap T x t := by
      intro v V
      have H := NoR v V
      exact ⟨fun L=>by grind,fun R=>False.elim (by grind)⟩
    have CloseT := Approx t (Or.inl Y)
    have R := norm_pos_of_ne_zero (point c u t-(c+u)) (fun H=>not_pole c u t N (by grind))
    refine ⟨point c u t,⟨t,Z,rfl⟩,CloseT,R,near_square_half e E _ _ CloseT,?_⟩
    rintro _ ⟨v,V,rfl⟩ D
    rcases pole_distance_same_parameter c u N v t D with Eq|Eq
    · rw [Eq]
    · have L := (V a A).1 Ax
      grind
  · let t := -(δ+mag b+mag x+1)
    have Fb := mag_spec b
    have Fx := mag_spec x
    have Xt : t<x := by unfold t; grind
    have Y : t< -δ := by unfold t; grind
    have G : b< -t := by unfold t; grind
    have Z : SameGap T x t := by
      intro v V
      have H := NoL v V
      exact ⟨fun L=>False.elim (by grind),fun R=>by grind⟩
    have CloseT := Approx t (Or.inr Y)
    have R := norm_pos_of_ne_zero (point c u t-(c+u)) (fun H=>not_pole c u t N (by grind))
    refine ⟨point c u t,⟨t,Z,rfl⟩,CloseT,R,near_square_half e E _ _ CloseT,?_⟩
    rintro _ ⟨v,V,rfl⟩ D
    rcases pole_distance_same_parameter c u N v t D with Eq|Eq
    · rw [Eq]
    · have L := (V b B).2 Xb
      grind
  · obtain ⟨a,A⟩ := Has
    have T' : a=x := by have := NoL a A; have := NoR a A; grind
    exact False.elim (X (T' ▸ A))

end A359009.CapGapSmallLink
