import CapFiniteNeighbors
import CapStereoIntervals

namespace A359009.CapEdgeInterval235
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open ChordSeparation RadicalPower CapConnected CapArrangement CapArrangementIso CapEdgeObstruction
open CapSingularFinite CapStereoIntervals CapFiniteNeighbors CircularStereographic CircularArcConnected CircularArcNoHoles CircularEdgeObstruction

abbrev F := Completion
abbrev Pt := ComplexPair F

def SameGap (T : List F) (x t : F) : Prop :=
  ∀ v∈T,(v<x→v<t)∧(x<v→t<v)

theorem blend_below (a b v t : F) (T : CapIntervalConnected.Unit t) (A : a<v) (B : b<v) :
    (1-t)*a+t*b<v := by
  by_cases E : t=1
  · rw [E]; grind
  · have L := mul_lt_mul_of_pos_left A (show 0<1-t by have := T.2; grind)
    have R := mul_le_mul_of_nonneg_left (Std.le_of_lt B) T.1
    grind

theorem blend_above (a b v t : F) (T : CapIntervalConnected.Unit t) (A : v<a) (B : v<b) :
    v<(1-t)*a+t*b := by
  by_cases E : t=1
  · rw [E]; grind
  · have L := mul_lt_mul_of_pos_left A (show 0<1-t by have := T.2; grind)
    have R := mul_le_mul_of_nonneg_left (Std.le_of_lt B) T.1
    grind

theorem gap_convex (T : List F) (x : F) : ConvexParameter (SameGap T x) := by
  intro a b A B t W v V
  exact ⟨fun H=>blend_above _ _ _ _ W ((A v V).1 H) ((B v V).1 H),
    fun H=>blend_below _ _ _ _ W ((A v V).2 H) ((B v V).2 H)⟩

theorem regular_cannot_be_singular {P : Nat→Pt} {p : Pt} (A : Regular P p) :
    ¬SingularAt P p := by
  intro S
  obtain ⟨k,K,l,L,N,X,Y⟩ := S
  exact existing_zero_only A K L X N.symm Y

theorem edge_is_parameter_gap (P : Nat→Pt) (k : Label) (K : k∈labels)
    (p a : Pt) (A : Regular P a) (Z : pw P k a=0)
    (B : SingularAt P p) (P0 : pw P k p=0) (R : 0<norm (P k.2-P k.1))
    (T : List F) (Tape : ∀ t,t∈T↔SingularAt P (point (P k.1+P k.2) (p-(P k.1+P k.2)) t)) :
    ∃ x : F, x∉T ∧
      Component (Regular P) a=ParamArc (P k.1+P k.2) (p-(P k.1+P k.2)) (SameGap T x) := by
  let c := P k.1+P k.2
  let u := p-c
  have pe : c+u=p := by unfold u; grind
  let r := norm (P k.2-P k.1)
  have pn : norm u=r := radial_eq _ _ _ P0
  have N : 0<norm u := by rw [pn]; exact R
  have on (z : Pt) (Q : pw P k z=0) : norm (z-c)=norm u := by
    rw [pn]
    exact radial_eq _ _ _ Q
  have an : a≠c+u := fun E=>regular_cannot_be_singular A (E.symm ▸ (pe.symm ▸ B))
  obtain ⟨x,ax⟩ := all_except_pole c u a N (on a Z) an
  have X : x∉T := by
    intro J
    exact regular_cannot_be_singular A (ax ▸ (Tape x).mp J)
  refine ⟨x,X,funext (fun q=>propext ⟨?_,?_⟩)⟩
  · intro E
    have Q := component_sub E
    have Qne : q≠c+u := fun H=>regular_cannot_be_singular Q (H.symm ▸ (pe.symm ▸ B))
    have Qk := edge_zero_label a q A k K Z E
    obtain ⟨t,tq⟩ := all_except_pole c u q N (on q Qk) Qne
    refine ⟨t,?_,tq⟩
    intro v V
    have Ref (z : Pt) (G : Component (Regular P) a z) : side (c+u) (point c u v) z≠0 := by
      intro I
      have Zn := on z (edge_zero_label a z A k K Z G)
      have pj : norm (c+u-c)=norm u := by
        rw [show c+u-c=u by grind]
      rcases secant_at_most_two c _ _ z (norm u) pj (on_circle c u v) Zn
          (fun H=>not_pole c u v N H.symm) I with E|E
      · exact regular_cannot_be_singular (component_sub G) (E.symm ▸ (pe.symm ▸ B))
      · exact regular_cannot_be_singular (component_sub G) (E.symm ▸ (Tape v).mp V)
    have D := connected_component (Regular P) a
    have As := CapLiteral235.regular_self P a A
    constructor
    · intro VX
      have T' : side (c+u) (point c u v) a<0 := by
        rw [←ax]
        exact (side_parameter_iff c u v x N).2.mpr VX
      have F := side_sign_rigid_neg _ D (c+u) (point c u v) a q Ref As E T'
      rw [←tq] at F
      exact (side_parameter_iff c u v t N).2.mp F
    · intro XV
      have T' : 0<side (c+u) (point c u v) a := by
        rw [←ax]
        exact (side_parameter_iff c u v x N).1.mpr XV
      have F := side_sign_rigid_pos _ D (c+u) (point c u v) a q Ref As E T'
      rw [←tq] at F
      exact (side_parameter_iff c u v t N).1.mp F
  · intro H
    have Sub (z : Pt) (J : ParamArc c u (SameGap T x) z) : Regular P z := by
      obtain ⟨t,V,rfl⟩ := J
      have Zero : pw P k (point c u t)=0 := by
        have Cz := (on_circle c u t).trans pn
        unfold pw
        rw [CapAlgebra.power_identity]
        change norm (point c u t-c)-r=0
        grind
      have NotAway : ¬Away P (point c u t) := fun F=>(away_labels P _).mp F k K Zero
      rcases regular_or_singular P _ NotAway with R|S
      · exact R
      · have J := (Tape t).mpr S
        have HX := V t J
        have Y : x=t := by grind
        exact False.elim (X (Y.symm ▸ J))
    exact ⟨ParamArc c u (SameGap T x),⟨x,fun _ _=>⟨id,id⟩,ax⟩,H,Sub,param_connected c u N _ (gap_convex T x)⟩

end A359009.CapEdgeInterval235
