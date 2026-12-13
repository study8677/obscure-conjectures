import CapEdgeInterval235

namespace A359009.CapEdgeEndpoints235
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapConnected CapArrangement CapArrangementIso CapLabelPermutation CapPhaseIso CapAlternatingExclude
open CapSingularFinite CapStereoIntervals CapFiniteNeighbors CapEdgeInterval235 CircularStereographic CapRegularPolygonCore
open RadicalPower CapLocalContinuity ChordSeparation

abbrev F := Completion
abbrev Pt := ComplexPair F

theorem gap_endpoints (P : Nat→Pt) (c u : Pt) (N : 0<norm u)
    (Pole : SingularAt P (c+u)) (T : List F)
    (Tape : ∀ t,t∈T↔SingularAt P (point c u t)) (Has : ∃ v,v∈T) (x : F) (X : x∉T) :
    ∃ l r, l≠r ∧ SingularAt P l ∧ SingularAt P r ∧
      Closure (ParamArc c u (SameGap T x)) l ∧ Closure (ParamArc c u (SameGap T x)) r := by
  have LC (a : F) (A : a<x) (Max : ∀ v∈T,v<x→v≤a) :
      Closure (ParamArc c u (SameGap T x)) (point c u a) := by
    exact endpoint_left c u N _ a x A (fun t At Tx v V=>⟨fun H=>by have K := Max v V H; grind,
      fun H=>by grind⟩)
  have RC (b : F) (B : x<b) (Min : ∀ v∈T,x<v→b≤v) :
      Closure (ParamArc c u (SameGap T x)) (point c u b) := by
    exact endpoint_right c u N _ x b B (fun t Xt Tb v V=>⟨fun H=>by grind,
      fun H=>by have K := Min v V H; grind⟩)
  have Lpole (No : ∀ v∈T,x≤v) : Closure (ParamArc c u (SameGap T x)) (c+u) := by
    intro e E
    obtain ⟨K,K0,H⟩ := pole_approx c u e E
    let t := -K-mag x-1
    have M := mag_spec x
    have L : t<x := by unfold t; grind
    have W : t< -K := by unfold t; grind
    refine ⟨point c u t,⟨t,?_,rfl⟩,H t (Or.inr W)⟩
    intro v V
    have D := No v V
    exact ⟨fun J=>False.elim (by grind),fun J=>by grind⟩
  have Rpole (No : ∀ v∈T,v≤x) : Closure (ParamArc c u (SameGap T x)) (c+u) := by
    intro e E
    obtain ⟨K,K0,H⟩ := pole_approx c u e E
    let t := K+mag x+1
    have M := mag_spec x
    have L : x<t := by unfold t; grind
    have W : K<t := by unfold t; grind
    refine ⟨point c u t,⟨t,?_,rfl⟩,H t (Or.inl W)⟩
    intro v V
    have D := No v V
    exact ⟨fun J=>by grind,fun J=>False.elim (by grind)⟩
  rcases nearest_left T x with ⟨a,A,Ax,Max⟩|NoL <;> rcases nearest_right T x with ⟨b,B,Xb,Min⟩|NoR
  · exact ⟨point c u a,point c u b,fun G=>by have := param_injective c u N _ _ G; grind,
      (Tape a).mp A,(Tape b).mp B,LC a Ax Max,RC b Xb Min⟩
  · exact ⟨point c u a,c+u,not_pole c u a N,(Tape a).mp A,Pole,LC a Ax Max,Rpole NoR⟩
  · exact ⟨c+u,point c u b,(not_pole c u b N).symm,Pole,(Tape b).mp B,Lpole NoL,RC b Xb Min⟩
  · obtain ⟨v,V⟩ := Has
    have E : v=x := by have := NoL v V; have := NoR v V; grind
    exact False.elim (X (E ▸ V))

theorem edge_has_singular_corners (P : Nat→Pt) (C : CenterDistinct P) (k : Label) (K : k∈labels)
    (a p q : Pt) (A : Regular P a) (Z : pw P k a=0)
    (B : SingularAt P p) (P0 : pw P k p=0) (Q : SingularAt P q) (Q0 : pw P k q=0)
    (D : p≠q) (R : 0<norm (P k.2-P k.1)) :
    ∃ l r : Pt, l≠r ∧ SingularAt P l ∧ SingularAt P r ∧
      Closure (Component (Regular P) a) l ∧ Closure (Component (Regular P) a) r := by
  let c := P k.1+P k.2
  let u := p-c
  have Pe : c+u=p := by unfold u; grind
  have Nu : norm u=norm (P k.2-P k.1) := radial_eq _ _ _ P0
  have N : 0<norm u := by rwa [Nu]
  obtain ⟨T,Tape⟩ := finite_singular_parameters P C c u N
  have H : ∃ v,v∈T := by
    have Qn : norm (q-c)=norm u := by rw [Nu]; exact radial_eq _ _ _ Q0
    obtain ⟨v,V⟩ := all_except_pole c u q N Qn (by rw [Pe]; exact D.symm)
    exact ⟨v,(Tape v).mpr (V.symm ▸ Q)⟩
  obtain ⟨x,X,W⟩ := edge_is_parameter_gap P k K p a A Z B P0 R T Tape
  rw [W]
  exact gap_endpoints P c u N (Pe.symm ▸ B) T Tape H x X

end A359009.CapEdgeEndpoints235
