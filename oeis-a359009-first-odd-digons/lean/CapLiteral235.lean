import CapArrangement

namespace A359009.CapLiteral235
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay A359009.RadicalPower CapGeometry235 CapNumerics235
open CapConnected CapArcEdges CapArrangement CapAnchor235 CapStar CapRun Vertices235
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay

abbrev Pt := ComplexPair Completion

def EdgeOf (P : Nat→Pt) (E : Pt→Prop) : Prop :=
  ∃ p,Regular P p∧∀ w,E w↔Component (Regular P) p w

def Bounded (S : Pt→Prop) : Prop := ∃ c : Pt,∃ r : Completion,∀ p,S p→norm (p-c)<r

def FaceWithTwoEdges (P : Nat→Pt) (S : Pt→Prop) : Prop :=
  (∃ a,Away P a∧∀ p,S p↔Component (Away P) a p) ∧ Bounded S ∧
    ∃ U V : Pt→Prop,U≠V ∧
      ∀ E : Pt→Prop,(EdgeOf P E∧(∀ p,E p→OnFrontier P p))↔E=U∨E=V

theorem regular_self (P : Nat→Pt) (a : Pt) (A : Regular P a) : Component (Regular P) a a := by
  refine ⟨fun x=>x=a,rfl,rfl,fun x X=>X.symm ▸ A,?_⟩
  intro U V _ _ _ E x y X Y UX VY
  subst x; subst y
  exact E a rfl UX VY

theorem exact_edges {P : Nat→Pt} (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (E : Pt→Prop) :
    (EdgeOf P E∧∀ p,E p→OnFrontier P p)↔E=SmallArc P∨E=LargeArc P := by
  constructor
  · rintro ⟨⟨a,A,K⟩,Z⟩
    have U := (K a).mpr (regular_self P a A)
    rcases (regular_frontier M a).mp ⟨Z a U,A⟩ with H|H
    · exact Or.inl (funext fun p=>propext ((K p).trans (small_edge M a p H)))
    · exact Or.inr (funext fun p=>propext ((K p).trans (large_edge M a p H)))
  · rintro (L|L)
    · subst E
      obtain ⟨a,A⟩ := (arcs_nonempty_connected M).1
      exact ⟨⟨a,small_regular M a A,fun p=>(small_edge M a p A).symm⟩,
        fun p H=>((regular_frontier M p).mpr (Or.inl H)).1⟩
    · subst E
      obtain ⟨a,A⟩ := (arcs_nonempty_connected M).2.1
      exact ⟨⟨a,large_regular M a A,fun p=>(large_edge M a p A).symm⟩,
        fun p H=>((regular_frontier M p).mpr (Or.inr H)).1⟩

theorem face_at_cap {P : Nat→Pt} (M : ∀ i<235,Covers s (boxAt boxes i) (P i)) :
    FaceWithTwoEdges P (OpenCap P) := by
  have A := (open_cap_star M).1
  have R : SmallArc P≠LargeArc P := by
    intro E
    obtain ⟨a,A⟩ := (arcs_nonempty_connected M).1
    have H := small_other_positive P a A
    have B : LargeArc P a := E ▸ A
    have C := B.1
    grind
  exact ⟨⟨anchor P,cap_away M _ A,fun p=>(actual_component M p).symm⟩,
    ⟨center P,smallRadiusSq P,fun p H=>H.1⟩,SmallArc P,LargeArc P,R,exact_edges M⟩

theorem literal_bounded_digon235 :
    ∃ V : Int→Completion×Completion,
      FaceWithTwoEdges (fun i=>asPoint (V (2*(i:Int)))) (OpenCap (fun i=>asPoint (V (2*(i:Int))))) := by
  obtain ⟨P,O,Z,A,U,H⟩ := CirclePolynomials.ordered_phase_exists 235 (by decide)
  have N : (P 235).2=0 := by
    change (P (↑(235:Nat):Int)).2=0
    rw [Z]
  let B : Nat→Pt := fun i=>asPoint (P (2*(i:Int)))
  have M : ∀ i<235,Covers s (boxAt boxes i) (B i) := supports P O A (U 1) N H
  exact ⟨P,face_at_cap M⟩

end A359009.CapLiteral235
