import CapOrbitDistinct235

namespace A359009.CapEdgeObstruction
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open A359009.RadicalPower CapConnected CapArrangement CapLiteral235

abbrev Pt := ComplexPair Completion

theorem closure_negative {S : Pt→Prop} {p a b : Pt} (H : Closure S p)
    (K : residual a b p<0) : ∃ q,S q∧residual a b q<0 := by
  obtain ⟨ε,E,Q⟩ := negative_open (fun _=>True) a b p trivial K
  obtain ⟨q,A,B⟩ := H ε E
  exact ⟨q,A,Q q trivial B⟩

theorem closure_positive {S : Pt→Prop} {p a b : Pt} (H : Closure S p)
    (K : 0<residual a b p) : ∃ q,S q∧0<residual a b q := by
  obtain ⟨ε,E,Q⟩ := positive_open (fun _=>True) a b p trivial K
  obtain ⟨q,A,B⟩ := H ε E
  exact ⟨q,A,Q q trivial B⟩

theorem edge_zero_label {P : Nat→Pt} (a q : Pt) (_R : Regular P a)
    (k : Label) (K : k∈labels) (Z : pw P k a=0) (C : Component (Regular P) a q) :
    pw P k q=0 := by
  obtain ⟨T,X,Y,S,C⟩ := C
  exact label_rigid T P S C k K a q X Y Z

theorem edge_signs_agree {P : Nat→Pt} (a p q : Pt) (_R : Regular P a)
    (k l : Label) (K : k∈labels) (L : l∈labels) (N : l≠k)
    (Z : pw P k a=0) (C : Component (Regular P) a p) (D : Component (Regular P) a q)
    (Q : 0<pw P l p) : 0<pw P l q := by
  obtain ⟨S,A,B,W,I⟩ := C
  obtain ⟨T,X,Y,V,J⟩ := D
  have tail (G : Pt→Prop) (Sub : ∀ z,G z→Regular P z) (Conn : Connected G)
      (U : G a) (z : Pt) (Z' : G z) : pw P l z≠0 := by
    have E := label_rigid G P Sub Conn k K a z U Z' Z
    exact existing_zero_only (Sub z Z') K L E N
  have P0 : 0<pw P l a := positive_rigid S I (P l.1) (P l.2) p a (tail S W I A) B A Q
  exact positive_rigid T J (P l.1) (P l.2) a q (tail T V J X) X Y P0

/-- A third circle with opposite signs at two proposed endpoints
precludes a regular edge on the specified carrier with those endpoints
in its closure. -/
theorem straddling_forbids_edge {P : Nat→Pt} (a x y : Pt) (R : Regular P a)
    (k l : Label) (K : k∈labels) (L : l∈labels) (N : l≠k)
    (Z : pw P k a=0) (X : Closure (Component (Regular P) a) x)
    (Y : Closure (Component (Regular P) a) y)
    (H : pw P l x<0) (H' : 0<pw P l y) : False := by
  obtain ⟨p,B,E⟩ := closure_negative X H
  obtain ⟨q,C,F⟩ := closure_positive Y H'
  have G : 0<pw P l p := edge_signs_agree a q p R k l K L N Z C B F
  unfold pw at G
  grind

end A359009.CapEdgeObstruction
