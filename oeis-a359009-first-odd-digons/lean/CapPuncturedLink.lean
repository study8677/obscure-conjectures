import CapRegularBoundaryLocal
import CapStereoIntervals

namespace A359009.CapPuncturedLink
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapConnected CapArrangement CapArrangementIso CapChambersOpen CapRegularBoundaryLocal
open CapStereoIntervals CircularStereographic CircularEdgeObstruction

abbrev F := Completion
abbrev Pt := ComplexPair F

def PuncturedLink (c u : Pt) (q : Pt) :=
  norm (q-c)=norm u ∧ q≠c+u

theorem punctured_link_connected (c u : Pt) (N : 0<norm u) :
    Connected (PuncturedLink c u) := by
  have Equity : PuncturedLink c u=ParamArc c u (fun _=>True) := by
    funext p
    apply propext
    constructor
    · rintro ⟨H,J⟩
      obtain ⟨t,T⟩ := all_except_pole c u p N H J
      exact ⟨t,trivial,T⟩
    · rintro ⟨t,_,rfl⟩
      exact ⟨on_circle c u t,not_pole c u t N⟩
  rw [Equity]
  exact param_connected c u N _ (fun _ _ _ _ _ _=>trivial)

theorem connected_crosses_boundary (S T : Pt→Prop)
    (O : OpenIn (fun _=>True) S) (C : Connected T) (a b : Pt)
    (A : T a) (B : T b) (X : S a) (Y : ¬S b) :
    ∃ q,T q∧Boundary S q := by
  classical
  by_cases H : ∃ q,T q∧Boundary S q
  · exact H
  · have out (p : Pt) (P : T p) : S p∨¬Closure S p := by
      by_cases I : S p
      · exact Or.inl I
      · exact Or.inr (fun J=>H ⟨p,P,J,I⟩)
    have O1 : OpenIn T S := restrict_open (fun _ _=>trivial) O
    have O2 : OpenIn T (fun p=>¬Closure S p) := restrict_open (fun _ _=>trivial) (outside_closure_open S)
    have apart (p : Pt) (_ : T p) (A : S p) (B : ¬Closure S p) : False := by
      apply B
      intro e E
      exact ⟨p,A,box_reflexive e E p⟩
    have Cb : ¬Closure S b := (out b B).resolve_left Y
    exact False.elim (C _ _ O1 O2 out apart a b A B X Cb)

theorem chamber_link_crosses_elsewhere (P : Nat→Pt) (f c u a b : Pt)
    (N : 0<norm u) (A : PuncturedLink c u a) (B : PuncturedLink c u b)
    (Ha : Component (Away P) f a) (Hb : ¬Component (Away P) f b) :
    ∃ q, norm (q-c)=norm u∧q≠c+u∧Boundary (Component (Away P) f) q := by
  obtain ⟨q,⟨Q,Nq⟩,E⟩ := connected_crosses_boundary _ _
    (component_open P f) (punctured_link_connected c u N) a b A B Ha Hb
  exact ⟨q,Q,Nq,E⟩

end A359009.CapPuncturedLink
