import CapInsideComponentUnique
import CapSingularFinite

namespace A359009.CapChambersOpen
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapConnected CapArrangement CapArrangementIso CapInsideComponentUnique CapLocalContinuity CapIntervalConnected CapSingularFinite

abbrev Pt := ComplexPair Completion

theorem box_reflexive (e : Completion) (E : 0<e) (p : Pt) : Near e p p := by
  unfold Near Close
  grind

theorem away_open (P : Nat→Pt) : OpenIn (fun _=>True) (Away P) := by
  have F := all_open (fun _=>True) (fun l=>fun q=>pw P l q≠0)
    (fun l=>nonzero_open (fun _=>True) P l) labels
  intro p _ A
  obtain ⟨e,E,G⟩ := F p trivial ((away_labels P p).mp A)
  exact ⟨e,E,fun q _ Q=>(away_labels P q).mpr (G q trivial Q)⟩

theorem near_away_component {P : Nat→Pt} {p : Pt} (A : Away P p) :
    ∃ e : Completion,0<e∧∀ q,Near e p q→Component (Away P) p q := by
  obtain ⟨e,E,F⟩ := away_open P p trivial A
  let B := fun q=>Near e p q
  have StarB : Star B p := ⟨box_reflexive e E p,fun q Q t T=>near_convex e p p q t T (box_reflexive e E p) Q⟩
  have Con := star_connected B p StarB
  exact ⟨e,E,fun q Q=>⟨B,StarB.1,Q,fun x X=>F x trivial X,Con⟩⟩

theorem component_open (P : Nat→Pt) (a : Pt) :
    OpenIn (fun _=>True) (Component (Away P) a) := by
  intro p _ C
  have A := CircularEdgeObstruction.component_sub C
  obtain ⟨e,E,G⟩ := near_away_component A
  exact ⟨e,E,fun q _ N=>component_trans C (G q N)⟩

theorem component_complement_relative_open (P : Nat→Pt) (a : Pt) :
    OpenIn (Away P) (fun p=>¬Component (Away P) a p) := by
  intro p A H
  obtain ⟨e,E,G⟩ := near_away_component A
  refine ⟨e,E,fun q _ N C=>?_⟩
  have T := G q N
  obtain ⟨S,U,V,Sub,Con⟩ := T
  exact H (component_trans C ⟨S,V,U,Sub,Con⟩)

theorem boundary_of_component_on_arrangement (P : Nat→Pt) (a p : Pt)
    (B : Boundary (Component (Away P) a) p) : ¬Away P p := by
  intro A
  obtain ⟨e,E,F⟩ := component_complement_relative_open P a p A B.2
  obtain ⟨q,Q,N⟩ := B.1 e E
  exact F q (CircularEdgeObstruction.component_sub Q) N Q

theorem boundary_of_component_regular_or_singular (P : Nat→Pt) (a p : Pt)
    (B : Boundary (Component (Away P) a) p) : Regular P p∨SingularAt P p :=
  regular_or_singular P p (boundary_of_component_on_arrangement P a p B)

end A359009.CapChambersOpen
