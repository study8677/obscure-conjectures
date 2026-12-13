import CapArcEdges

namespace A359009.CapArrangement
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapIntervalConnected CapLocalContinuity CapConnected CapArcEdges CapRun CapAnchor235 CapBoundaryAlgebra
open CapNumerics235 CapAlgebra A359009.RadicalPower FixedIntervalRecovery FixedPairReplay CanonicalRowReplay Vertices235

abbrev F := Completion
abbrev Pt := ComplexPair F
abbrev Label := Nat×Nat

def labels : List Label :=
  (List.range 235).flatMap (fun i=>((List.range 235).filter (fun j=>i<j)).map (fun j=>(i,j)))

theorem label_iff (i j : Nat) : (i,j)∈labels ↔ i<j∧j<235 := by
  constructor
  · intro H
    obtain ⟨a,_,Q⟩ := List.mem_flatMap.mp H
    obtain ⟨b,B,E⟩ := List.mem_map.mp Q
    obtain ⟨L,U⟩ := List.mem_filter.mp B
    have I := List.mem_range.mp L
    have J : a<b := of_decide_eq_true U
    have X := Prod.mk.inj E
    omega
  · rintro ⟨L,U⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr U,by simpa using L⟩,rfl⟩⟩

noncomputable def pw (P : Nat→Pt) (k : Label) (p : Pt) : F := residual (P k.1) (P k.2) p
def Regular (P : Nat→Pt) (p : Pt) : Prop :=
  ∃ k∈labels,pw P k p=0∧∀ l∈labels,l≠k→pw P l p≠0

def OnFrontier (P : Nat→Pt) (p : Pt) : Prop := Closure (OpenCap P) p∧¬OpenCap P p

theorem existing_zero_only {P : Nat→Pt} {p : Pt} {k l : Label}
    (R : Regular P p) (K : k∈labels) (L : l∈labels) (A : pw P k p=0) (D : l≠k) :
    pw P l p≠0 := by
  obtain ⟨m,F,E,U⟩ := R
  by_cases Q : k=m
  · subst k
    exact U l L D
  · exact False.elim ((U k K Q) A)

theorem both_open (S U V : Pt→Prop) (A : OpenIn S U) (B : OpenIn S V) :
    OpenIn S (fun p=>U p∧V p) := by
  intro p P Q
  obtain ⟨d,d0,D⟩ := A p P Q.1
  obtain ⟨e,e0,E⟩ := B p P Q.2
  by_cases H : d≤e
  · exact ⟨d,d0,fun x X N=>⟨D x X N,E x X ⟨close_mono H N.1,close_mono H N.2⟩⟩⟩
  · have H' : e≤d := by grind
    exact ⟨e,e0,fun x X N=>⟨D x X ⟨close_mono H' N.1,close_mono H' N.2⟩,E x X N⟩⟩

theorem all_open {α : Type} (S : Pt→Prop) (U : α→Pt→Prop)
    (H : ∀ i,OpenIn S (U i)) (L : List α) : OpenIn S (fun p=>∀ i∈L,U i p) := by
  induction L with
  | nil => exact fun p _ _=>⟨1,by grind,fun _ _ _ i h=>by simp at h⟩
  | cons a b ih =>
    intro p P X
    obtain ⟨e,e0,E⟩ := both_open S _ _ (H a) ih p P
      ⟨X a List.mem_cons_self,fun i h=>X i (List.mem_cons_of_mem _ h)⟩
    refine ⟨e,e0,?_⟩
    intro q Q N i J
    rcases List.mem_cons.mp J with rfl|M
    · exact (E q Q N).1
    · exact (E q Q N).2 i M

theorem nonzero_open (S : Pt→Prop) (P : Nat→Pt) (k : Label) :
    OpenIn S (fun p=>pw P k p≠0) := by
  intro p Pp H
  by_cases E : pw P k p<0
  · obtain ⟨d,d0,A⟩ := negative_open S (P k.1) (P k.2) p Pp E
    exact ⟨d,d0,fun q Q C=>by have := A q Q C; unfold pw; grind⟩
  · have Q : 0<pw P k p := by grind
    obtain ⟨d,d0,A⟩ := positive_open S (P k.1) (P k.2) p Pp Q
    exact ⟨d,d0,fun q Q C=>by have := A q Q C; unfold pw; grind⟩

theorem zero_regular_open (S : Pt→Prop) (P : Nat→Pt)
    (RR : ∀ p,S p→Regular P p) (k : Label) (K : k∈labels) :
    OpenIn S (fun p=>pw P k p=0) := by
  let L := labels.filter (fun l=>l != k)
  have H := all_open S (fun l p=>pw P l p≠0) (nonzero_open S P) L
  intro p X W
  have A : ∀ l∈L,pw P l p≠0 := by
    intro l J
    obtain ⟨A,B⟩ := List.mem_filter.mp J
    have E : l≠k := by simpa using B
    exact existing_zero_only (RR p X) K A W E
  obtain ⟨δ,D,T⟩ := H p X A
  refine ⟨δ,D,?_⟩
  intro q Y Q
  obtain ⟨l,L',Z,_⟩ := RR q Y
  by_cases E : l=k
  · rwa [E] at Z
  · have W : l∈L := List.mem_filter.mpr ⟨L',by simpa using E⟩
    exact False.elim ((T q Y Q l W) Z)

theorem label_rigid (S : Pt→Prop) (P : Nat→Pt) (R : ∀ p,S p→Regular P p)
    (C : Connected S) (k : Label) (K : k∈labels) (a b : Pt) (A : S a) (B : S b)
    (Z : pw P k a=0) : pw P k b=0 := by
  by_cases X : pw P k b=0
  · exact X
  · exact False.elim (C _ _ (zero_regular_open S P R k K) (nonzero_open S P k)
      (fun p Pp=>by by_cases Q : pw P k p=0; exact Or.inl Q; exact Or.inr Q)
      (fun _ _ A B=>B A) a b A B Z X)

theorem small_regular {P : Nat→Pt} (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (p : Pt) (H : SmallArc P p) : Regular P p := by
  have J := small_other_positive P p H
  refine ⟨(0,2),(label_iff 0 2).mpr (by decide),H.1,?_⟩
  intro k K A
  by_cases E : k=(18,140)
  · subst k
    exact by unfold pw; grind
  · have ⟨L,U⟩ := (label_iff k.1 k.2).mp K
    exact CapMixed235Fast.certificate M p (Std.le_of_eq H.1) (Std.le_of_lt J) k.1 k.2 L U A E

theorem large_regular {P : Nat→Pt} (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (p : Pt) (H : LargeArc P p) : Regular P p := by
  have J := large_other_negative P p H
  refine ⟨(18,140),(label_iff 18 140).mpr (by decide),H.1,?_⟩
  intro k K A
  by_cases E : k=(0,2)
  · subst k
    exact by unfold pw; grind
  · have ⟨L,U⟩ := (label_iff k.1 k.2).mp K
    exact CapMixed235Fast.certificate M p (Std.le_of_lt J) (Std.le_of_eq H.1.symm) k.1 k.2 L U E A

theorem small_edge {P : Nat→Pt} (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a p : Pt) (A : SmallArc P a) : Component (Regular P) a p ↔ SmallArc P p := by
  have K : ((0,2):Label)∈labels := (label_iff 0 2).mpr (by decide)
  have L : ((18,140):Label)∈labels := (label_iff 18 140).mpr (by decide)
  constructor
  · rintro ⟨T,X,Y,R,C⟩
    have Z (w : Pt) (W : T w) : residual (P 0) (P 2) w=0 := label_rigid T P R C _ K a w X W A.1
    have NZ (w : Pt) (W : T w) : residual (P 18) (P 140) w≠0 :=
      existing_zero_only (k:=(0,2)) (l:=(18,140)) (R w W) K L (Z w W) (by decide)
    have Q := positive_rigid T C (P 18) (P 140) a p NZ X Y (small_other_positive P a A)
    have D := arc_difference P p
    have E := Z p Y
    exact ⟨E,by grind⟩
  · intro H
    exact ⟨SmallArc P,A,H,small_regular M,(arcs_nonempty_connected M).2.2.1⟩

theorem large_edge {P : Nat→Pt} (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a p : Pt) (A : LargeArc P a) : Component (Regular P) a p ↔ LargeArc P p := by
  have K : ((0,2):Label)∈labels := (label_iff 0 2).mpr (by decide)
  have L : ((18,140):Label)∈labels := (label_iff 18 140).mpr (by decide)
  constructor
  · rintro ⟨T,X,Y,R,C⟩
    have Z (w : Pt) (W : T w) : residual (P 18) (P 140) w=0 := label_rigid T P R C _ L a w X W A.1
    have NZ (w : Pt) (W : T w) : residual (P 0) (P 2) w≠0 :=
      existing_zero_only (k:=(18,140)) (l:=(0,2)) (R w W) L K (Z w W) (by decide)
    have Q := negative_rigid T C (P 0) (P 2) a p NZ X Y (large_other_negative P a A)
    have D := arc_difference P p
    have E := Z p Y
    exact ⟨E,by grind⟩
  · intro H
    exact ⟨LargeArc P,A,H,large_regular M,(arcs_nonempty_connected M).2.2.2⟩

theorem regular_frontier {P : Nat→Pt} (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (p : Pt) : OnFrontier P p ∧ Regular P p ↔ SmallArc P p∨LargeArc P p := by
  have K : ((0,2):Label)∈labels := (label_iff 0 2).mpr (by decide)
  have L : ((18,140):Label)∈labels := (label_iff 18 140).mpr (by decide)
  have B : OnFrontier P p ↔
      (residual (P 0) (P 2) p=0∨residual (P 18) (P 140) p=0) ∧
        level P≤coordX (center P) (normal P) p := by
    unfold OnFrontier
    rw [actual_closure M p]
    exact actual_edge_sets P p
  have E := arc_difference P p
  constructor
  · rintro ⟨T,R⟩
    obtain ⟨Q,J⟩ := B.mp T
    rcases Q with A|A
    · have D := existing_zero_only (k:=(0,2)) (l:=(18,140)) R K L A (by decide)
      exact Or.inl ⟨A,by unfold pw at D; grind⟩
    · have D := existing_zero_only (k:=(18,140)) (l:=(0,2)) R L K A (by decide)
      exact Or.inr ⟨A,by unfold pw at D; grind⟩
  · rintro (A|A)
    · exact ⟨B.mpr ⟨Or.inl A.1,Std.le_of_lt A.2⟩,small_regular M p A⟩
    · exact ⟨B.mpr ⟨Or.inr A.1,Std.le_of_lt A.2⟩,large_regular M p A⟩

end A359009.CapArrangement
