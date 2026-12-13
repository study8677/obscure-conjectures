import OddPolygonCandidate
import CapPairCandidate

namespace A359009.OddPolygonArrangement
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapConnected CapLocalContinuity CapIntervalConnected RadicalPower
open OddPolygonCandidate
open CapArrangement (all_open both_open nonzero_open)
open CapEdgeObstruction (closure_negative closure_positive)

local notation "pw" => Power

def labels (n : Nat) : List Label :=
  (List.range n).flatMap (fun i=>((List.range n).filter (fun j=>i<j)).map (fun j=>(i,j)))

theorem label_iff (n : Nat) (i j : Nat) : (i,j)∈labels n ↔ i<j∧j<n := by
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

def Away (n : Nat) (P : Nat→Pt) (p : Pt) : Prop := ∀ k∈labels n,pw P k p≠0

def Regular (n : Nat) (P : Nat→Pt) (p : Pt) : Prop :=
  ∃ k∈labels n,pw P k p=0∧∀ l∈labels n,l≠k→pw P l p≠0

def SingularAt (n : Nat) (P : Nat→Pt) (p : Pt) : Prop :=
  ∃ k∈labels n,∃ l∈labels n,k≠l∧pw P k p=0∧pw P l p=0

def WitnessedTwoEdge (n : Nat) (P : Nat→Pt) (a b : Label) : Prop :=
  Valid n a∧Valid n b∧a≠b∧
  ∃ u,Regular n P u∧pw P a u=0∧
    ∃ x y,x≠y∧pw P a x=0∧pw P b x=0∧pw P a y=0∧pw P b y=0∧
      Closure (Component (Regular n P) u) x∧Closure (Component (Regular n P) u) y

theorem existing_zero_only {n : Nat} {P : Nat→Pt} {p : Pt} {k l : Label}
    (R : Regular n P p) (K : k∈labels n) (L : l∈labels n) (A : pw P k p=0) (D : l≠k) :
    pw P l p≠0 := by
  obtain ⟨m,F,E,U⟩ := R
  by_cases Q : k=m
  · subst k
    exact U l L D
  · exact False.elim ((U k K Q) A)

theorem zero_regular_open {n : Nat} (S : Pt→Prop) (P : Nat→Pt)
    (RR : ∀ p,S p→Regular n P p) (k : Label) (K : k∈labels n) :
    OpenIn S (fun p=>pw P k p=0) := by
  let L := (labels n).filter (fun l=>l != k)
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

theorem label_rigid {n : Nat} (S : Pt→Prop) (P : Nat→Pt) (R : ∀ p,S p→Regular n P p)
    (C : Connected S) (k : Label) (K : k∈labels n) (a b : Pt) (A : S a) (B : S b)
    (Z : pw P k a=0) : pw P k b=0 := by
  by_cases X : pw P k b=0
  · exact X
  · exact False.elim (C _ _ (zero_regular_open S P R k K) (nonzero_open S P k)
      (fun p Pp=>by by_cases Q : pw P k p=0; exact Or.inl Q; exact Or.inr Q)
      (fun _ _ A B=>B A) a b A B Z X)

theorem edge_zero_label {n : Nat} {P : Nat→Pt} (a q : Pt) (_R : Regular n P a)
    (k : Label) (K : k∈labels n) (Z : pw P k a=0) (C : Component (Regular n P) a q) :
    pw P k q=0 := by
  obtain ⟨T,X,Y,S,C⟩ := C
  exact label_rigid T P S C k K a q X Y Z

theorem edge_signs_agree {n : Nat} {P : Nat→Pt} (a p q : Pt) (_R : Regular n P a)
    (k l : Label) (K : k∈labels n) (L : l∈labels n) (N : l≠k)
    (Z : pw P k a=0) (C : Component (Regular n P) a p) (D : Component (Regular n P) a q)
    (Q : 0<pw P l p) : 0<pw P l q := by
  obtain ⟨S,A,B,W,I⟩ := C
  obtain ⟨T,X,Y,V,J⟩ := D
  have tail (G : Pt→Prop) (Sub : ∀ z,G z→Regular n P z) (Conn : Connected G)
      (U : G a) (z : Pt) (Z' : G z) : pw P l z≠0 := by
    have E := label_rigid G P Sub Conn k K a z U Z' Z
    exact existing_zero_only (Sub z Z') K L E N
  have P0 : 0<pw P l a := positive_rigid S I (P l.1) (P l.2) p a (tail S W I A) B A Q
  exact positive_rigid T J (P l.1) (P l.2) a q (tail T V J X) X Y P0

/-- A third circle with opposite signs at two proposed endpoints
precludes a regular edge on the specified carrier with those endpoints
in its closure. -/
theorem straddling_forbids_edge {n : Nat} {P : Nat→Pt} (a x y : Pt) (R : Regular n P a)
    (k l : Label) (K : k∈labels n) (L : l∈labels n) (N : l≠k)
    (Z : pw P k a=0) (X : Closure (Component (Regular n P) a) x)
    (Y : Closure (Component (Regular n P) a) y)
    (H : pw P l x<0) (H' : 0<pw P l y) : False := by
  obtain ⟨p,B,E⟩ := closure_negative X H
  obtain ⟨q,C,F⟩ := closure_positive Y H'
  have G : 0<pw P l p := edge_signs_agree a q p R k l K L N Z C B F
  unfold Power at G
  grind

theorem witness_is_candidate {n : Nat} {P : Nat→Pt} {a b : Label} (H : WitnessedTwoEdge n P a b) :
    Candidate n P a b := by
  obtain ⟨A,B,N,u,U,G,x,y,NE,Ax,Bx,Ay,By,C,D⟩ := H
  have Ka : a∈labels n := (label_iff n a.1 a.2).mpr A
  refine ⟨A,B,N,x,y,NE,Ax,Bx,Ay,By,?_⟩
  intro c C0 Ca _ E
  have Kc : c∈labels n := (label_iff n c.1 c.2).mpr C0
  rcases CapPairCandidate.opposite_of_neg_product _ _ E with G'|G'
  · exact straddling_forbids_edge u x y U a c Ka Kc Ca G C D G'.1 G'.2
  · exact straddling_forbids_edge u y x U a c Ka Kc Ca G D C G'.1 G'.2

end A359009.OddPolygonArrangement
