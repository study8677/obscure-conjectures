import CapEdgeObstruction

namespace A359009.CapPairCandidate
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing
open CapConnected CapArrangement CapLiteral235 CapTopoIso CapArrangementIso CapEdgeObstruction
open CanonicalRowReplay

abbrev Pt := ComplexPair Completion

def Candidate (P : Nat→Pt) (a b : Label) : Prop :=
  a∈labels∧b∈labels∧a≠b∧
  ∃ x y : Pt,x≠y∧pw P a x=0∧pw P b x=0∧pw P a y=0∧pw P b y=0∧
    ∀ c∈labels,c≠a→c≠b→¬(pw P c x*pw P c y<0)

def WitnessedTwoEdge (P : Nat→Pt) (a b : Label) : Prop :=
  a∈labels∧b∈labels∧a≠b∧
  ∃ u : Pt,Regular P u∧pw P a u=0∧
    ∃ x y : Pt,x≠y∧pw P a x=0∧pw P b x=0∧pw P a y=0∧pw P b y=0∧
      Closure (Component (Regular P) u) x∧Closure (Component (Regular P) u) y

theorem opposite_of_neg_product (a b : Completion) (H : a*b<0) :
    (a<0∧0<b)∨(b<0∧0<a) := by
  by_cases A : a<0 <;> by_cases B : b<0
  · have K := mul_nonneg (show 0≤ -a by grind) (show 0≤ -b by grind)
    grind
  · have E : b≠0 := by intro Q; rw [Q,Semiring.mul_zero] at H; grind
    exact Or.inl ⟨A,by grind⟩
  · have E : a≠0 := by intro Q; rw [Q,Semiring.zero_mul] at H; grind
    exact Or.inr ⟨B,by grind⟩
  · have K := mul_nonneg (show 0≤a by grind) (show 0≤b by grind)
    grind

theorem witness_is_candidate {P : Nat→Pt} {a b : Label} (H : WitnessedTwoEdge P a b) :
    Candidate P a b := by
  obtain ⟨A,B,N,u,U,G,x,y,NE,Ax,Bx,Ay,By,C,D⟩ := H
  refine ⟨A,B,N,x,y,NE,Ax,Bx,Ay,By,?_⟩
  intro c C0 Ca _ E
  rcases opposite_of_neg_product _ _ E with G'|G'
  · exact straddling_forbids_edge u x y U a c A C0 Ca G C D G'.1 G'.2
  · exact straddling_forbids_edge u y x U a c A C0 Ca G D C G'.1 G'.2

theorem candidate_swap {P : Nat→Pt} {a b : Label} (H : Candidate P a b) :
    Candidate P b a := by
  obtain ⟨A,B,N,x,y,H,X1,X2,Y1,Y2,W⟩ := H
  exact ⟨B,A,Ne.symm N,x,y,H,X2,X1,Y2,Y1,fun c C K L=>W c C L K⟩

theorem candidate_iso {P : Nat→Pt} {g : Pt→Pt} {f : Label→Label}
    (I : ArrangementIso P g f) {a b : Label} (H : Candidate P a b) :
    Candidate P (f a) (f b) := by
  obtain ⟨A,B,N,x,y,NE,X1,X2,Y1,Y2,W⟩ := H
  refine ⟨I.valid a A,I.valid b B,fun E=>N (I.labelInj a b A B E),
    g x,g y,fun E=>NE (I.topo.inj x y E),?_,?_,?_,?_,?_⟩
  · rwa [I.power a A]
  · rwa [I.power b B]
  · rwa [I.power a A]
  · rwa [I.power b B]
  · intro c C K L
    obtain ⟨d,D,rfl⟩ := I.labelSurj c C
    rw [I.power d D,I.power d D]
    exact W d D (fun E=>K (congrArg f E)) (fun E=>L (congrArg f E))

theorem cut_rules_out {P : Nat→Pt} {a b c : Nat} (S : CutOrSingle 235 P a b c) :
    ¬ Candidate P (0,a) (b,c) := by
  rintro ⟨A,B,N,x,y,NE,Ax,Bx,Ay,By,H⟩
  obtain ⟨e,f,⟨E,F,X,Y⟩,Q⟩ := S x y NE Ax Bx Ay By
  exact H (e,f) ((label_iff e f).mpr ⟨E,F⟩) X Y Q

end A359009.CapPairCandidate
