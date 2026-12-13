import CapPhaseIso
import OrbitCountRecovery

namespace A359009.CapFrontierSignatures
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapConnected CapArcEdges CapArrangement CapLiteral235 CapTopoIso CapArrangementIso
open CapLabelPermutation CapPhaseIso PhaseDihedral OrbitCountRecovery
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay Vertices235

abbrev Pt := ComplexPair Completion

def FrontierLabel (P : Nat→Pt) (S : Pt→Prop) (k : Label) : Prop :=
  k∈labels ∧ ∃ p,Boundary S p∧Regular P p∧pw P k p=0

theorem seed_labels {P : Nat→Pt} (M : ∀ i<235,Covers s (boxAt boxes i) (P i)) (k : Label) :
    FrontierLabel P (OpenCap P) k↔k=(0,2)∨k=(18,140) := by
  have A : ((0,2):Label)∈labels := (label_iff 0 2).mpr (by decide)
  have B : ((18,140):Label)∈labels := (label_iff 18 140).mpr (by decide)
  constructor
  · rintro ⟨K,p,F,R,U⟩
    rcases (regular_frontier M p).mp ⟨F,R⟩ with L|L
    · apply Or.inl
      by_cases E : k=(0,2)
      · exact E
      · exact False.elim ((existing_zero_only (k:=(0,2)) (l:=k) R A K L.1 E) U)
    · apply Or.inr
      by_cases E : k=(18,140)
      · exact E
      · exact False.elim ((existing_zero_only (k:=(18,140)) (l:=k) R B K L.1 E) U)
  · rintro (rfl|rfl)
    · obtain ⟨p,P⟩ := (arcs_nonempty_connected M).1
      obtain ⟨X,Y⟩ := (regular_frontier M p).mpr (Or.inl P)
      exact ⟨A,p,X,Y,P.1⟩
    · obtain ⟨p,P⟩ := (arcs_nonempty_connected M).2.1
      obtain ⟨X,Y⟩ := (regular_frontier M p).mpr (Or.inr P)
      exact ⟨B,p,X,Y,P.1⟩

theorem label_image_at {P : Nat→Pt} {g : Pt→Pt} {f : Label→Label}
    (A : ArrangementIso P g f) (S : Pt→Prop) (k : Label) (K : k∈labels) :
    FrontierLabel P (Image g S) (f k)↔FrontierLabel P S k := by
  constructor
  · rintro ⟨_,y,B,R,W⟩
    obtain ⟨x,rfl⟩ := A.topo.surj y
    exact ⟨K,x,(boundary_image A.topo S x).mp B,(regular_at A x).mp R,by rwa [A.power k K] at W⟩
  · rintro ⟨_,x,B,R,W⟩
    exact ⟨A.valid k K,g x,(boundary_image A.topo S x).mpr B,(regular_at A x).mpr R,by rwa [A.power k K]⟩

theorem cap_image_labels {P : Nat→Pt} {g : Pt→Pt} {f : Label→Label}
    (A : ArrangementIso P g f) (M : ∀ i<235,Covers s (boxAt boxes i) (P i)) (k : Label) :
    FrontierLabel P (Image g (OpenCap P)) k↔k=f (0,2)∨k=f (18,140) := by
  constructor
  · intro H
    obtain ⟨l,L,rfl⟩ := A.labelSurj k H.1
    rcases (seed_labels M l).mp ((label_image_at A _ l L).mp H) with (rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact (label_image_at A _ _ ((label_iff 0 2).mpr (by decide))).mpr
        ((seed_labels M _).mpr (Or.inl rfl))
    · exact (label_image_at A _ _ ((label_iff 18 140).mpr (by decide))).mpr
        ((seed_labels M _).mpr (Or.inr rfl))

theorem checked_shift_labels :
    (List.range 235).all (fun j=>decide
      ((permute (rotate j) (0,2),permute (rotate j) (18,140))=witness true j ∧
       (permute (reflect (2+(j:Int))) (0,2),permute (reflect (2+(j:Int))) (18,140))=witness false j))=true :=
  by decide +kernel

theorem realize_label_table235 :
    ∃ P : Int→Completion×Completion,
      ∀ w : ChordPair,w∈orbitList→
        ∃ S : Pt→Prop,LiteralFace (PointList P) S∧
          ∀ l,FrontierLabel (PointList P) S l↔l=w.1∨l=w.2 := by
  obtain ⟨P,O,H,A,U,S⟩ := CirclePolynomials.ordered_phase_exists 235 (by decide)
  have N : (P 235).2=0 := by
    change (P (↑(235:Nat):Int)).2=0
    rw [H]
  have HH : P 235=(-1,0) := H
  have M : ∀ i<235,Covers s (boxAt boxes i) (PointList P i) :=
    supports P O A (U 1) N S
  refine ⟨P,?_⟩
  intro w W
  obtain ⟨j,J,K⟩ := List.mem_flatMap.mp W
  have T := _root_.of_decide_eq_true (List.all_eq_true.mp checked_shift_labels j J)
  have K' : w=witness false j∨w=witness true j := by simpa using K
  rcases K' with rfl|rfl
  · have G := reflection_arrangement P O A U HH (2+(j:Int))
    refine ⟨Image (fun p=>pt P (2+(j:Int))*conj p) (OpenCap (PointList P)),
      image_literal G _ (literal_cap M),?_⟩
    intro l
    have Q := cap_image_labels G M l
    have L := Prod.mk.inj T.2
    rw [L.1,L.2] at Q
    exact Q
  · have G := rotation_arrangement P A U HH j
    refine ⟨Image (fun p=>pt P j*p) (OpenCap (PointList P)),
      image_literal G _ (literal_cap M),?_⟩
    intro l
    have Q := cap_image_labels G M l
    have L := Prod.mk.inj T.1
    rw [L.1,L.2] at Q
    exact Q

end A359009.CapFrontierSignatures
