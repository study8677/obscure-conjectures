import CirclePairUniqueness
import CapAlternatingExclude

namespace A359009.CapSingularFinite
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open RadicalPower CapConnected CapArrangement CapArrangementIso CapAlternatingExclude

abbrev Pt := ComplexPair Completion

def SingularAt (P : Nat→Pt) (p : Pt) : Prop :=
  ∃ k ∈ labels,∃ l ∈ labels,k≠l∧pw P k p=0∧pw P l p=0

theorem regular_or_singular (P : Nat→Pt) (p : Pt) (H : ¬Away P p) :
    Regular P p ∨ SingularAt P p := by
  classical
  by_cases K : Regular P p
  · exact Or.inl K
  · right
    have A : ¬ ∀ k∈labels,pw P k p≠0 := fun A=>H ((away_labels P p).mpr A)
    obtain ⟨k,A⟩ := Classical.not_forall.mp A
    have Kk : k∈labels := Classical.not_not.mp (fun H=>A (fun F=>False.elim (H F)))
    have Zk : pw P k p=0 := Classical.not_not.mp (fun F=>A (fun _=>F))
    have B : ¬ ∀ l∈labels,l≠k→pw P l p≠0 := fun B=>K ⟨k,Kk,Zk,B⟩
    obtain ⟨l,B⟩ := Classical.not_forall.mp B
    have Ll : l∈labels := by
      by_cases H : l∈labels
      · exact H
      · exact False.elim (B (fun F=>False.elim (H F)))
    have N : l≠k := fun F=>B (fun _ G=>False.elim (G F))
    have Zl : pw P l p=0 := Classical.not_not.mp (fun F=>B (fun _ _=>F))
    exact ⟨k,Kk,l,Ll,N.symm,Zk,Zl⟩

def CenterDistinct (P : Nat→Pt) : Prop :=
  ∀ k∈labels,∀ l∈labels,k≠l→P k.1+P k.2≠P l.1+P l.2

theorem pair_cover (P : Nat→Pt) (C : CenterDistinct P)
    (k l : Label) (K : k∈labels) (L : l∈labels) (N : k≠l) :
    ∃ T : List Pt,T.length≤2∧
      ∀ p, p∈T ↔ pw P k p=0∧pw P l p=0 := by
  classical
  let Cross := fun p=>pw P k p=0∧pw P l p=0
  by_cases X : ∃ x,Cross x
  · obtain ⟨x,X⟩ := X
    by_cases Y : ∃ y,y≠x∧Cross y
    · obtain ⟨y,Y,Y'⟩ := Y
      refine ⟨[x,y],by simp,fun p=>⟨?_,?_⟩⟩
      · intro H
        rcases (show p=x∨p=y by simpa using H) with rfl|rfl
        · exact X
        · exact Y'
      · intro H
        have Z : P k.1+P k.2-P l.1-P l.2≠0 := by
          intro E
          exact C k K l L N (by grind)
        have A := CirclePairUniqueness.at_most_two _ _ _ _ x y p Z Y.symm
          X.1 Y'.1 H.1 X.2 Y'.2 H.2
        simpa using A
    · refine ⟨[x],by simp,fun p=>⟨?_,?_⟩⟩
      · intro E
        have F : p=x := by simpa using E
        exact F.symm ▸ X
      · intro H
        by_cases E : p=x
        · simp [E]
        · exact False.elim (Y ⟨p,E,H⟩)
  · refine ⟨[],by decide,fun p=>⟨?_,?_⟩⟩
    · simp
    · intro Pp
      exact False.elim (X ⟨p,Pp⟩)

theorem finite_singular (P : Nat→Pt) (C : CenterDistinct P) :
    ∃ L : List Pt,∀ p,p∈L↔SingularAt P p := by
  classical
  have total (k l : Label) :
      ∃ T : List Pt,∀ p,p∈T ↔ (k∈labels∧l∈labels∧k≠l∧pw P k p=0∧pw P l p=0) := by
    by_cases E : k∈labels∧l∈labels∧k≠l
    · obtain ⟨T,_,Q⟩ := pair_cover P C k l E.1 E.2.1 E.2.2
      exact ⟨T,fun p=>(Q p).trans ⟨fun F=>⟨E.1,E.2.1,E.2.2,F.1,F.2⟩,fun F=>F.2.2.2⟩⟩
    · exact ⟨[],fun p=>⟨by simp,fun F=>False.elim (E ⟨F.1,F.2.1,F.2.2.1⟩)⟩⟩
  let tape (k l : Label) := Classical.choose (total k l)
  have cert (k l : Label) := Classical.choose_spec (total k l)
  refine ⟨labels.flatMap (fun k=>labels.flatMap (tape k)),?_⟩
  intro p
  constructor
  · intro H
    obtain ⟨k,K,H⟩ := List.mem_flatMap.mp H
    obtain ⟨l,L,H⟩ := List.mem_flatMap.mp H
    have Q := (cert k l p).mp H
    exact ⟨k,K,l,L,Q.2.2⟩
  · rintro ⟨k,K,l,L,N,X,Y⟩
    exact List.mem_flatMap.mpr ⟨k,K,List.mem_flatMap.mpr ⟨l,L,(cert k l p).mpr ⟨K,L,N,X,Y⟩⟩⟩

end A359009.CapSingularFinite
