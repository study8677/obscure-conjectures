import OddPolygonArrangement
import OddPolygonAlternatingPower
import OddPolygonNoShared
import CirclePairUniqueness
import UnitCircleEndpoints

namespace A359009.OddPolygonCenterFinite
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open OddPolygonCandidate OddPolygonArrangement OddPolygonAlternatingPower RadicalPower AlternatingPolygonPower
open OddPolygonNoShared (point_eq_any)

local notation "pw" => Power

theorem regular_or_singular (n : Nat) (P : Nat→Pt) (p : Pt) (H : ¬Away n P p) :
    Regular n P p ∨ SingularAt n P p := by
  classical
  by_cases K : Regular n P p
  · exact Or.inl K
  · right
    have A : ¬ ∀ k∈labels n,pw P k p≠0 := fun A=>H (A)
    obtain ⟨k,A⟩ := Classical.not_forall.mp A
    have Kk : k∈labels n := Classical.not_not.mp (fun H=>A (fun F=>False.elim (H F)))
    have Zk : pw P k p=0 := Classical.not_not.mp (fun F=>A (fun _=>F))
    have B : ¬ ∀ l∈labels n,l≠k→pw P l p≠0 := fun B=>K ⟨k,Kk,Zk,B⟩
    obtain ⟨l,B⟩ := Classical.not_forall.mp B
    have Ll : l∈labels n := by
      by_cases H : l∈labels n
      · exact H
      · exact False.elim (B (fun F=>False.elim (H F)))
    have N : l≠k := fun F=>B (fun _ G=>False.elim (G F))
    have Zl : pw P l p=0 := Classical.not_not.mp (fun F=>B (fun _ _=>F))
    exact ⟨k,Kk,l,Ll,N.symm,Zk,Zl⟩

def CenterDistinct (n : Nat) (P : Nat→Pt) : Prop :=
  ∀ k∈labels n,∀ l∈labels n,k≠l→P k.1+P k.2≠P l.1+P l.2

theorem pair_cover (n : Nat) (P : Nat→Pt) (C : CenterDistinct n P)
    (k l : Label) (K : k∈labels n) (L : l∈labels n) (N : k≠l) :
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

theorem finite_singular (n : Nat) (P : Nat→Pt) (C : CenterDistinct n P) :
    ∃ L : List Pt,∀ p,p∈L↔SingularAt n P p := by
  classical
  have total (k l : Label) :
      ∃ T : List Pt,∀ p,p∈T ↔ (k∈labels n∧l∈labels n∧k≠l∧pw P k p=0∧pw P l p=0) := by
    by_cases E : k∈labels n∧l∈labels n∧k≠l
    · obtain ⟨T,_,Q⟩ := pair_cover n P C k l E.1 E.2.1 E.2.2
      exact ⟨T,fun p=>(Q p).trans ⟨fun F=>⟨E.1,E.2.1,E.2.2,F.1,F.2⟩,fun F=>F.2.2.2⟩⟩
    · exact ⟨[],fun p=>⟨by simp,fun F=>False.elim (E ⟨F.1,F.2.1,F.2.2.1⟩)⟩⟩
  let tape (k l : Label) := Classical.choose (total k l)
  have cert (k l : Label) := Classical.choose_spec (total k l)
  refine ⟨(labels n).flatMap (fun k=>(labels n).flatMap (tape k)),?_⟩
  intro p
  constructor
  · intro H
    obtain ⟨k,K,H⟩ := List.mem_flatMap.mp H
    obtain ⟨l,L,H⟩ := List.mem_flatMap.mp H
    have Q := (cert k l p).mp H
    exact ⟨k,K,l,L,Q.2.2⟩
  · rintro ⟨k,K,l,L,N,X,Y⟩
    exact List.mem_flatMap.mpr ⟨k,K,List.mem_flatMap.mpr ⟨l,L,(cert k l p).mpr ⟨K,L,N,X,Y⟩⟩⟩

structure OrderedPhase (n : Nat) (P : Int→Completion×Completion) : Prop where
  atLeastThree : 3≤n
  odd : n%2=1
  zero : P 0=(1,0)
  add : ∀ i j,P (i+j)=cmul (P i) (P j)
  unit : ∀ i,normSq (P i).1 (P i).2=1
  halfturn : P n=(-1,0)
  positive : ∀ i : Int,0<i→i<n→0<(P i).2

theorem point_norm {n : Nat} {P : Int→Completion×Completion} (U : OrderedPhase n P) (i : Nat) :
    norm (Pts P i)=1 := U.unit (2*(i:Int))

theorem point_ne {n : Nat} {P : Int→Completion×Completion} (U : OrderedPhase n P)
    (i j : Nat) (I : i<j) (J : j<n) : Pts P i≠Pts P j := by
  intro E
  have Z : point P (j:Int)-point P (i:Int)=0 := by
    rw [←point_eq_any,←point_eq_any,E]
    grind
  rw [diff_factor P U.zero U.add U.unit] at Z
  rcases no_zero_divisors _ _ Z with Z|Z
  · have T : norm (ofPair (P ((j:Int)+i)))=1 := U.unit _
    rw [Z] at T
    change (0:Completion)*0+0*0=1 at T
    grind
  · have T := congrArg ComplexPair.im Z
    change 2*(P ((j:Int)-i)).2=0 at T
    have Q := mul_pos (show (0:Completion)<2 by grind) (U.positive ((j:Int)-i) (by omega) (by omega))
    grind

theorem points_inj {n : Nat} {P : Int→Completion×Completion} (U : OrderedPhase n P)
    (i j : Nat) (I : i<n) (J : j<n) (E : Pts P i=Pts P j) : i=j := by
  by_cases Q : i=j
  · exact Q
  rcases Nat.lt_or_gt_of_ne Q with Q|Q
  · exact False.elim (point_ne U i j Q J E)
  · exact False.elim (point_ne U j i Q I E.symm)

theorem sum_factor {n : Nat} (P : Int→Completion×Completion) (U : OrderedPhase n P) (i j : Int) :
    point P i+point P j=ofPair (P (i+j))*⟨2*(P (i-j)).1,0⟩ := by
  unfold point
  rw [show i+i=(i+j)+(i-j) by omega,show j+j=(i+j)+ -(i-j) by omega,U.add (i+j) (i-j),
    U.add (i+j) (-(i-j)),unit_phase_conj P U.zero U.add U.unit,ofPair_mul,ofPair_mul]
  have E : ofPair (P (i-j))+ofPair (cconj (P (i-j)))=(⟨2*(P (i-j)).1,0⟩:Pt) := by
    apply ComplexPair.ext
    · simp only [re_add]
      change (P (i-j)).1+(P (i-j)).1=2*(P (i-j)).1
      grind
    · simp only [im_add]
      change (P (i-j)).2+ -(P (i-j)).2=0
      grind
  rw [←E]
  grind

theorem no_antipodes {n : Nat} {P : Int→Completion×Completion} (U : OrderedPhase n P) (i j : Nat)
    (I : i<j) (J : j<n) : Pts P i+Pts P j≠0 := by
  intro E
  have E' : Pts P j+Pts P i=0 := by grind
  rw [point_eq_any,point_eq_any,sum_factor P U] at E'
  rcases no_zero_divisors _ _ E' with E|E
  · have T : norm (ofPair (P ((j:Int)+i)))=1 := U.unit _
    rw [E] at T
    change (0:Completion)*0+0*0=1 at T
    grind
  · have T := congrArg ComplexPair.re E
    change 2*(P ((j:Int)-i)).1=0 at T
    have H := real_nonzero n U.odd P U.add U.halfturn U.positive ((j:Int)-i) (by omega) (by omega)
    grind

theorem distinct_centers {n : Nat} {P : Int→Completion×Completion} (U : OrderedPhase n P) :
    CenterDistinct n (Pts P) := by
  intro k K l L NE E
  obtain ⟨i,j⟩ := k
  obtain ⟨b,c⟩ := l
  have ⟨I,J⟩ := (label_iff n i j).mp K
  have ⟨B,C⟩ := (label_iff n b c).mp L
  have T := UnitCircleEndpoints.unit_sum_rigid _ _ _ _ (point_norm U i) (point_norm U j)
    (point_norm U b) (point_norm U c) E (no_antipodes U i j I J)
  rcases T with ⟨X,Y⟩|⟨X,Y⟩
  · exact NE (Prod.ext (points_inj U b i (by omega) (by omega) X).symm
      (points_inj U c j (by omega) (by omega) Y).symm)
  · have C' := points_inj U b j (by omega) (by omega) X
    have B' := points_inj U c i (by omega) (by omega) Y
    omega

theorem polygon_singular_finite {n : Nat} {P : Int→Completion×Completion} (U : OrderedPhase n P) :
    ∃ L : List Pt, ∀ p,p∈L↔SingularAt n (Pts P) p :=
  finite_singular n _ (distinct_centers U)

end A359009.OddPolygonCenterFinite
