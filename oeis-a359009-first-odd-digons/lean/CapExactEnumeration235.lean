import CapLiteralClassification235
import CapOrbitDistinct235

namespace A359009.CapExactEnumeration235
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapConnected CapArrangement CapArrangementIso CapTopoIso CapPhaseIso PhaseDihedral CapLabelPermutation
open CapLiteralClassification235 CapFrontierSignatures CapOrbitDistinct235 OrbitCountRecovery CapSharedExclude
open CapCensusBridge235 FixedPairReplay CanonicalRowReplay Vertices235

abbrev Pt := ComplexPair Completion

def Rot (P : Int→Completion×Completion) (t : Int) (x : Pt) := pt P t*x
def Ref (P : Int→Completion×Completion) (t : Int) (x : Pt) := pt P t*conj x

def pairAt (i : Nat) : ChordPair := witness (i%2==1) (i/2)

noncomputable def faceAt (P : Int→Completion×Completion) (i : Nat) : Pt→Prop :=
  if i%2=1 then Image (Rot P ((i/2):Nat)) (OpenCap (PointList P))
  else Image (Ref P (2+((i/2):Nat))) (OpenCap (PointList P))

theorem pair_table : (List.range 470).map pairAt=orbitList := by decide +kernel

theorem pairAt_get (i : Nat) (I : i<470) :
    orbitList[i]'(by simpa only [orbitList_length] using I)=pairAt i := by
  simp [←pair_table]

theorem pairAt_mem (i : Nat) (I : i<470) : pairAt i∈orbitList := by
  rw [←pairAt_get i I]
  exact List.getElem_mem _

theorem pairAt_injective (i j : Nat) (I : i<470) (J : j<470)
    (H : pairAt i=pairAt j) : i=j := by
  have I' : i<orbitList.length := by rwa [orbitList_length]
  have J' : j<orbitList.length := by rwa [orbitList_length]
  apply List.Nodup.eq_of_getElem_eq orbitList_nodup I' J'
  rwa [pairAt_get i I,pairAt_get j J]

theorem faceAt_valid_and_labels (P : Int→Completion×Completion)
    (O : P 0=(1,0)) (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : ∀ i,normSq (P i).1 (P i).2=1) (H : P 235=(-1,0))
    (M : ∀ i<235,Covers s (boxAt boxes i) (PointList P i)) (i : Nat) (I : i<470) :
    LiteralFace (PointList P) (faceAt P i) ∧
      ∀ l,FrontierLabel (PointList P) (faceAt P i) l↔l=(pairAt i).1∨l=(pairAt i).2 := by
  let j := i/2
  have J : j<235 := by unfold j; omega
  have T := _root_.of_decide_eq_true (List.all_eq_true.mp checked_shift_labels j (List.mem_range.mpr J))
  unfold faceAt
  by_cases K : i%2=1
  · rw [ite_eq_left K]
    have G := rotation_arrangement P A U H j
    refine ⟨image_literal G _ (literal_cap M),fun l=>?_⟩
    have Q := cap_image_labels G M l
    have L := Prod.mk.inj T.1
    rw [L.1,L.2] at Q
    have P' : pairAt i=witness true j := by unfold pairAt; rw [K]; rfl
    rw [P']
    exact Q
  · rw [ite_eq_right K]
    have G := reflection_arrangement P O A U H (2+(j:Int))
    refine ⟨image_literal G _ (literal_cap M),fun l=>?_⟩
    have Q := cap_image_labels G M l
    have L := Prod.mk.inj T.2
    rw [L.1,L.2] at Q
    have P' : pairAt i=witness false j := by
      have Z : i%2=0 := by omega
      unfold pairAt
      rw [Z]
      rfl
    rw [P']
    exact Q

theorem faceAt_injective (P : Int→Completion×Completion)
    (O : P 0=(1,0)) (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : ∀ i,normSq (P i).1 (P i).2=1) (H : P 235=(-1,0))
    (M : ∀ i<235,Covers s (boxAt boxes i) (PointList P i)) :
    Function.Injective (fun i : Fin 470=>faceAt P i.val) := by
  intro i j E
  have E' : faceAt P i.val=faceAt P j.val := E
  have Li := (faceAt_valid_and_labels P O A U H M i.val i.isLt).2
  have Lj := (faceAt_valid_and_labels P O A U H M j.val j.isLt).2
  have Si := sizes_member (pairAt i.val) (pairAt_mem i.val i.isLt)
  have Sj := sizes_member (pairAt j.val) (pairAt_mem j.val j.isLt)
  have A : FrontierLabel (PointList P) (faceAt P i.val) (pairAt i.val).1 := (Li _).mpr (Or.inl rfl)
  have B : FrontierLabel (PointList P) (faceAt P i.val) (pairAt i.val).2 := (Li _).mpr (Or.inr rfl)
  rw [E'] at A B
  have X : (pairAt i.val).1=(pairAt j.val).1 := by
    rcases (Lj _).mp A with C|C
    · exact C
    · have N := congrArg chordSize C
      omega
  have Y : (pairAt i.val).2=(pairAt j.val).2 := by
    rcases (Lj _).mp B with C|C
    · have N := congrArg chordSize C
      omega
    · exact C
  exact Fin.ext (pairAt_injective _ _ i.isLt j.isLt (Prod.ext X Y))

theorem image_inverse {g h : Pt→Pt} (L : ∀ x,h (g x)=x) (S : Pt→Prop) :
    Image h (Image g S)=S := by
  funext p
  apply propext
  constructor
  · rintro ⟨q,⟨x,X,rfl⟩,Eq⟩
    rw [L] at Eq
    exact Eq ▸ X
  · intro P
    exact ⟨g p,⟨p,P,rfl⟩,L p⟩

theorem rot_left_inverse (P : Int→Completion×Completion)
    (O : P 0=(1,0)) (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (t : Int) (x : Pt) :
    Rot P (-t) (Rot P t x)=x := by
  have X : pt P (-t)*pt P t=1 := by
    rw [←plus P A,show -t+t=0 by omega]
    unfold pt
    rw [Int.mul_zero,O]
    rfl
  unfold Rot
  rw [←Semiring.mul_assoc,X,Semiring.one_mul]

theorem ref_left_inverse (P : Int→Completion×Completion)
    (U : ∀ i,normSq (P i).1 (P i).2=1) (t : Int) (x : Pt) :
    Ref P t (Ref P t x)=x := by
  have X : pt P t*conj (pt P t)=1 := by
    rw [mul_conj,PhaseDihedral.unit P U]
    rfl
  unfold Ref
  rw [conj_mul,conj_twice,←Semiring.mul_assoc,X,Semiring.one_mul]

theorem phase_idx (P : Int→Completion×Completion)
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (H : P 235=(-1,0)) (t : Int) :
    pt P (idx t : Int)=pt P t := by rw [idx_cast,reduce P A 235 H]

theorem phase_ref_idx (P : Int→Completion×Completion)
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (H : P 235=(-1,0)) (t : Int) :
    pt P (2+(idx (t-2):Int))=pt P t := by
  rw [←reduce P A 235 H (2+(idx (t-2):Int)),idx_cast,Int.add_emod_emod]
  have E : 2+(t-2)=t := by omega
  rw [E,reduce P A 235 H]

theorem literal_faceAt_surj (P : Int→Completion×Completion) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P 470=(-1,0)) (S : ∀ j,0<j→j<470→0<(P j).2)
    (M : ∀ i<235,Covers s (boxAt boxes i) (PointList (half P) i))
    (C : CompleteReduced (PointList (half P))) (F : Pt→Prop)
    (L : LiteralFace (PointList (half P)) F) :
    ∃ i : Fin 470, faceAt (half P) i.val=F := by
  let Q := half P
  have O' : Q 0=(1,0) := O
  have A' : ∀ i j,Q (i+j)=cmul (Q i) (Q j) := half_add P A
  have U' (i : Int) : normSq (Q i).1 (Q i).2=1 := U (2*i)
  have H' : Q 235=(-1,0) := H
  obtain ⟨g,f,⟨t,⟨_,G⟩|⟨_,G⟩⟩,_,Eq⟩ := literal_faces_are_single_dihedral_orbit P O A U H S M C F L
  · have Eq' : Image (Rot Q t) F=OpenCap (PointList Q) := by rw [G] at Eq; exact Eq
    have Inv := image_inverse (rot_left_inverse Q O' A' t) F
    change Image (Rot Q (-t)) (Image (Rot Q t) F)=F at Inv
    rw [Eq'] at Inv
    let j := idx (-t)
    have J : j<235 := idx_bound _
    refine ⟨⟨2*j+1,by omega⟩,?_⟩
    change faceAt Q (2*j+1)=F
    unfold faceAt
    rw [ite_eq_left (by omega),show (2*j+1)/2=j by omega]
    unfold Rot at Inv ⊢
    rw [phase_idx Q A' H' (-t)]
    exact Inv
  · have Eq' : Image (Ref Q t) F=OpenCap (PointList Q) := by rw [G] at Eq; exact Eq
    have Inv := image_inverse (ref_left_inverse Q U' t) F
    change Image (Ref Q t) (Image (Ref Q t) F)=F at Inv
    rw [Eq'] at Inv
    let j := idx (t-2)
    have J : j<235 := idx_bound _
    refine ⟨⟨2*j,by omega⟩,?_⟩
    change faceAt Q (2*j)=F
    unfold faceAt
    rw [ite_eq_right (by omega),show (2*j)/2=j by omega]
    unfold Ref at Inv ⊢
    rw [phase_ref_idx Q A' H' t]
    exact Inv

theorem exact_faces_given_complete_census (P : Int→Completion×Completion) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P 470=(-1,0)) (S : ∀ j,0<j→j<470→0<(P j).2)
    (M : ∀ i<235,Covers s (boxAt boxes i) (PointList (half P) i))
    (C : CompleteReduced (PointList (half P))) :
    ∃ enum : Fin 470→Pt→Prop, Function.Injective enum ∧
      ∀ F,LiteralFace (PointList (half P)) F↔∃ i,enum i=F := by
  have O' : half P 0=(1,0) := O
  have H' : half P 235=(-1,0) := H
  have U' (i : Int) : normSq (half P i).1 (half P i).2=1 := U (2*i)
  refine ⟨fun i=>faceAt (half P) i.val, faceAt_injective _ O' (half_add P A) U' H' M,?_⟩
  intro F
  constructor
  · exact literal_faceAt_surj P O A U H S M C F
  · rintro ⟨i,rfl⟩
    exact (faceAt_valid_and_labels _ O' (half_add P A) U' H' M i.val i.isLt).1

end A359009.CapExactEnumeration235
