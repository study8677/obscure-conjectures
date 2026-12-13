import OddPolygonCandidate
import CapCandidateNormalize

namespace A359009.OddPolygonNormalization
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCandidate CanonicalRunReplay
open GapSymmetry (Gaps)
open CapLabelPermutation (sorted permute)
open CapCandidateNormalize (canon eqPair_canon)

theorem perm_labels_translation (n : Nat) (t : Int) (a b : Nat) :
    canon (GapSymmetry.mapLabel n (fun x=>x+t) (a,b))=permute (rotate n t) (a,b) := rfl
theorem perm_labels_reflection (n : Nat) (t : Int) (a b : Nat) :
    canon (GapSymmetry.mapLabel n (fun x=>t-x) (a,b))=permute (reflect n t) (a,b) := rfl

theorem normalized_sep_candidate (n : Nat) (P : Int→Completion×Completion) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P n=(-1,0)) (a b c : Nat) (a0 : 0<a) (ab : a<b) (bc : b<c) (cn : c<n)
    (C : Candidate n (Pts P) (0,a) (b,c)) :
    ∃ i j k : Nat,0<i∧i<j∧j<k∧k<n∧firstLabel i j≤k∧k<pastLabel n i j∧
      Candidate n (Pts P) (0,i) (j,k) := by
  let G : Gaps := ⟨a,(b:Int)-a,(c:Int)-b,n-(c:Int)⟩
  have Gp : GapSymmetry.positive G := by unfold GapSymmetry.positive G; dsimp; omega
  have Gn : GapSymmetry.order G=(n:Int) := by unfold GapSymmetry.order G; dsimp; omega
  have Gl : GapSymmetry.labels G=((0,(a:Int)),((b:Int),(c:Int))) := by
    unfold GapSymmetry.labels G
    dsimp only
    congr 2 <;> omega
  obtain ⟨K,g,Kp,Kn,Kread,F,L⟩ := GapSymmetry.normalize G Gp
  rw [Gn,Gl] at L
  let i := K.x.toNat
  let j := (K.x+K.y).toNat
  let k := (K.x+K.y+K.z).toNat
  have Fp := GapSymmetry.reduced_window K Kp Kread
  dsimp only at Fp
  rw [Kn,Gn] at Fp
  have Q : ((i:Int)=K.x) ∧ ((j:Int)=K.x+K.y) ∧ ((k:Int)=K.x+K.y+K.z) := by
    unfold i j k
    unfold GapSymmetry.positive at Kp
    obtain ⟨A,B,C,D⟩ := Kp
    omega
  have J : 0<i∧i<j∧j<k∧k<n∧firstLabel i j≤k∧k<pastLabel n i j := by
    unfold firstLabel pastLabel
    omega
  have Kl : GapSymmetry.labels K=((0,(i:Int)),((j:Int),(k:Int))) := by
    unfold GapSymmetry.labels
    rw [Q.1,Q.2.1,Q.2.2]
  rw [Kl] at L
  have Norm (e : Nat→Nat) (H :
      (permute e (0,a)=(0,i) ∧ permute e (b,c)=(j,k))∨
      (permute e (0,a)=(j,k) ∧ permute e (b,c)=(0,i)))
      (D : Candidate n (Pts P) (permute e (0,a)) (permute e (b,c))) :
      Candidate n (Pts P) (0,i) (j,k) := by
    rcases H with ⟨A,B⟩|⟨A,B⟩
    · rwa [A,B] at D
    · rw [A,B] at D
      exact candidate_swap D
  have V := eqPair_canon _ _ L
  have E1 : canon (0,(i:Int))=(0,i) := by
    change sorted 0 i=(0,i)
    unfold sorted
    rw [ite_eq_left J.1]
  have E2 : canon ((j:Int),(k:Int))=(j,k) := by
    change sorted j k=(j,k)
    unfold sorted
    rw [ite_eq_left J.2.2.1]
  refine ⟨i,j,k,J.1,J.2.1,J.2.2.1,J.2.2.2.1,J.2.2.2.2.1,J.2.2.2.2.2,?_⟩
  rcases F with ⟨t,rfl⟩|⟨t,rfl⟩
  · change (canon (GapSymmetry.mapLabel n (fun x=>x+t) (0,(a:Int)))=canon (0,(i:Int)) ∧
      canon (GapSymmetry.mapLabel n (fun x=>x+t) ((b:Int),(c:Int)))=canon ((j:Int),(k:Int)))∨
      (canon (GapSymmetry.mapLabel n (fun x=>x+t) (0,(a:Int)))=canon ((j:Int),(k:Int)) ∧
      canon (GapSymmetry.mapLabel n (fun x=>x+t) ((b:Int),(c:Int)))=canon (0,(i:Int))) at V
    have E0 := perm_labels_translation n t 0 a
    change canon (GapSymmetry.mapLabel n (fun x=>x+t) (0,(a:Int)))=permute (rotate n t) (0,a) at E0
    rw [E1,E2,E0,perm_labels_translation n t b c] at V
    exact Norm (rotate n t) V (candidate_rotate n (by omega) P A U H t _ _ C)
  · change (canon (GapSymmetry.mapLabel n (fun x=>t-x) (0,(a:Int)))=canon (0,(i:Int)) ∧
      canon (GapSymmetry.mapLabel n (fun x=>t-x) ((b:Int),(c:Int)))=canon ((j:Int),(k:Int)))∨
      (canon (GapSymmetry.mapLabel n (fun x=>t-x) (0,(a:Int)))=canon ((j:Int),(k:Int)) ∧
      canon (GapSymmetry.mapLabel n (fun x=>t-x) ((b:Int),(c:Int)))=canon (0,(i:Int))) at V
    have E0 := perm_labels_reflection n t 0 a
    change canon (GapSymmetry.mapLabel n (fun x=>t-x) (0,(a:Int)))=permute (reflect n t) (0,a) at E0
    rw [E1,E2,E0,perm_labels_reflection n t b c] at V
    exact Norm (reflect n t) V (candidate_reflect n (by omega) P O A U H t _ _ C)


theorem rotate_to_zero_left (n : Nat) (i j : Nat) (L : i≤j) (U : j<n) :
    rotate n (-(i:Int)) j=j-i := by
  have E := idx_cast n (by omega) ((j:Int)+ -(i:Int))
  have W : 0≤(j:Int)+ -(i:Int) := by omega
  have X : (j:Int)+ -(i:Int)<n := by omega
  rw [Int.emod_eq_of_lt W X] at E
  unfold rotate
  omega

theorem rotate_to_zero_right (n : Nat) (i j : Nat) (L : j<i) (U : i<n) :
    rotate n (-(i:Int)) j=n+j-i := by
  have E := idx_cast n (by omega) ((j:Int)+ -(i:Int))
  have R : (j:Int)+ -(i:Int)=((n:Int)+j-i)-n := by omega
  have K : ((j:Int)+ -(i:Int))%n=(n:Int)+j-i := by
    rw [R,GapSymmetry.negative_mod _ _ (by omega) (by omega)]
  rw [K] at E
  unfold rotate
  omega

def Noninterleaved (a b : Label) : Prop :=
  a.2<b.1∨b.2<a.1∨(a.1<b.1∧b.2<a.2)∨(b.1<a.1∧a.2<b.2)

theorem separated_image (n : Nat) (P : Int→Completion×Completion)
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P n=(-1,0)) (a b c d : Nat) (ab : a<b) (bc : b<c) (cd : c<d) (dn : d<n)
    (C : Candidate n (Pts P) (a,b) (c,d)) :
    Candidate n (Pts P) (0,b-a) (c-a,d-a) := by
  have N := candidate_rotate n (by omega) P A U H (-(a:Int)) _ _ C
  have map1 : permute (rotate n (-(a:Int))) (a,b)=(0,b-a) := by
    unfold permute
    dsimp only
    rw [rotate_to_zero_left n a a (by omega) (by omega),Nat.sub_self,
      rotate_to_zero_left n a b (by omega) (by omega)]
    exact ite_eq_left (show 0<b-a by omega)
  have map2 : permute (rotate n (-(a:Int))) (c,d)=(c-a,d-a) := by
    unfold permute
    dsimp only
    rw [rotate_to_zero_left n a c (by omega) (by omega),rotate_to_zero_left n a d (by omega) (by omega)]
    exact ite_eq_left (show c-a<d-a by omega)
  rw [map1,map2] at N
  exact N

theorem nested_image (n : Nat) (P : Int→Completion×Completion)
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P n=(-1,0)) (a b c d : Nat) (ab : a<b) (bc : b<c) (cd : c<d) (dn : d<n)
    (C : Candidate n (Pts P) (a,d) (b,c)) :
    Candidate n (Pts P) (0,c-b) (d-b,n+a-b) := by
  have N := candidate_swap (candidate_rotate n (by omega) P A U H (-(b:Int)) _ _ C)
  have map1 : permute (rotate n (-(b:Int))) (b,c)=(0,c-b) := by
    unfold permute
    dsimp only
    rw [rotate_to_zero_left n b b (by omega) (by omega),Nat.sub_self,
      rotate_to_zero_left n b c (by omega) (by omega)]
    exact ite_eq_left (show 0<c-b by omega)
  have map2 : permute (rotate n (-(b:Int))) (a,d)=(d-b,n+a-b) := by
    unfold permute
    dsimp only
    rw [rotate_to_zero_right n b a (by omega) (by omega),rotate_to_zero_left n b d (by omega) (by omega)]
    exact ite_eq_right (show ¬n+a-b<d-b by omega)
  rw [map1,map2] at N
  exact N

theorem reduced_of_noninterleaved (n : Nat) (P : Int→Completion×Completion) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P n=(-1,0)) (a b : Label) (C : Candidate n (Pts P) a b)
    (E : Noninterleaved a b) :
    ∃ i j k : Nat,0<i∧i<j∧j<k∧k<n∧firstLabel i j≤k∧k<pastLabel n i j∧
      Candidate n (Pts P) (0,i) (j,k) := by
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  have ⟨I,J⟩ := C.1
  have ⟨K,L⟩ := C.2.1
  change i<j at I
  change j<n at J
  change k<l at K
  change l<n at L
  change j<k∨l<i∨(i<k∧l<j)∨(k<i∧j<l) at E
  rcases E with E|E|E|E
  · exact normalized_sep_candidate n P O A U H (j-i) (k-i) (l-i)
      (by omega) (by omega) (by omega) (by omega)
      (separated_image n P A U H i j k l I E K L C)
  · exact normalized_sep_candidate n P O A U H (l-k) (i-k) (j-k)
      (by omega) (by omega) (by omega) (by omega)
      (separated_image n P A U H k l i j K E I J (candidate_swap C))
  · exact normalized_sep_candidate n P O A U H (l-k) (j-k) (n+i-k)
      (by omega) (by omega) (by omega) (by omega)
      (nested_image n P A U H i k l j E.1 K E.2 J C)
  · exact normalized_sep_candidate n P O A U H (j-i) (l-i) (n+k-i)
      (by omega) (by omega) (by omega) (by omega)
      (nested_image n P A U H k i j l E.1 I E.2 L (candidate_swap C))

theorem no_noninterleaved_of_census (n : Nat) (P : Int→Completion×Completion) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P n=(-1,0)) (a b : Label) (C : Candidate n (Pts P) a b) (E : Noninterleaved a b)
    (T : ∀ i j k : Nat,0<i→i<j→j<k→k<n→firstLabel i j≤k→k<pastLabel n i j→
      CanonicalRowReplay.CutOrSingle n (Pts P) i j k) : False := by
  obtain ⟨i,j,k,I,J,K,L,M,N,D⟩ := reduced_of_noninterleaved n P O A U H a b C E
  exact cut_excludes_candidate (T i j k I J K L M N) D

end A359009.OddPolygonNormalization
