import CapPairCandidate

namespace A359009.CapCandidateNormalize
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapArrangement CapArrangementIso CapLabelPermutation CapPhaseIso CapPairCandidate CanonicalRunReplay
open A359009.GapSymmetry (Gaps)

abbrev Pt := ComplexPair Completion

def canon (q : Int×Int) : Label := sorted q.1.toNat q.2.toNat

theorem sorted_symm (u v : Nat) : sorted u v=sorted v u := by
  unfold sorted
  split <;> split <;> grind

theorem eqChord_canon (x y : GapSymmetry.Label) (A : GapSymmetry.eqChord x y) :
    canon x=canon y := by
  rcases A with rfl|H
  · rfl
  · rw [H]
    exact sorted_symm _ _

theorem eqPair_canon (x y : GapSymmetry.Pair) (E : GapSymmetry.eqPair x y) :
    (canon x.1=canon y.1∧canon x.2=canon y.2)∨
    (canon x.1=canon y.2∧canon x.2=canon y.1) := by
  rcases E with ⟨A,B⟩|⟨A,B⟩
  · exact Or.inl ⟨eqChord_canon _ _ A,eqChord_canon _ _ B⟩
  · exact Or.inr ⟨eqChord_canon _ _ A,eqChord_canon _ _ B⟩

theorem perm_labels_translation (t : Int) (a b : Nat) :
    canon (GapSymmetry.mapLabel 235 (fun x=>x+t) (a,b))=permute (rotate t) (a,b) := rfl
theorem perm_labels_reflection (t : Int) (a b : Nat) :
    canon (GapSymmetry.mapLabel 235 (fun x=>t-x) (a,b))=permute (reflect t) (a,b) := rfl

def MapsPair (f : Nat→Nat) (a b c d : Label) : Prop :=
  (permute f a=c ∧ permute f b=d) ∨ (permute f a=d ∧ permute f b=c)

def IsDihedral (f : Nat→Nat) : Prop :=
  (∃ t : Int, f=rotate t) ∨ (∃ t : Int, f=reflect t)

theorem permute_comp (f g : Nat→Nat) (a : Label) :
    permute f (permute g a)=permute (f ∘ g) a := by
  unfold permute
  cases a with
  | mk x y =>
    change sorted (f (sorted (g x) (g y)).1) (f (sorted (g x) (g y)).2)=_
    unfold sorted
    split <;> split <;> split <;> grind

theorem maps_trans {f g : Nat→Nat} {a b c d e h : Label}
    (F : MapsPair f a b c d) (G : MapsPair g c d e h) :
    MapsPair (g ∘ f) a b e h := by
  unfold MapsPair at *
  rw [←permute_comp g f a,←permute_comp g f b]
  rcases F with ⟨A,B⟩|⟨A,B⟩
  · rw [A,B]
    exact G
  · rw [A,B]
    rcases G with ⟨C,D⟩|⟨C,D⟩
    · exact Or.inr ⟨D,C⟩
    · exact Or.inl ⟨D,C⟩

theorem maps_swap_input {f : Nat→Nat} {a b c d : Label}
    (H : MapsPair f a b c d) : MapsPair f b a c d := by
  unfold MapsPair at *
  rcases H with ⟨A,B⟩|⟨A,B⟩
  · exact Or.inr ⟨B,A⟩
  · exact Or.inl ⟨B,A⟩

theorem dihedral_after_rotate {f : Nat→Nat} (F : IsDihedral f) (t : Int) :
    IsDihedral (f ∘ rotate t) := by
  rcases F with ⟨r,rfl⟩|⟨r,rfl⟩
  · refine Or.inl ⟨t+r,funext (fun i=>?_ )⟩
    change idx (((idx ((i:Int)+t) : Nat) : Int)+r)=idx ((i:Int)+(t+r))
    rw [idx_cast]
    unfold idx
    rw [Int.emod_add_emod]
    congr 2
    omega
  · refine Or.inr ⟨r-t,funext (fun i=>?_ )⟩
    change idx (r-((idx ((i:Int)+t) : Nat) : Int))=idx (r-t-(i:Int))
    rw [idx_cast]
    unfold idx
    rw [Int.sub_emod_emod]
    congr 2
    omega

theorem normalized_sep_candidate (P : Int→Completion×Completion) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P 235=(-1,0)) (a b c : Nat) (a0 : 0<a) (ab : a<b) (bc : b<c) (cn : c<235)
    (C : Candidate (PointList P) (0,a) (b,c)) :
    ∃ i j k : Nat,0<i∧i<j∧j<k∧k<235∧firstLabel i j≤k∧k<pastLabel 235 i j∧
      Candidate (PointList P) (0,i) (j,k) ∧
      ∃ f, IsDihedral f ∧ MapsPair f (0,a) (b,c) (0,i) (j,k) := by
  let G : Gaps := ⟨a,(b:Int)-a,(c:Int)-b,235-(c:Int)⟩
  have Gp : GapSymmetry.positive G := by unfold GapSymmetry.positive G; dsimp; omega
  have Gn : GapSymmetry.order G=235 := by unfold GapSymmetry.order G; dsimp; omega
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
  have J : 0<i∧i<j∧j<k∧k<235∧firstLabel i j≤k∧k<pastLabel 235 i j := by
    unfold firstLabel pastLabel
    omega
  have Kl : GapSymmetry.labels K=((0,(i:Int)),((j:Int),(k:Int))) := by
    unfold GapSymmetry.labels
    rw [Q.1,Q.2.1,Q.2.2]
  rw [Kl] at L
  have Norm (e : Nat→Nat) (H :
      (permute e (0,a)=(0,i) ∧ permute e (b,c)=(j,k))∨
      (permute e (0,a)=(j,k) ∧ permute e (b,c)=(0,i)))
      (D : Candidate (PointList P) (permute e (0,a)) (permute e (b,c))) :
      Candidate (PointList P) (0,i) (j,k) := by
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
  · change (canon (GapSymmetry.mapLabel 235 (fun x=>x+t) (0,(a:Int)))=canon (0,(i:Int)) ∧
      canon (GapSymmetry.mapLabel 235 (fun x=>x+t) ((b:Int),(c:Int)))=canon ((j:Int),(k:Int)))∨
      (canon (GapSymmetry.mapLabel 235 (fun x=>x+t) (0,(a:Int)))=canon ((j:Int),(k:Int)) ∧
      canon (GapSymmetry.mapLabel 235 (fun x=>x+t) ((b:Int),(c:Int)))=canon (0,(i:Int))) at V
    have E0 := perm_labels_translation t 0 a
    change canon (GapSymmetry.mapLabel 235 (fun x=>x+t) (0,(a:Int)))=permute (rotate t) (0,a) at E0
    rw [E1,E2,E0,perm_labels_translation t b c] at V
    exact ⟨Norm (rotate t) V (candidate_iso (rotation_arrangement P A U H t) C),_,Or.inl ⟨t,rfl⟩,V⟩
  · change (canon (GapSymmetry.mapLabel 235 (fun x=>t-x) (0,(a:Int)))=canon (0,(i:Int)) ∧
      canon (GapSymmetry.mapLabel 235 (fun x=>t-x) ((b:Int),(c:Int)))=canon ((j:Int),(k:Int)))∨
      (canon (GapSymmetry.mapLabel 235 (fun x=>t-x) (0,(a:Int)))=canon ((j:Int),(k:Int)) ∧
      canon (GapSymmetry.mapLabel 235 (fun x=>t-x) ((b:Int),(c:Int)))=canon (0,(i:Int))) at V
    have E0 := perm_labels_reflection t 0 a
    change canon (GapSymmetry.mapLabel 235 (fun x=>t-x) (0,(a:Int)))=permute (reflect t) (0,a) at E0
    rw [E1,E2,E0,perm_labels_reflection t b c] at V
    exact ⟨Norm (reflect t) V (candidate_iso (reflection_arrangement P O A U H t) C),_,Or.inr ⟨t,rfl⟩,V⟩


theorem rotate_to_zero_left (i j : Nat) (L : i≤j) (U : j<235) :
    rotate (-(i:Int)) j=j-i := by
  have E := idx_cast ((j:Int)+ -(i:Int))
  have W : 0≤(j:Int)+ -(i:Int) := by omega
  have X : (j:Int)+ -(i:Int)<235 := by omega
  rw [Int.emod_eq_of_lt W X] at E
  unfold rotate
  omega

theorem rotate_to_zero_right (i j : Nat) (L : j<i) (U : i<235) :
    rotate (-(i:Int)) j=235+j-i := by
  have E := idx_cast ((j:Int)+ -(i:Int))
  have R : (j:Int)+ -(i:Int)=((235:Int)+j-i)-235 := by omega
  have K : ((j:Int)+ -(i:Int))%235=(235:Int)+j-i := by
    rw [R,GapSymmetry.negative_mod _ _ (by omega) (by omega)]
  rw [K] at E
  unfold rotate
  omega

def Noninterleaved (a b : Label) : Prop :=
  a.2<b.1∨b.2<a.1∨(a.1<b.1∧b.2<a.2)∨(b.1<a.1∧a.2<b.2)

theorem separated_image (P : Int→Completion×Completion)
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P 235=(-1,0)) (a b c d : Nat) (ab : a<b) (bc : b<c) (cd : c<d) (dn : d<235)
    (C : Candidate (PointList P) (a,b) (c,d)) :
    Candidate (PointList P) (0,b-a) (c-a,d-a) ∧
    MapsPair (rotate (-(a:Int))) (a,b) (c,d) (0,b-a) (c-a,d-a) := by
  have N := candidate_iso (rotation_arrangement P A U H (-(a:Int))) C
  have map1 : permute (rotate (-(a:Int))) (a,b)=(0,b-a) := by
    unfold permute
    dsimp only
    rw [rotate_to_zero_left a a (by omega) (by omega),Nat.sub_self,
      rotate_to_zero_left a b (by omega) (by omega)]
    exact ite_eq_left (show 0<b-a by omega)
  have map2 : permute (rotate (-(a:Int))) (c,d)=(c-a,d-a) := by
    unfold permute
    dsimp only
    rw [rotate_to_zero_left a c (by omega) (by omega),rotate_to_zero_left a d (by omega) (by omega)]
    exact ite_eq_left (show c-a<d-a by omega)
  rw [map1,map2] at N
  exact ⟨N,Or.inl ⟨map1,map2⟩⟩

theorem nested_image (P : Int→Completion×Completion)
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P 235=(-1,0)) (a b c d : Nat) (ab : a<b) (bc : b<c) (cd : c<d) (dn : d<235)
    (C : Candidate (PointList P) (a,d) (b,c)) :
    Candidate (PointList P) (0,c-b) (d-b,235+a-b) ∧
    MapsPair (rotate (-(b:Int))) (a,d) (b,c) (0,c-b) (d-b,235+a-b) := by
  have N := candidate_swap (candidate_iso (rotation_arrangement P A U H (-(b:Int))) C)
  have map1 : permute (rotate (-(b:Int))) (b,c)=(0,c-b) := by
    unfold permute
    dsimp only
    rw [rotate_to_zero_left b b (by omega) (by omega),Nat.sub_self,
      rotate_to_zero_left b c (by omega) (by omega)]
    exact ite_eq_left (show 0<c-b by omega)
  have map2 : permute (rotate (-(b:Int))) (a,d)=(d-b,235+a-b) := by
    unfold permute
    dsimp only
    rw [rotate_to_zero_right b a (by omega) (by omega),rotate_to_zero_left b d (by omega) (by omega)]
    exact ite_eq_right (show ¬235+a-b<d-b by omega)
  rw [map1,map2] at N
  exact ⟨N,Or.inr ⟨map2,map1⟩⟩

theorem reduced_of_noninterleaved (P : Int→Completion×Completion) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P 235=(-1,0)) (a b : Label) (C : Candidate (PointList P) a b)
    (E : Noninterleaved a b) :
    ∃ i j k : Nat,0<i∧i<j∧j<k∧k<235∧firstLabel i j≤k∧k<pastLabel 235 i j∧
      Candidate (PointList P) (0,i) (j,k) ∧
      ∃ f, IsDihedral f ∧ MapsPair f a b (0,i) (j,k) := by
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  have ⟨I,J⟩ := (label_iff i j).mp C.1
  have ⟨K,L⟩ := (label_iff k l).mp C.2.1
  have finish {t : Int} {a b : Nat×Nat} {x y z : Nat}
      (X : 0<x) (Y : x<y) (Z : y<z) (W : z<235)
      (C' : Candidate (PointList P) (0,x) (y,z))
      (M : MapsPair (rotate t) a b (0,x) (y,z)) :
      ∃ i j k : Nat,0<i∧i<j∧j<k∧k<235∧firstLabel i j≤k∧k<pastLabel 235 i j∧
        Candidate (PointList P) (0,i) (j,k) ∧
        ∃ f, IsDihedral f ∧ MapsPair f a b (0,i) (j,k) := by
    obtain ⟨i,j,k,I,J,K,L,M',N,C'',f,F,T⟩ := normalized_sep_candidate P O A U H x y z X Y Z W C'
    exact ⟨i,j,k,I,J,K,L,M',N,C'',_,dihedral_after_rotate F t,maps_trans M T⟩
  unfold Noninterleaved at E
  rcases E with E|E|E|E
  · obtain ⟨C',M⟩ := separated_image P A U H i j k l I E K L C
    exact finish (by omega) (by omega) (by omega) (by omega) C' M
  · obtain ⟨C',M⟩ := separated_image P A U H k l i j K E I J (candidate_swap C)
    exact finish (by omega) (by omega) (by omega) (by omega) C' (maps_swap_input M)
  · obtain ⟨C',M⟩ := nested_image P A U H i k l j E.1 K E.2 J C
    exact finish (by omega) (by omega) (by omega) (by omega) C' M
  · obtain ⟨C',M⟩ := nested_image P A U H k i j l E.1 I E.2 L (candidate_swap C)
    exact finish (by omega) (by omega) (by omega) (by omega) C' (maps_swap_input M)

end A359009.CapCandidateNormalize
