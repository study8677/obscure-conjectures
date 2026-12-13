import PhaseDihedral
import CapPhaseIso

namespace A359009.OddPolygonCandidate
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open PhaseDihedral RadicalPower CapPhaseIso UnlabelledChords
open CapLabelPermutation (sorted permute)

abbrev Pt := ComplexPair Completion
abbrev Label := Nat×Nat

def Valid (n : Nat) (k : Label) : Prop := k.1<k.2∧k.2<n

def Pts (P : Int→Completion×Completion) (i : Nat) : Pt := pt P i

noncomputable def Power (P : Nat→Pt) (k : Label) (x : Pt) : Completion :=
  residual (P k.1) (P k.2) x

def Candidate (n : Nat) (P : Nat→Pt) (a b : Label) : Prop :=
  Valid n a ∧ Valid n b ∧ a≠b ∧
    ∃ x y : Pt,x≠y ∧ Power P a x=0∧Power P b x=0∧Power P a y=0∧Power P b y=0∧
      ∀ c,Valid n c→c≠a→c≠b→¬(Power P c x*Power P c y<0)

theorem candidate_swap {n : Nat} {P : Nat→Pt} {a b : Label} :
    Candidate n P a b→Candidate n P b a := by
  rintro ⟨A,B,N,x,y,E,X,XX,Y,YY,All⟩
  exact ⟨B,A,N.symm,x,y,E,XX,X,YY,Y,fun c Q L K=>All c Q K L⟩

theorem cut_excludes_candidate {n : Nat} {P : Nat→Pt} {a b c : Nat}
    (S : CanonicalRowReplay.CutOrSingle n P a b c) : ¬Candidate n P (0,a) (b,c) := by
  rintro ⟨_,_,_,x,y,N,U,V,W,X,H⟩
  obtain ⟨e,f,⟨E,F,K,L⟩,Q⟩ := S x y N U V W X
  exact H (e,f) ⟨E,F⟩ K L Q

def idx (n : Nat) (t : Int) : Nat := (t%(n:Int)).toNat

theorem idx_cast (n : Nat) (N : 0<n) (t : Int) : ((idx n t:Nat):Int)=t%(n:Int) := by
  unfold idx
  have I := Int.emod_nonneg t (show (n:Int)≠0 by omega)
  omega

theorem idx_bound (n : Nat) (N : 0<n) (t : Int) : idx n t<n := by
  have A := idx_cast n N t
  have B := Int.emod_lt_of_pos t (show (0:Int)<n by omega)
  omega

def rotate (n : Nat) (t : Int) (i : Nat) : Nat := idx n ((i:Int)+t)
def reflect (n : Nat) (t : Int) (i : Nat) : Nat := idx n (t-i)

structure Perm (n : Nat) (f : Nat→Nat) : Prop where
  bound : ∀ i,i<n→f i<n
  inj : ∀ i j,i<n→j<n→f i=f j→i=j
  surj : ∀ i,i<n→∃ j,j<n∧f j=i

theorem sorted_valid {n : Nat} (a b : Nat) (A : a<n) (B : b<n) (N : a≠b) :
    Valid n (sorted a b) := by
  unfold sorted
  split
  · exact ⟨by omega,B⟩
  · exact ⟨by omega,A⟩

theorem perm_valid {n : Nat} {f : Nat→Nat} (F : Perm n f) (k : Label) (K : Valid n k) :
    Valid n (permute f k) := by
  obtain ⟨A,B⟩ := K
  exact sorted_valid _ _ (F.bound _ (by omega)) (F.bound _ B)
    (fun q=>by have W := F.inj _ _ (by omega) B q; omega)

theorem perm_inj {n : Nat} {f : Nat→Nat} (F : Perm n f) (k l : Label) (K : Valid n k) (L : Valid n l)
    (E : permute f k=permute f l) : k=l := by
  obtain ⟨A,B⟩ := K
  obtain ⟨C,D⟩ := L
  have Ak : k.1<n := by omega
  have Al : l.1<n := by omega
  unfold permute sorted at E
  split at E <;> split at E
  · obtain ⟨I,J⟩ := Prod.mk.inj E
    exact Prod.ext (F.inj _ _ Ak Al I) (F.inj _ _ B D J)
  · obtain ⟨I,J⟩ := Prod.mk.inj E
    have E := F.inj _ _ Ak D I
    have G := F.inj _ _ B Al J
    omega
  · obtain ⟨I,J⟩ := Prod.mk.inj E
    have E := F.inj _ _ B Al I
    have G := F.inj _ _ Ak D J
    omega
  · obtain ⟨I,J⟩ := Prod.mk.inj E
    exact Prod.ext (F.inj _ _ Ak Al J) (F.inj _ _ B D I)

theorem perm_surj {n : Nat} {f : Nat→Nat} (F : Perm n f) (k : Label) (K : Valid n k) :
    ∃ l,Valid n l∧permute f l=k := by
  obtain ⟨A,B⟩ := K
  obtain ⟨a,a0,E⟩ := F.surj k.1 (by omega)
  obtain ⟨b,b0,G⟩ := F.surj k.2 B
  have N : a≠b := by intro Q; rw [Q,G] at E; omega
  refine ⟨sorted a b,sorted_valid _ _ a0 b0 N,?_⟩
  unfold permute sorted
  split
  · change (if f a<f b then (f a,f b) else (f b,f a))=k
    rw [E,G,ite_eq_left A]
  · change (if f b<f a then (f b,f a) else (f a,f b))=k
    rw [E,G,ite_eq_right (show ¬k.2<k.1 by omega)]

theorem rotate_inv (n : Nat) (N : 0<n) (t : Int) (i : Nat) (H : i<n) :
    rotate n (-t) (rotate n t i)=i := by
  unfold rotate
  rw [idx_cast n N]
  have K : (((i:Int)+t)%(n:Int)+ -t)%(n:Int)=(i:Int)%(n:Int) := by
    rw [Int.emod_add_emod]
    congr 1
    omega
  unfold idx
  rw [K,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem reflect_inv (n : Nat) (N : 0<n) (t : Int) (i : Nat) (H : i<n) :
    reflect n t (reflect n t i)=i := by
  unfold reflect
  rw [idx_cast n N]
  have K : (t-(t-(i:Int))%(n:Int))%(n:Int)=(i:Int)%(n:Int) := by
    rw [Int.sub_emod_emod]
    congr 1
    omega
  unfold idx
  rw [K,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem rotate_perm (n : Nat) (N : 0<n) (t : Int) : Perm n (rotate n t) := by
  refine ⟨fun _ _=>idx_bound n N _,?_,?_⟩
  · intro i j I J E
    have A := congrArg (rotate n (-t)) E
    rwa [rotate_inv n N t i I,rotate_inv n N t j J] at A
  · intro i I
    exact ⟨rotate n (-t) i,idx_bound n N _,by simpa using rotate_inv n N (-t) i I⟩

theorem reflect_perm (n : Nat) (N : 0<n) (t : Int) : Perm n (reflect n t) := by
  refine ⟨fun _ _=>idx_bound n N _,?_,?_⟩
  · intro i j I J E
    have A := congrArg (reflect n t) E
    rwa [reflect_inv n N t i I,reflect_inv n N t j J] at A
  · intro i I
    exact ⟨reflect n t i,idx_bound n N _,reflect_inv n N t i I⟩

theorem sorted_power (P : Nat→Pt) (a b : Nat) (x : Pt) :
    Power P (sorted a b) x=residual (P a) (P b) x := by
  unfold Power sorted
  split
  · rfl
  · unfold residual
    exact dot_symm _ _

theorem candidate_map {n : Nat} {P : Nat→Pt} {g : Pt→Pt} {f : Nat→Nat}
    (F : Perm n f) (I : Function.Injective g)
    (M : ∀ k,Valid n k→∀ x,Power P (permute f k) (g x)=Power P k x)
    {a b : Label} (C : Candidate n P a b) : Candidate n P (permute f a) (permute f b) := by
  obtain ⟨A,B,N,x,y,E,X,XX,Y,YY,All⟩ := C
  refine ⟨perm_valid F a A,perm_valid F b B,fun Q=>N (perm_inj F _ _ A B Q),g x,g y,
    fun Q=>E (I Q),by rwa [M a A],by rwa [M b B],by rwa [M a A],by rwa [M b B],?_⟩
  intro c H Q R
  obtain ⟨l,L,rfl⟩ := perm_surj F c H
  rw [M l L,M l L]
  exact All l L (fun E=>Q (congrArg (permute f) E)) (fun E=>R (congrArg (permute f) E))

theorem candidate_rotate (n : Nat) (N : 0<n) (P : Int→Completion×Completion)
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P n=(-1,0)) (t : Int) (a b : Label) (C : Candidate n (Pts P) a b) :
    Candidate n (Pts P) (permute (rotate n t) a) (permute (rotate n t) b) := by
  apply candidate_map (rotate_perm n N t)
    (rotation_inj _ (PhaseDihedral.unit P U t)) _ C
  intro k _ x
  unfold permute
  rw [sorted_power]
  unfold Pts rotate Power
  rw [idx_cast n N,idx_cast n N]
  exact translated_powers P A U n H t k.1 k.2 x

theorem candidate_reflect (n : Nat) (N : 0<n) (P : Int→Completion×Completion)
    (O : P 0=(1,0)) (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P n=(-1,0)) (t : Int) (a b : Label) (C : Candidate n (Pts P) a b) :
    Candidate n (Pts P) (permute (reflect n t) a) (permute (reflect n t) b) := by
  apply candidate_map (reflect_perm n N t)
    (reflect_inj _ (PhaseDihedral.unit P U t)) _ C
  intro k _ x
  unfold permute
  rw [sorted_power]
  unfold Pts reflect Power
  rw [idx_cast n N,idx_cast n N]
  exact reflected_powers P O A U n H t k.1 k.2 x

end A359009.OddPolygonCandidate
