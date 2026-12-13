import CapArrangementIso
import PhaseDihedral

namespace A359009.CapLabelPermutation
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open A359009.RadicalPower PhaseDihedral CapArrangement CapTopoIso CapArrangementIso

abbrev Pt := ComplexPair Completion

def sorted (a b : Nat) : Label := if a<b then (a,b) else (b,a)
def permute (f : Nat→Nat) (k : Label) : Label := sorted (f k.1) (f k.2)
structure Perm (f : Nat→Nat) : Prop where
  bound : ∀ i,i<235→f i<235
  inj : ∀ i j,i<235→j<235→f i=f j→i=j
  surj : ∀ i,i<235→∃ j,j<235∧f j=i

theorem sorted_valid (a b : Nat) (A : a<235) (B : b<235) (N : a≠b) : sorted a b∈labels := by
  unfold sorted
  split
  · exact (label_iff _ _).mpr ⟨by omega,B⟩
  · exact (label_iff _ _).mpr ⟨by omega,A⟩

theorem perm_valid {f : Nat→Nat} (F : Perm f) (k : Label) (K : k∈labels) :
    permute f k∈labels := by
  obtain ⟨A,B⟩ := (label_iff k.1 k.2).mp K
  exact sorted_valid _ _ (F.bound _ (by omega)) (F.bound _ B)
    (fun q=>by have W := F.inj _ _ (by omega) B q; omega)

theorem perm_inj {f : Nat→Nat} (F : Perm f) (k l : Label) (K : k∈labels) (L : l∈labels)
    (E : permute f k=permute f l) : k=l := by
  obtain ⟨A,B⟩ := (label_iff k.1 k.2).mp K
  obtain ⟨C,D⟩ := (label_iff l.1 l.2).mp L
  have Ak : k.1<235 := by omega
  have Al : l.1<235 := by omega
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

theorem perm_surj {f : Nat→Nat} (F : Perm f) (k : Label) (K : k∈labels) :
    ∃ l,l∈labels∧permute f l=k := by
  obtain ⟨A,B⟩ := (label_iff k.1 k.2).mp K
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

theorem sorted_power (P : Nat→Pt) (a b : Nat) (x : Pt) :
    pw P (sorted a b) x=residual (P a) (P b) x := by
  unfold pw sorted
  split
  · rfl
  · unfold residual
    exact dot_symm _ _

def idx (t : Int) : Nat := (t%235).toNat
theorem idx_cast (t : Int) : ((idx t:Nat):Int)=t%235 := by unfold idx; omega
theorem idx_bound (t : Int) : idx t<235 := by have := idx_cast t; omega
theorem idx_eq_nat (i : Nat) (H : i<235) : idx i=i := by
  have E := idx_cast (i:Int)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at E
  omega
def rotate (t : Int) (i : Nat) : Nat := idx ((i:Int)+t)
def reflect (t : Int) (i : Nat) : Nat := idx (t-(i:Int))
theorem rotate_inv (t : Int) (i : Nat) (H : i<235) : rotate (-t) (rotate t i)=i := by
  have E := idx_cast ((i:Int)+t)
  unfold rotate
  rw [E]
  have K : (((i:Int)+t)%235+ -t)%235=(i:Int)%235 := by rw [Int.emod_add_emod]; congr 1; omega
  unfold idx
  rw [K,Int.emod_eq_of_lt (by omega) (by omega)]
  omega
theorem reflect_inv (t : Int) (i : Nat) (H : i<235) : reflect t (reflect t i)=i := by
  have E := idx_cast (t-(i:Int))
  unfold reflect
  rw [E]
  have K : (t-(t-(i:Int))%235)%235=(i:Int)%235 := by rw [Int.sub_emod_emod]; congr 1; omega
  unfold idx
  rw [K,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem rotate_perm (t : Int) : Perm (rotate t) := by
  refine ⟨fun i _=>idx_bound _,?_,?_⟩
  · intro i j I J E
    have A := congrArg (rotate (-t)) E
    rwa [rotate_inv t i I,rotate_inv t j J] at A
  · intro i I
    exact ⟨rotate (-t) i,idx_bound _,by simpa using rotate_inv (-t) i I⟩

theorem reflect_perm (t : Int) : Perm (reflect t) := by
  refine ⟨fun i _=>idx_bound _,?_,?_⟩
  · intro i j I J E
    have A := congrArg (reflect t) E
    rwa [reflect_inv t i I,reflect_inv t j J] at A
  · intro i I
    exact ⟨reflect t i,idx_bound _,reflect_inv t i I⟩

end A359009.CapLabelPermutation
