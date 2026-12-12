import ShiftedPhases

namespace EquilateralChord.ShiftedBlocks
open Lean.Grind A401089
open PrimitivePolynomial PolynomialFrobenius RootCharacterSum CRTCharacter GramTensor GenericGram TreeReduction FixedRootTables
open ZeroRootBlocks ShiftedPhases UniformBlock BlockDecomposition ScaleAdmissible
attribute [local instance] Semiring.natCast Ring.intCast
variable {A : Type} [CommRing A]

def shifted (k : Nat) (x y z : Int) : List Nat :=
  [lo k x,hi k x,lo k y,hi k y,lo k z,hi k z]

def rotate (k j : Nat) : Nat := (j+3*k)%(12*k)

theorem rotate_mod (k : Nat) (a : Int) (hk : 0<k) :
    rotate k (a%(12*(k:Int))).toNat=((a+3*(k:Int))%(12*(k:Int))).toNat := by
  have pos : 0<12*(k:Int) := by omega
  have non := Int.emod_nonneg a (by omega : 12*(k:Int)≠0)
  have E := Int.toNat_emod (x:=a%(12*(k:Int))+3*k) (y:=12*(k:Int))
    (by have e := Int.emod_nonneg a (by omega : 12*(k:Int)≠0); omega) (by omega)
  have S : (a%(12*(k:Int))+3*k).toNat=(a%(12*(k:Int))).toNat+3*k := by omega
  have T : (12*(k:Int)).toNat=12*k := by omega
  rw [S,T,Int.emod_add_emod] at E
  exact E.symm

theorem shift_list (k q d : Nat) (hk : 0<k) (even : d%2=0) (e : (q:Int)*d=12*(k:Int))
    (x y z : Int) (h : ValidOffsets k (x,y,z)) :
    (rawSix q d x y z).map (rotate k)=shifted k x y z := by
  have row (a : Int) (ha : -3*(k:Int)<a ∧ a<3*(k:Int)) :
      (rawPair q d a).map (rotate k)=[lo k a,hi k a] := by
    simp only [rawPair,List.map_cons,List.map_nil,e,rotate_mod k _ hk]
    have b : 0≤a+3*(k:Int) ∧ a+3*(k:Int)<12*(k:Int) := by omega
    have EO : ScaleResidue.other q d a+3*(k:Int)=9*(k:Int)-a := by
      unfold ScaleResidue.other
      have dv : (d:Int)=2*((d:Int)/2) := by omega
      have h2 : (q:Int)*d=2*((q:Int)*((d:Int)/2)) := by
        conv => lhs; arg 2; rw [dv]
        grind
      omega
    have c : 0≤9*(k:Int)-a ∧ 9*(k:Int)-a<12*(k:Int) := by omega
    rw [EO,Int.emod_eq_of_lt b.1 b.2,Int.emod_eq_of_lt c.1 c.2]
    have H : (9*(k:Int)-a).toNat=hi k a := by simp only [hi,lo]; omega
    rw [H]; rfl
  simp only [ValidOffsets] at h
  simp only [rawSix,List.map_append,row x (by omega),row y (by omega),row z (by omega)]
  rfl

theorem rotate_zero (w : A) (k : Nat) (root : IsExactRoot w (12*k))
    (L : List Nat) (zero : sumR L (fun j=>w^j)=0) :
    sumR (L.map (rotate k)) (fun j=>w^j)=0 := by
  have f : (fun j=>w^rotate k j)=(fun j=>w^(3*k)*w^j) := by
    funext j
    rw [rotate,←root_exponent w _ _ root.1,Semiring.pow_add]
    grind
  rw [sumR_map,f,sum_factor_left,zero,Semiring.mul_zero]

theorem shift_members (k : Nat) (x y z : Int) (j : Nat) :
    j ∈ shifted k x y z ↔ ∃ a∈[x,y,z], j=lo k a ∨ j=hi k a := by
  simp only [shifted,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    rcases h with h|h|h|h|h|h
    · exact ⟨x,Or.inl rfl,Or.inl h⟩
    · exact ⟨x,Or.inl rfl,Or.inr h⟩
    · exact ⟨y,Or.inr (Or.inl rfl),Or.inl h⟩
    · exact ⟨y,Or.inr (Or.inl rfl),Or.inr h⟩
    · exact ⟨z,Or.inr (Or.inr rfl),Or.inl h⟩
    · exact ⟨z,Or.inr (Or.inr rfl),Or.inr h⟩
  · rintro ⟨a,ha,h⟩
    rcases ha with rfl|rfl|rfl <;> grind

theorem shifted_zero_coords (w : A) (k : Nat) (x y z : Int) :
    sumR (shifted k x y z) (fun j=>w^j)=0 ↔
    coord w k x+coord w k y+coord w k z=0 := by simp only [shifted,coord,sumR]; grind

theorem two_block_shifted (w : A) (k : Nat) (hk : 0<k) (root : IsExactRoot w (12*k))
    (dom : ∀ a b : A,a*b=0→a=0∨b=0)
    (x y z : Int) (valid : ValidOffsets k (x,y,z)) (hxy : x≤y) (hyz : y≤z)
    (zero : sumR (shifted k x y z) (fun j=>w^j)=0)
    (i j : Nat) (hi' : i∈shifted k x y z) (hj' : j∈shifted k x y z)
    (zpair : w^i+w^j=0) : y=0 ∧ x+z=0 := by
  simp only [ValidOffsets] at valid
  have bh (t : Int) (h : t∈[x,y,z]) : -3*(k:Int)<t ∧ t<3*(k:Int) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> omega
  obtain ⟨a,am,ha⟩ := (shift_members k x y z i).mp hi'
  obtain ⟨b,bm,hb⟩ := (shift_members k x y z j).mp hj'
  have pa := phase_bounds k a (bh a am)
  have pb := phase_bounds k b (bh b bm)
  have opp : a+b=0 := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact False.elim (no_opposite_same_side w k _ _ hk root dom (by omega) zpair)
    · exact (opposing_mixed_iff w k a b hk root dom (bh a am) (bh b bm)).mp zpair
    · have e : w^lo k b+w^ShiftedPhases.hi k a=0 := by grind
      have e' := (opposing_mixed_iff w k b a hk root dom (bh b bm) (bh a am)).mp e
      omega
    · exact False.elim (no_opposite_same_side w k _ _ hk root dom (by omega) zpair)
  have cz := (shifted_zero_coords w k x y z).mp zero
  have sumOfPair (a b c : Int) (ha : -3*(k:Int)<a ∧ a<3*(k:Int))
      (hb : -3*(k:Int)<b ∧ b<3*(k:Int)) (hc : -3*(k:Int)<c ∧ c<3*(k:Int))
      (sum : coord w k a+coord w k b+coord w k c=0) (ab : a+b=0) : c=0 := by
    have p := (coord_pair_zero_iff w k a b hk root dom ha hb).mpr ab
    exact (coord_zero_iff w k c hk root dom hc).mp (by grind)
  have bySingle (a b c : Int) (ha : -3*(k:Int)<a ∧ a<3*(k:Int))
      (hb : -3*(k:Int)<b ∧ b<3*(k:Int)) (hc : -3*(k:Int)<c ∧ c<3*(k:Int))
      (sum : coord w k a+coord w k b+coord w k c=0) (ac : a=0) : b+c=0 := by
    have p := (coord_zero_iff w k a hk root dom ha).mpr ac
    exact (coord_pair_zero_iff w k b c hk root dom hb hc).mp (by grind)
  have X : -3*(k:Int)<x ∧ x<3*(k:Int) := by omega
  have Y : -3*(k:Int)<y ∧ y<3*(k:Int) := by omega
  have Z : -3*(k:Int)<z ∧ z<3*(k:Int) := by omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at am bm
  rcases am with h1|h1|h1 <;> rcases bm with h2|h2|h2
  · have q := bySingle x y z X Y Z cz (by omega); omega
  · have q := sumOfPair x y z X Y Z cz (by omega); omega
  · have q := sumOfPair x z y X Z Y (by grind) (by omega); omega
  · have q := sumOfPair x y z X Y Z cz (by omega); omega
  · have q := bySingle y x z Y X Z (by grind) (by omega); omega
  · have q := sumOfPair y z x Y Z X (by grind) (by omega); omega
  · have q := sumOfPair x z y X Z Y (by grind) (by omega); omega
  · have q := sumOfPair y z x Y Z X (by grind) (by omega); omega
  · have q := bySingle z x y Z X Y (by grind) (by omega); omega

end EquilateralChord.ShiftedBlocks
