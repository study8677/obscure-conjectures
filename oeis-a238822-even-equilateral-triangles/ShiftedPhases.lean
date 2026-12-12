import ZeroRootBlocks

namespace EquilateralChord.ShiftedPhases
open Lean.Grind A401089
open PrimitivePolynomial PolynomialFrobenius RootCharacterSum CRTCharacter GramTensor GenericGram TreeReduction FixedRootTables
open ZeroRootBlocks
attribute [local instance] Semiring.natCast Ring.intCast
variable {A : Type} [CommRing A]

def lo (k : Nat) (a : Int) : Nat := (a+3*(k:Int)).toNat
def hi (k : Nat) (a : Int) : Nat := 12*k-lo k a

def coord (w : A) (k : Nat) (a : Int) : A := w^lo k a+w^hi k a

theorem phase_bounds (k : Nat) (a : Int) (ha : -3*(k:Int)<a ∧ a<3*(k:Int)) :
    0<lo k a ∧ lo k a<6*k ∧ 6*k<hi k a ∧ hi k a<12*k := by
  simp only [lo,hi]
  omega

theorem phase_unit (w : A) (k : Nat) (a : Int) (root : IsExactRoot w (12*k))
    (ha : -3*(k:Int)<a ∧ a<3*(k:Int)) :
    w^lo k a*w^hi k a=1 := by
  have hb := phase_bounds k a ha
  rw [←Semiring.pow_add,hi,show lo k a+(12*k-lo k a)=12*k by omega,root.1]

theorem no_opposite_same_side (w : A) (k a b : Nat) (hk : 0<k)
    (root : IsExactRoot w (12*k))
    (dom : ∀ x y : A,x*y=0→x=0∨y=0)
    (ab : a<b+6*k ∧ b<a+6*k) : w^a+w^b≠0 := by
  have r : IsExactRoot w ((6*k)*2) := by rwa [show (6*k)*2=12*k by omega]
  intro z
  rcases Nat.le_total a b with h|h
  · have H := opposite_gap w (6*k) a b (by omega) r dom h (by omega) z
    omega
  · have zs : w^b+w^a=0 := by grind
    have H := opposite_gap w (6*k) b a (by omega) r dom h (by omega) zs
    omega

theorem opposing_mixed_iff (w : A) (k : Nat) (a b : Int) (hk : 0<k)
    (root : IsExactRoot w (12*k)) (dom : ∀ x y : A,x*y=0→x=0∨y=0)
    (ha : -3*(k:Int)<a ∧ a<3*(k:Int)) (hb : -3*(k:Int)<b ∧ b<3*(k:Int)) :
    w^lo k a+w^hi k b=0 ↔ a+b=0 := by
  have pa := phase_bounds k a ha
  have pb := phase_bounds k b hb
  have r : IsExactRoot w ((6*k)*2) := by rwa [show (6*k)*2=12*k by omega]
  constructor
  · intro z
    have h := opposite_gap w (6*k) (lo k a) (hi k b) (by omega) r dom
      (by omega) (by omega) z
    simp only [lo,hi] at *
    omega
  · intro z
    have e : hi k b=lo k a+6*k := by simp only [lo,hi] at *; omega
    rw [e,Semiring.pow_add,half_root_neg w (6*k) (by omega) r dom]
    grind

theorem coord_pair_zero_iff (w : A) (k : Nat) (a b : Int) (hk : 0<k)
    (root : IsExactRoot w (12*k)) (dom : ∀ x y : A,x*y=0→x=0∨y=0)
    (ha : -3*(k:Int)<a ∧ a<3*(k:Int)) (hb : -3*(k:Int)<b ∧ b<3*(k:Int)) :
    coord w k a+coord w k b=0 ↔ a+b=0 := by
  have pa := phase_bounds k a ha
  have pb := phase_bounds k b hb
  constructor
  · intro z
    have A := phase_unit w k a root ha
    have B := phase_unit w k b root hb
    have eq : (w^lo k a+w^lo k b)*(w^lo k a*w^lo k b+1)=0 := by
      unfold coord at z
      grind
    have p := (dom _ _ eq).resolve_left (no_opposite_same_side w k _ _ hk root dom (by omega))
    have q : w^lo k a+w^hi k b=0 := by grind
    exact (opposing_mixed_iff w k a b hk root dom ha hb).mp q
  · intro z
    have q := (opposing_mixed_iff w k a b hk root dom ha hb).mpr z
    have p := (opposing_mixed_iff w k b a hk root dom hb ha).mpr (by omega)
    unfold coord
    grind

theorem coord_zero_iff (w : A) (k : Nat) (a : Int) (hk : 0<k)
    (root : IsExactRoot w (12*k)) (dom : ∀ x y : A,x*y=0→x=0∨y=0)
    (ha : -3*(k:Int)<a ∧ a<3*(k:Int)) : coord w k a=0 ↔ a=0 := by
  unfold coord
  rw [opposing_mixed_iff w k a a hk root dom ha ha]
  omega

end EquilateralChord.ShiftedPhases
