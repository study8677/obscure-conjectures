import CapCorners

namespace A359009.CapNumerics235
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open CapCorners A359009.RadicalPower CapAlgebra CapFixed CapRun CapAnchor235 CanonicalRowReplay
open FixedIntervalRecovery FixedPairReplay Vertices235
attribute [local instance] Ring.intCast Semiring.natCast

def deltaBox : Box := sub (mul s (exactI s 4) (mul s nbox0 rs))
  (square s (sub (sub rl nbox0) rs))
theorem disc_positive : 0<deltaBox.lo := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def level (P : Nat→ComplexPair R) : R :=
  (largeRadiusSq P-norm (normal P)-smallRadiusSq P)*(2:R)⁻¹
def transverseSq (P : Nat→ComplexPair R) : R := norm (normal P)*smallRadiusSq P-level P*level P

theorem normal_positive {P : Nat→ComplexPair R} (M : ∀ i<235,Covers s (boxAt boxes i) (P i)) :
    0<norm (normal P) :=
  lower_pos (by decide) (vn_sound (by decide) (vs_sound
    (va_sound (M 0 (by decide)) (M 2 (by decide)))
    (va_sound (M 18 (by decide)) (M 140 (by decide))))) certN

theorem level_identity (P : Nat→ComplexPair R) :
    2*level P=largeRadiusSq P-norm (normal P)-smallRadiusSq P := by
  unfold level
  have E : (2:R)*(2:R)⁻¹=1 := Field.mul_inv_cancel (by grind)
  grind

theorem transverse_sq_positive {P : Nat→ComplexPair R}
    (M : ∀ i<235,Covers s (boxAt boxes i) (P i)) : 0<transverseSq P := by
  have N := vn_sound (by decide : 0<s) (vs_sound
    (va_sound (M 0 (by decide)) (M 2 (by decide)))
    (va_sound (M 18 (by decide)) (M 140 (by decide))))
  have Rb := vn_sound (by decide : 0<s) (vs_sound (M 2 (by decide)) (M 0 (by decide)))
  have Ub := vn_sound (by decide : 0<s) (vs_sound (M 140 (by decide)) (M 18 (by decide)))
  have E := exact_sound (R:=R) s 4
  rw [Ring.intCast_ofNat] at E
  have C := lower_pos (by decide : 0<s) (sub_sound s
    (mul_sound s (by decide) E (mul_sound s (by decide) N Rb))
    (square_sound (by decide) (sub_sound s (sub_sound s Ub N) Rb))) disc_positive
  change 0<4*(norm (normal P)*smallRadiusSq P)-
    (largeRadiusSq P-norm (normal P)-smallRadiusSq P)*(largeRadiusSq P-norm (normal P)-smallRadiusSq P) at C
  rw [←level_identity P] at C
  have N' : 0<4*transverseSq P := by unfold transverseSq; grind
  by_cases H : 0<transverseSq P
  · exact H
  · have Q := mul_le_mul_of_nonneg_left (show transverseSq P≤0 by grind) (show (0:R)≤4 by grind)
    rw [Semiring.mul_zero] at Q
    grind

theorem corners_from_root {P : Nat→ComplexPair R}
    (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (y : R) (Y : y*y=transverseSq P) (Y0 : 0<y) :
    ∃ p q : ComplexPair R,p≠q∧∀ z : ComplexPair R,
      (residual (P 0) (P 2) z=0 ∧ residual (P 18) (P 140) z=0)↔z=p∨z=q := by
  have E := two_corners (center P) (large P) (smallRadiusSq P) (largeRadiusSq P) (level P) y
    (normal_positive M) (level_identity P) Y Y0
  dsimp only at E
  refine ⟨_,_,E.1,fun z=>?_⟩
  rw [←E.2 z,power_identity,power_identity]
  unfold center large smallRadiusSq largeRadiusSq
  grind

end A359009.CapNumerics235
