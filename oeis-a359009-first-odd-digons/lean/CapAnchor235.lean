import CapStar

namespace A359009.CapAnchor235
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier SupportGeometry
open PhasePowersReplay A359009.RadicalPower CapAlgebra CapFixed CapRun CapStar
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay Vertices235
attribute [local instance] Ring.intCast Semiring.natCast

def hbox0 : Box := ⟨X.lo,X.lo⟩
def kbox : Box := ⟨29240307132016,29240307132016⟩
def nbox0 : Box := vn s WB
def rs : Box := vn s (vs (boxAt boxes 2) (boxAt boxes 0))
def rl : Box := vn s (vs (boxAt boxes 140) (boxAt boxes 18))
def big0 := va (boxAt boxes 18) (boxAt boxes 140)

theorem certN : 0<nbox0.lo := by decide +kernel
theorem certR : 0<(sub (mul s nbox0 rs) (square s kbox)).lo := by decide +kernel
theorem certU : 0<(sub (mul s (add nbox0 kbox) (add nbox0 hbox0)) (mul s nbox0 rl)).lo := by decide +kernel
theorem certH : 2*hbox0.lo≤(sub (sub rl nbox0) rs).lo := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
def val (z : Int) : R := (z:R)*(s:R)⁻¹
def large (P : Nat→ComplexPair R) := P 18+P 140
def smallRadiusSq (P : Nat→ComplexPair R) := norm (P 2-P 0)
def largeRadiusSq (P : Nat→ComplexPair R) := norm (P 140-P 18)
def anchor (P : Nat→ComplexPair R) := axial (center P) (large P) (val kbox.lo)

theorem scale_pos : 0<(s:R) := by
  simpa only [Ring.intCast_zero] using (cast_lt' (R:=R) 0 s (by decide))

theorem val_eq (z : Int) : (s:R)*val z=(z:R) := by
  unfold val
  have E : (s:R)*(s:R)⁻¹=1 := Field.mul_inv_cancel (by have := scale_pos (R:=R); grind)
  have F : (s:R)*((z:R)*(s:R)⁻¹)=(z:R)*((s:R)*(s:R)⁻¹) := by grind
  rw [F,E,Semiring.mul_one]

theorem val_box (z : Int) : Holds s ⟨z,z⟩ (val z:R) := by
  change (z:R)≤(s:R)*val z ∧ (s:R)*val z≤(z:R)
  rw [val_eq]
  exact ⟨Std.le_refl _,Std.le_refl _⟩

theorem cap_star_certified {P : Nat→ComplexPair R} (M : ∀ i<235,Covers s (boxAt boxes i) (P i)) :
    capInterior (center P) (large P) (smallRadiusSq P) (largeRadiusSq P) (anchor P) ∧
      ∀ p : ComplexPair R,capClosed (center P) (large P) (smallRadiusSq P) (largeRadiusSq P) p →
        ∀ t:R,0≤t→t<1→capInterior (center P) (large P) (smallRadiusSq P) (largeRadiusSq P)
          (affine t (anchor P) p) := by
  let h : R := val hbox0.lo
  let k : R := val kbox.lo
  have SB' : Covers s SB (center P) := va_sound (M 0 (by decide)) (M 2 (by decide))
  have LB' : Covers s big0 (large P) := va_sound (M 18 (by decide)) (M 140 (by decide))
  have N := vn_sound (by decide : 0<s) (vs_sound SB' LB')
  have Ns : Holds s nbox0 (norm (center P-large P)) := N
  have Rb : Holds s rs (smallRadiusSq P) := vn_sound (by decide) (vs_sound (M 2 (by decide)) (M 0 (by decide)))
  have Gb : Holds s rl (largeRadiusSq P) := vn_sound (by decide) (vs_sound (M 140 (by decide)) (M 18 (by decide)))
  have Nb := lower_pos (by decide) Ns certN
  have H0 : Holds s hbox0 h := val_box hbox0.lo
  have K0 : Holds s kbox k := val_box kbox.lo
  have hNon : 0≤h := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (scale_pos (R:=R))).mp
    rw [Semiring.mul_zero,val_eq]
    simpa only [Ring.intCast_zero] using (cast_le' (R:=R) 0 hbox0.lo (by decide))
  have hk : h≤k := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (scale_pos (R:=R))).mp
    rw [val_eq,val_eq]
    exact cast_le' _ _ (by decide)
  have P' := lower_pos (by decide) (sub_sound s (mul_sound s (by decide) Ns Rb)
    (square_sound (by decide) K0)) certR
  have U' := lower_pos (by decide) (sub_sound s
    (mul_sound s (by decide) (add_sound s Ns K0) (add_sound s Ns H0))
    (mul_sound s (by decide) Ns Gb)) certU
  have w' := (sub_sound s (sub_sound s Gb Ns) Rb).1
  have t' := cast_le' (R:=R) _ _ certH
  rw [Ring.intCast_mul,Ring.intCast_ofNat] at t'
  have Hw : 2*h≤largeRadiusSq P-norm (center P-large P)-smallRadiusSq P := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (scale_pos (R:=R))).mp
    have E := Std.le_trans t' w'
    have Q := val_eq (R:=R) hbox0.lo
    change (s:R)*h=(hbox0.lo:R) at Q
    grind
  exact axial_star (center P) (large P) (smallRadiusSq P) (largeRadiusSq P) h k Nb hNon hk
    (by grind) (by grind) Hw

end A359009.CapAnchor235
