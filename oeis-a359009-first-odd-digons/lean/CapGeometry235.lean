import CapSquareRoot
import CapNumerics235

namespace A359009.CapGeometry235
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier SupportGeometry
open RationalCauchy CirclePolynomials A359009.RadicalPower CanonicalRowReplay
open CapSquareRoot CapNumerics235 CapAlgebra CapFixed CapRun CapAnchor235 CapStar
open FixedIntervalRecovery FixedPairReplay PhasePowersReplay Vertices235
set_option maxHeartbeats 1000000
attribute [local instance] Ring.intCast Semiring.natCast

def Cplus : Vec := (exactI s 1,exactI s 0)
def Cminus : Vec := (exactI s (-1),exactI s 0)
theorem certUnitOutside : 0<(capPow s SB WB X Y Cplus Cminus).lo := by decide +kernel

theorem closed_cap_outside_circumcircle {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] {P : Nat→ComplexPair R}
    (M : ∀ i<235,Covers s (boxAt boxes i) (P i)) (p : ComplexPair R)
    (Is : residual (P 0) (P 2) p≤0) (Os : 0≤residual (P 18) (P 140) p) : 4<norm p := by
  have A := va_sound (M 0 (by decide)) (M 2 (by decide))
  have B := vs_sound A (va_sound (M 18 (by decide)) (M 140 (by decide)))
  obtain ⟨x,y⟩ := rect M p Is Os
  have U := exact_sound (R:=R) s 1
  have V := exact_sound (R:=R) s (-1)
  have W := exact_sound (R:=R) s 0
  rw [Ring.intCast_one] at U
  rw [Ring.intCast_neg,Ring.intCast_one] at V
  rw [Ring.intCast_zero] at W
  have Cp : Covers s Cplus (1:ComplexPair R) := ⟨U,W⟩
  have Cm : Covers s Cminus (real (-1):ComplexPair R) := ⟨V,W⟩
  have Rval := lower_pos (by decide) (cap_power_sound (by decide) A B Cp Cm x y) certUnitOutside
  change 0<norm (normal P)*residual (1:ComplexPair R) (real (-1)) p at Rval
  rw [power_identity] at Rval
  have C : (1:ComplexPair R)+real (-1)=0 := by
    apply ComplexPair.ext
    · change (1:R)+ -1=0; grind
    · change (0:R)+0=0; grind
  have D : norm ((real (-1):ComplexPair R)-1)=4 := by
    unfold norm OrderedCircle.normSq
    simp only [re_sub,im_sub]
    change (-1-1:R)*(-1-1)+(0-0)*(0-0)=4
    grind
  rw [C,D] at Rval
  have E : p-0=p := by grind
  rw [E] at Rval
  by_cases H : 4<norm p
  · exact H
  · have Q := mul_le_mul_of_nonneg_left (show norm p-4≤0 by grind)
        (Std.le_of_lt (normal_positive M))
    rw [Semiring.mul_zero] at Q
    grind

theorem certified_corners {P : Nat→ComplexPair Completion}
    (M : ∀ i<235,Covers s (boxAt boxes i) (P i)) :
    ∃ p q : ComplexPair Completion,p≠q∧∀ z : ComplexPair Completion,
      (residual (P 0) (P 2) z=0∧residual (P 18) (P 140) z=0)↔z=p∨z=q := by
  obtain ⟨y,Y0,Y⟩ := sqrt_positive_completion (transverseSq P) (transverse_sq_positive M)
  exact corners_from_root M y Y Y0

theorem actual_corners :
    ∃ P : Int→Completion×Completion,
      ∃ p q : ComplexPair Completion,p≠q∧∀ z : ComplexPair Completion,
        (residual (asPoint (P 0)) (asPoint (P 4)) z=0∧
          residual (asPoint (P 36)) (asPoint (P 280)) z=0)↔z=p∨z=q := by
  obtain ⟨P,O,Z,A,U,H⟩ := ordered_phase_exists 235 (by decide)
  have N : (P 235).2=0 := by
    change (P (↑(235:Nat):Int)).2=0
    rw [Z]
  let V : Nat→ComplexPair Completion := fun i=>asPoint (P (2*(i:Int)))
  have M : ∀ i<235,Covers s (boxAt boxes i) (V i) := supports P O A (U 1) N H
  have K := certified_corners (P:=V) M
  exact ⟨P,K⟩

end A359009.CapGeometry235
