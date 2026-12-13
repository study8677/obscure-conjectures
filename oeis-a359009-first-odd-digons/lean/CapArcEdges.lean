import CapArcConnected

namespace A359009.CapArcEdges
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open A359009.RadicalPower CapIntervalConnected CapLocalContinuity CapConnected CapSquareRoot CapAlgebra
open CapFixed CapRun CapAnchor235 CapNumerics235 CapBoundaryAlgebra CapArcGraph CapArcConnected
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay Vertices235

abbrev F := Completion
abbrev Pt := ComplexPair F

def SmallArc (P : Nat→Pt) (p : Pt) : Prop :=
    residual (P 0) (P 2) p=0 ∧ level P<coordX (center P) (normal P) p
def LargeArc (P : Nat→Pt) (p : Pt) : Prop :=
    residual (P 18) (P 140) p=0 ∧ level P<coordX (center P) (normal P) p

theorem level_positive {P : Nat→Pt} (M : ∀ i<235,Covers s (boxAt boxes i) (P i)) : 0<level P := by
  have Ns := vn_sound (by decide : 0<s) (vs_sound
    (va_sound (M 0 (by decide)) (M 2 (by decide))) (va_sound (M 18 (by decide)) (M 140 (by decide))))
  have rs := vn_sound (by decide : 0<s) (vs_sound (M 2 (by decide)) (M 0 (by decide)))
  have rl := vn_sound (by decide : 0<s) (vs_sound (M 140 (by decide)) (M 18 (by decide)))
  have B : 0<(sub (sub CapAnchor235.rl nbox0) CapAnchor235.rs).lo := by decide +kernel
  have K := lower_pos (by decide : 0<s) (sub_sound s (sub_sound s rl Ns) rs) B
  change 0<largeRadiusSq P-norm (normal P)-smallRadiusSq P at K
  rw [←level_identity P] at K
  grind

theorem small_graph {P : Nat→Pt} (N : 0<norm (normal P)) (p : Pt) :
    SmallArc P p ↔ Graph (center P) (normal P) (level P) 0 (norm (normal P)*smallRadiusSq P) p := by
  have H := projection_identity (p-center P) (normal P)
  change coordX (center P) (normal P) p*coordX (center P) (normal P) p+
    coordY (center P) (normal P) p*coordY (center P) (normal P) p=norm (normal P)*norm (p-center P) at H
  unfold SmallArc Graph
  rw [power_identity]
  have D : norm (normal P)≠0 := by grind
  have Q : norm (normal P)*(norm (normal P))⁻¹=1 := Field.mul_inv_cancel D
  unfold center smallRadiusSq at *
  constructor
  · rintro ⟨A,B⟩
    exact ⟨B,by grind⟩
  · rintro ⟨A,B⟩
    have R : norm (normal P)*norm (p-(P 0+P 2))=norm (normal P)*norm (P 2-P 0) := by grind
    have S := congrArg (fun x : F=>x*(norm (normal P))⁻¹) R
    exact ⟨by grind,A⟩

theorem large_graph {P : Nat→Pt} (N : 0<norm (normal P)) (p : Pt) :
    LargeArc P p ↔ Graph (center P) (normal P) (level P) (norm (normal P))
      (norm (normal P)*largeRadiusSq P) p := by
  have Q := projected_power (center P) (normal P) (P 18) (P 140) p
  have X : dot (center P-(P 18+P 140)) (normal P)=norm (normal P) := by
    change dot (normal P) (normal P)=norm (normal P)
    rw [dot_formula]
    rfl
  have Y : dot (center P-(P 18+P 140)) (quarter (normal P))=0 := by
    change dot (normal P) (quarter (normal P))=0
    simp only [dot_formula,quarter]
    grind
  rw [X,Y] at Q
  unfold LargeArc Graph largeRadiusSq
  have D : norm (normal P)*(norm (normal P))⁻¹=1 := Field.mul_inv_cancel (by grind)
  constructor
  · rintro ⟨A,B⟩
    exact ⟨B,by rw [A,Semiring.mul_zero] at Q; grind⟩
  · rintro ⟨A,B⟩
    have S : norm (normal P)*residual (P 18) (P 140) p=0 := by grind
    have R := congrArg (fun x : F=>x*(norm (normal P))⁻¹) S
    exact ⟨by grind,A⟩

theorem connected_equiv {A B : Pt→Prop} (E : ∀ p,A p↔B p) (H : Connected B) : Connected A := by
  have Q : A=B := funext fun p=>propext (E p)
  rwa [Q]

theorem arcs_nonempty_connected {P : Nat→Pt} (M : ∀ i<235,Covers s (boxAt boxes i) (P i)) :
    (∃ p,SmallArc P p)∧(∃ p,LargeArc P p)∧Connected (SmallArc P)∧Connected (LargeArc P) := by
  have N := normal_positive M
  have H := level_positive M
  obtain ⟨z,Z,Y⟩ := sqrt_positive_completion _ (transverse_sq_positive M)
  have G : (level P+0)*(level P+0)+z*z=norm (normal P)*smallRadiusSq P := by
    unfold transverseSq at Y
    grind
  have L := level_identity P
  have U : (level P+norm (normal P))*(level P+norm (normal P))+z*z=
        norm (normal P)*largeRadiusSq P := by unfold transverseSq at Y; grind
  have D1 : 0<level P+0 := by grind
  have D2 : 0<level P+norm (normal P) := by grind
  have Z' : Close z (0:F) := by unfold Close; grind
  obtain ⟨a,A,_⟩ := graph_y_exists (center P) (normal P) 0 (level P) _ z N D1 Z G 0 Z'
  obtain ⟨b,B,_⟩ := graph_y_exists (center P) (normal P) (norm (normal P)) (level P) _ z N D2 Z U 0 Z'
  exact ⟨⟨a,(small_graph N a).mpr A⟩,⟨b,(large_graph N b).mpr B⟩,
    connected_equiv (small_graph N) (graph_connected _ _ _ _ _ _ N D1 Z G),
    connected_equiv (large_graph N) (graph_connected _ _ _ _ _ _ N D2 Z U)⟩

theorem arc_difference (P : Nat→Pt) (p : Pt) :
    residual (P 18) (P 140) p-residual (P 0) (P 2) p=
      2*(coordX (center P) (normal P) p-level P) := by
  rw [power_identity,power_identity]
  exact paired_power_difference (center P) (large P) p (smallRadiusSq P) (largeRadiusSq P) (level P)
    (level_identity P)

theorem small_other_positive (P : Nat→Pt) (p : Pt) (H : SmallArc P p) :
    0<residual (P 18) (P 140) p := by
  have E := arc_difference P p
  obtain ⟨A,B⟩ := H
  grind

theorem large_other_negative (P : Nat→Pt) (p : Pt) (H : LargeArc P p) :
    residual (P 0) (P 2) p<0 := by
  have E := arc_difference P p
  obtain ⟨A,B⟩ := H
  grind

end A359009.CapArcEdges
