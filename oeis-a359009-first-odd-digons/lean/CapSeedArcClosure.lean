import CapGeometry235
import CapInsideComponentUnique

namespace A359009.CapSeedArcClosure
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapConnected CapArrangement CapArcEdges CapArcGraph CapLocalContinuity CapCorners CapSquareRoot CapAlgebra
open CapRun CapAnchor235 CapNumerics235 CapGeometry235 CapFixed FixedPairReplay CanonicalRowReplay Vertices235

open Field.IsOrdered CapIntervalConnected
abbrev Pt := ComplexPair Completion

theorem graph_endpoint (S W : Pt) (h k d z w : Completion)
    (N : 0<norm W) (H : 0<h+k) (Z : 0<z)
    (D : (h+k)*(h+k)+z*z=d) (T : w=z∨w= -z) :
    Closure (Graph S W h k d) (frame S W h w) := by
  intro ε E
  obtain ⟨δ,δ0,J⟩ := frame_near S W h w ε E
  let m := 2*(h+k)
  have M : 0<m := by unfold m; grind
  obtain ⟨a,A,A1,L⟩ := small_parameter δ (z+(2*z*z)*m⁻¹) δ0
    (by
      have I := inv_pos_iff.mpr M
      have Q : 0<(2*z*z)*m⁻¹ := mul_pos (mul_pos (mul_pos (by grind) Z) Z) I
      grind)
  let v := (1-a)*w
  have Va : Close z v := by
    have C := mul_pos A Z
    have B := mul_nonneg (show 0≤1-a by grind) (Std.le_of_lt Z)
    unfold Close v
    rcases T with T|T <;> rw [T] <;> grind
  obtain ⟨q,Q,Y⟩ := graph_y_exists S W k h d z N H Z D v Va
  refine ⟨q,Q,?_⟩
  have V : Close δ (v-w) := by
    have I := inv_pos_iff.mpr M
    have K := mul_pos (mul_pos (mul_pos (show (0:Completion)<2 by grind) Z) Z) I
    have C := mul_pos A K
    have B := mul_pos A Z
    unfold Close v
    rcases T with T|T <;> rw [T] <;> grind
  let x := coordX S W q
  have X : h<x := Q.1
  have F : (x-h)*(x+k+(h+k))=z*z-v*v := by
    have Q' := Q.2
    rw [Y] at Q'
    unfold x
    grind
  have B : m≤x+k+(h+k) := by unfold m; grind
  have t : (x-h)*m≤z*z-v*v := by
    have := mul_le_mul_of_nonneg_left B (show 0≤x-h by grind)
    grind
  have r : z*z-v*v≤a*(2*z*z) := by
    have b := sq_nonneg (a:=a*z)
    rw [Semiring.pow_two] at b
    unfold v
    rcases T with T|T <;> rw [T] <;> grind
  have INV : m*m⁻¹=1 := Field.mul_inv_cancel (by grind)
  have t' := mul_le_mul_of_nonneg_right (Std.le_trans t r) (Std.le_of_lt (inv_pos_iff.mpr M))
  have q' : Close δ (x-h) := by
    have b := mul_pos A Z
    unfold Close
    constructor
    · grind
    · have e : x-h≤a*(2*z*z)*m⁻¹ := by grind
      grind
  have W' := J x v q' V
  change Near ε (frame S W h w) (frame S W (coordX S W q) v) at W'
  rw [←Y,frame_eq_point S W q N] at W'
  exact W'

theorem seed_corners_in_arc_closures {P : Nat→Pt}
    (M : ∀ i<235,Covers s (boxAt boxes i) (P i)) :
    ∃ x y, x≠y ∧
      (∀ z, (pw P (0,2) z=0 ∧ pw P (18,140) z=0) ↔ z=x∨z=y) ∧
      Closure (SmallArc P) x ∧ Closure (SmallArc P) y ∧
      Closure (LargeArc P) x ∧ Closure (LargeArc P) y := by
  have N := normal_positive M
  have L := level_positive M
  obtain ⟨z,Z,Y⟩ := sqrt_positive_completion _ (transverse_sq_positive M)
  let x := frame (center P) (normal P) (level P) z
  let y := frame (center P) (normal P) (level P) (-z)
  have G : (level P+0)*(level P+0)+z*z=norm (normal P)*smallRadiusSq P := by
    unfold transverseSq at Y
    grind
  have LI := level_identity P
  have U : (level P+norm (normal P))*(level P+norm (normal P))+z*z=
        norm (normal P)*largeRadiusSq P := by unfold transverseSq at Y; grind
  have D1 : 0<level P+0 := by grind
  have D2 : 0<level P+norm (normal P) := by grind
  have Q := two_corners (center P) (large P) (smallRadiusSq P) (largeRadiusSq P) (level P) z N LI Y Z
  have NE : x≠y := Q.1
  have All (w : Pt) : (pw P (0,2) w=0 ∧ pw P (18,140) w=0) ↔ w=x∨w=y := by
    apply Iff.trans _ (Q.2 w)
    unfold pw
    dsimp only
    rw [power_identity,power_identity]
    unfold center large smallRadiusSq largeRadiusSq
    grind
  have X1 := graph_endpoint (center P) (normal P) (level P) 0 _ z z N D1 Z G (Or.inl rfl)
  have X2 := graph_endpoint (center P) (normal P) (level P) 0 _ z (-z) N D1 Z G (Or.inr rfl)
  have Y1 := graph_endpoint (center P) (normal P) (level P) (norm (normal P)) _ z z N D2 Z U (Or.inl rfl)
  have Y2 := graph_endpoint (center P) (normal P) (level P) (norm (normal P)) _ z (-z) N D2 Z U (Or.inr rfl)
  refine ⟨x,y,NE,All,?_,?_,?_,?_⟩
  · intro ε E
    obtain ⟨w,W,T⟩ := X1 ε E
    exact ⟨w,(small_graph N w).mpr W,T⟩
  · intro ε E
    obtain ⟨w,W,T⟩ := X2 ε E
    exact ⟨w,(small_graph N w).mpr W,T⟩
  · intro ε E
    obtain ⟨w,W,T⟩ := Y1 ε E
    exact ⟨w,(large_graph N w).mpr W,T⟩
  · intro ε E
    obtain ⟨w,W,T⟩ := Y2 ε E
    exact ⟨w,(large_graph N w).mpr W,T⟩

end A359009.CapSeedArcClosure
