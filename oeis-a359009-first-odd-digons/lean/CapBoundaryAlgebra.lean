import CapGeometry235

namespace A359009.CapBoundaryAlgebra
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier SupportGeometry
open A359009.RadicalPower CapAlgebra CapStar CapAnchor235 CapNumerics235 CapRun
open CapGeometry235 FixedIntervalRecovery FixedPairReplay CanonicalRowReplay Vertices235

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem paired_power_difference (S L p : ComplexPair R) (r u h : R)
    (H : 2*h=u-norm (S-L)-r) :
    (norm (p-L)-u)-(norm (p-S)-r)=2*(coordX S (S-L) p-h) := by
  have D : p-L=(p-S)+(S-L) := by grind
  conv => lhs; rw [D,norm_add]
  unfold coordX
  grind

/-- The closed-minus-open portion consists exactly of the two circular
caps cut by the common radical line.  This is the algebraic boundary
description; its topological interpretation uses the radial approach. -/
theorem cap_edge_sets (S L p : ComplexPair R) (r u h : R)
    (H : 2*h=u-norm (S-L)-r) :
    (capClosed S L r u p ∧ ¬capInterior S L r u p) ↔
      (norm (p-S)=r∨norm (p-L)=u) ∧ h≤coordX S (S-L) p := by
  have G := paired_power_difference S L p r u h H
  unfold capClosed capInterior
  constructor
  · rintro ⟨⟨X,Y⟩,Z⟩
    constructor <;> grind
  · rintro ⟨(E|E),X⟩
    · refine ⟨⟨by grind,by grind⟩,?_⟩
      grind
    · refine ⟨⟨by grind,by grind⟩,?_⟩
      grind

theorem actual_edge_sets (P : Nat→ComplexPair R) (p : ComplexPair R) :
    (capClosed (center P) (large P) (smallRadiusSq P) (largeRadiusSq P) p ∧
       ¬capInterior (center P) (large P) (smallRadiusSq P) (largeRadiusSq P) p) ↔
      (residual (P 0) (P 2) p=0∨residual (P 18) (P 140) p=0) ∧
        level P≤coordX (center P) (normal P) p := by
  rw [power_identity,power_identity]
  have G := cap_edge_sets (center P) (large P) p (smallRadiusSq P) (largeRadiusSq P)
    (level P) (level_identity P)
  unfold normal at *
  unfold center large smallRadiusSq largeRadiusSq at *
  grind

theorem actual_radial_approach {P : Nat→ComplexPair R} (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (p : ComplexPair R)
    (B : (residual (P 0) (P 2) p=0∨residual (P 18) (P 140) p=0) ∧
          level P≤coordX (center P) (normal P) p) (t : R) (t0 : 0≤t) (t1 : t<1) :
    capInterior (center P) (large P) (smallRadiusSq P) (largeRadiusSq P) (affine t (anchor P) p) :=
  (cap_star_certified M).2 p ((actual_edge_sets P p).mpr B).1 t t0 t1

end A359009.CapBoundaryAlgebra
