import CapNoDangling235

namespace A359009.CapLiteralClassification235
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapConnected CapArrangement CapArrangementIso CapPhaseIso CapTopoIso CapLabelPermutation
open CapFaceIncidenceReduction CapNoDangling235 CapRegularPolygonCore CapSharedExclude CapCandidateNormalize CapCensusBridge235
open FixedPairReplay CanonicalRowReplay Vertices235

abbrev Pt := ComplexPair Completion

theorem literal_faces_are_single_dihedral_orbit
    (P : Int→Completion×Completion) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P 470=(-1,0)) (S : ∀ j,0<j→j<470→0<(P j).2)
    (M : ∀ i<235,Covers s (boxAt boxes i) (PointList (half P) i))
    (C : CompleteReduced (PointList (half P))) (F : Pt→Prop) (L : LiteralFace (PointList (half P)) F) :
    ∃ (g : Pt→Pt) (f : Nat→Nat),CapOrbitFace235.PhaseMove (half P) f g ∧
      ArrangementIso (PointList (half P)) g (permute f) ∧
      Image g F=OpenCap (PointList (half P)) := by
  have B : Ordered235 (half P) := ⟨O,half_add P A,fun j=>U (2*j),H,
    fun j I J=>S (2*j) (by omega) (by omega)⟩
  obtain ⟨a,_,Eq⟩ := L.1
  have Eq' : F=Component (Away (PointList (half P))) a := funext fun q=>propext (Eq q)
  rw [Eq'] at L ⊢
  exact any_no_dangling_face_maps_to_seed P O A U H S M C a L (arbitrary_literal_face_no_dangling B a L)

end A359009.CapLiteralClassification235
