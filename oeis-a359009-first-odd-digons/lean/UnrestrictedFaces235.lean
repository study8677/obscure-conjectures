import A359009Kernel235

namespace A359009.UnrestrictedFaces235
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapArrangementIso CapPhaseIso CapTopoIso EveryOrderedPhase CapOrder235Assembly
open CapSharedExclude (half half_add)

theorem every_literal_face_is_bounded (P : Int→Completion×Completion)
    (R : RegularPhase 235 P) (F : Conclusion.Pt→Prop)
    (L : LiteralFace (PointList (half P)) F) : CapLiteral235.Bounded F := by
  obtain ⟨O,H,A,U,S⟩ := R
  let Q := half P
  have O' : Q 0=(1,0) := O
  have H' : Q 235=(-1,0) := H
  have A' : ∀ i j,Q (i+j)=cmul (Q i) (Q j) := half_add P A
  have U' (i : Int) : normSq (Q i).1 (Q i).2=1 := U (2*i)
  have S' (i : Int) (I : 0<i) (J : i<235) : 0<(Q i).2 := S (2*i) (by omega) (by omega)
  have Z : (Q 235).2=0 := congrArg Prod.snd H'
  have M := Vertices235.supports Q O' A' (U' 1) Z S'
  have C := Kernel235Checked.kernel Q O' A' U' H' S'
  obtain ⟨g,_,_,G,E⟩ := CapLiteralClassification235.literal_faces_are_single_dihedral_orbit
    P O A U H S M C F L
  obtain ⟨c,r,D⟩ := (CapLiteral235.face_at_cap M).2.1
  obtain ⟨a,A⟩ := G.topo.surj c
  refine ⟨a,r,fun p W=>?_⟩
  have X : Image g F (g p) := ⟨p,W,rfl⟩
  rw [E] at X
  have Y := D (g p) X
  rw [←A,G.metric a p] at Y
  exact Y

end A359009.UnrestrictedFaces235
