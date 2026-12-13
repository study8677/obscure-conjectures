import CapThreeCarrierVertices
import CapOrbitFace235

namespace A359009.CapFaceIncidenceReduction
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedCircle SupportFourier
open CapConnected CapArrangement CapArrangementIso CapSingularFinite CapRegularPolygonCore
open CapEdgeInterval235 CapPolygonEdges235 CapEdgeCornerExact CapThreeCarrierVertices CapSeedUnique235
open CapPhaseIso CapSharedExclude CapTopoIso CapCensusBridge235 CapCandidateNormalize CapLabelPermutation CapOrbitFace235
open FixedPairReplay CanonicalRowReplay Vertices235

abbrev Pt := ComplexPair Completion

def FaceEdge (P : Nat→Pt) (a : Pt) (E : Pt→Prop) : Prop :=
  CapLiteral235.EdgeOf P E ∧ ∀ p,E p→Boundary (Component (Away P) a) p

def NoDanglingFaceEdge (P : Nat→Pt) (a : Pt) : Prop :=
  ∀ E,FaceEdge P a E→∀ x,SingularAt P x→Closure E x→
    ∃ F,FaceEdge P a F∧F≠E∧Closure F x

theorem two_edges_share_corners_if_no_dangling {P : Int→Completion×Completion}
    (U : Ordered235 P) (a : Pt)
    (F : LiteralFace (CapPhaseIso.PointList P) (Component (Away (CapPhaseIso.PointList P)) a)) (H : NoDanglingFaceEdge (CapPhaseIso.PointList P) a) :
    ∃ (k l : Label) (x y : Pt), k∈labels∧l∈labels∧k≠l∧x≠y∧
      pw (CapPhaseIso.PointList P) k x=0∧pw (CapPhaseIso.PointList P) k y=0∧pw (CapPhaseIso.PointList P) l x=0∧pw (CapPhaseIso.PointList P) l y=0∧
      EdgeIn (CapPhaseIso.PointList P) k a x y∧EdgeIn (CapPhaseIso.PointList P) l a x y := by
  obtain ⟨_,E,F,NE,Two⟩ := F
  have AE : FaceEdge (CapPhaseIso.PointList P) a E := (Two E).mpr (Or.inl rfl)
  have AF : FaceEdge (CapPhaseIso.PointList P) a F := (Two F).mpr (Or.inr rfl)
  obtain ⟨e,Er,Eeq⟩ := AE.1
  obtain ⟨f,Fr,Feq⟩ := AF.1
  obtain ⟨k,K,Ek,_⟩ := (show Regular (CapPhaseIso.PointList P) e from Er)
  obtain ⟨l,L,Fl,_⟩ := (show Regular (CapPhaseIso.PointList P) f from Fr)
  have EE : E=Component (Regular (CapPhaseIso.PointList P)) e := funext fun x=>propext (Eeq x)
  have FF : F=Component (Regular (CapPhaseIso.PointList P)) f := funext fun x=>propext (Feq x)
  obtain ⟨x,y,XY,Cert⟩ := polygon_edge_exact_singular_corners U k.1 k.2 K e Er Ek
  have ⟨Sx,Cx⟩ := (Cert x).mpr (Or.inl rfl)
  have ⟨Sy,Cy⟩ := (Cert y).mpr (Or.inr rfl)
  have support (q : Pt) (S : SingularAt (CapPhaseIso.PointList P) q) (C : Closure (Component (Regular (CapPhaseIso.PointList P)) e) q) :
      Closure (Component (Regular (CapPhaseIso.PointList P)) f) q := by
    rw [←EE] at C
    obtain ⟨E',H',N',C'⟩ := H E AE q S C
    rcases (Two E').mp H' with J|J
    · exact False.elim (N' J)
    · rwa [J,FF] at C'
  have Fx := support x Sx Cx
  have Fy := support y Sy Cy
  have KL : k≠l := by
    intro T
    subst l
    have Eq := different_edges_same_corners_different_carriers U k.1 k.2 K e f x y
      Er Fr Ek Fl XY Sx Sy Cx Cy Fx Fy
    exact NE (EE.trans (Eq.trans FF.symm))
  refine ⟨k,l,x,y,K,L,KL,XY,edge_closure_on_carrier (CapPhaseIso.PointList P) k K e x Er Ek Cx,
    edge_closure_on_carrier (CapPhaseIso.PointList P) k K e y Er Ek Cy,
    edge_closure_on_carrier (CapPhaseIso.PointList P) l L f x Fr Fl Fx,edge_closure_on_carrier (CapPhaseIso.PointList P) l L f y Fr Fl Fy,
    ⟨e,Er,Ek,Cx,Cy,?_⟩,⟨f,Fr,Fl,Fx,Fy,?_⟩⟩
  · intro p Pp
    exact (AE.2 p ((Eeq p).mpr Pp)).1
  · intro p Pp
    exact (AF.2 p ((Feq p).mpr Pp)).1

theorem any_no_dangling_face_maps_to_seed
    (P : Int→Completion×Completion) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P 470=(-1,0)) (S : ∀ j,0<j→j<470→0<(P j).2)
    (M : ∀ i<235,Covers s (boxAt boxes i) (PointList (half P) i))
    (C : CompleteReduced (PointList (half P))) (a : Pt)
    (L : LiteralFace (PointList (half P)) (Component (Away (PointList (half P))) a))
    (N : NoDanglingFaceEdge (PointList (half P)) a) :
    ∃ (g : Pt→Pt) (f : Nat→Nat),CapOrbitFace235.PhaseMove (half P) f g ∧
      ArrangementIso (PointList (half P)) g (permute f) ∧
      Image g (Component (Away (PointList (half P))) a)=OpenCap (PointList (half P)) := by
  have B : Ordered235 (half P) := ⟨O,half_add P A,fun i=>U (2*i),H,fun i I J=>S (2*i) (by omega) (by omega)⟩
  obtain ⟨k,l,x,y,K,L',NE,XY,Kx,Ky,Lx,Ly,Ek,El⟩ := two_edges_share_corners_if_no_dangling B a L N
  exact identified_faces_are_seed_images P O A U H S M (point_ne B) C a x y k l K L' NE XY Kx Ky Lx Ly Ek El

end A359009.CapFaceIncidenceReduction
