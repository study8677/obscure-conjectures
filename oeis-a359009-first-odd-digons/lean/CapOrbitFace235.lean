import CapOnlyOrbit235
import CapSeedUnique235

namespace A359009.CapOrbitFace235
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapConnected CapArrangement CapArrangementIso CapTopoIso CapPhaseIso CapLabelPermutation
open CapCandidateNormalize CapCensusBridge235 CapSharedExclude CapOnlyOrbit235 CapSeedUnique235 CapPairCandidate
open FixedPairReplay CanonicalRowReplay Vertices235

abbrev Pt := ComplexPair Completion

def PhaseMove (P : Int→Completion×Completion) (f : Nat→Nat) (g : Pt→Pt) : Prop :=
  ∃ t : Int, (f=rotate t ∧ g=(fun p=>PhaseDihedral.pt P t*p)) ∨
    (f=reflect t ∧ g=(fun p=>PhaseDihedral.pt P t*conj p))

theorem regular_component_map {P : Nat→Pt} {g : Pt→Pt} {f : Label→Label}
    (I : ArrangementIso P g f) (a : Pt) :
    Image g (Component (Regular P) a)=Component (Regular P) (g a) := by
  funext q
  obtain ⟨p,rfl⟩ := I.topo.surj q
  apply propext
  rw [image_at I.topo]
  have T := component_image I.topo (Regular P) a p
  rw [regular_image I] at T
  exact T.symm

theorem away_component_map {P : Nat→Pt} {g : Pt→Pt} {f : Label→Label}
    (I : ArrangementIso P g f) (a : Pt) :
    Image g (Component (Away P) a)=Component (Away P) (g a) := by
  funext q
  obtain ⟨p,rfl⟩ := I.topo.surj q
  apply propext
  rw [image_at I.topo]
  have T := component_image I.topo (Away P) a p
  rw [away_image I] at T
  exact T.symm

theorem edge_in_map {P : Nat→Pt} {g : Pt→Pt} {f : Label→Label}
    (I : ArrangementIso P g f) (k : Label) (K : k∈labels) (a x y : Pt)
    (E : EdgeIn P k a x y) : EdgeIn P (f k) (g a) (g x) (g y) := by
  obtain ⟨u,U,Z,X,Y,C⟩ := E
  refine ⟨g u,(regular_at I _).mpr U,by rwa [I.power k K],?_,?_,?_⟩
  · rw [←regular_component_map I]
    exact (closure_image I.topo _ _).mpr X
  · rw [←regular_component_map I]
    exact (closure_image I.topo _ _).mpr Y
  · intro p Pp
    obtain ⟨q,rfl⟩ := I.topo.surj p
    rw [←regular_component_map I] at Pp
    rw [←away_component_map I]
    exact (closure_image I.topo _ _).mpr (C q ((image_at I.topo _ _).mp Pp))

theorem identified_faces_are_seed_images (P : Int→Completion×Completion) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P 470=(-1,0)) (S : ∀ j,0<j→j<470→0<(P j).2)
    (M : ∀ i<235,Covers s (boxAt boxes i) (PointList (half P) i))
    (D : ∀ i j : Nat,i<j→j<235→PointList (half P) i≠PointList (half P) j)
    (C : CompleteReduced (PointList (half P))) (a x y : Pt) (k l : Label)
    (K : k∈labels) (L : l∈labels) (N : k≠l) (NE : x≠y)
    (Kx : pw (PointList (half P)) k x=0) (Ky : pw (PointList (half P)) k y=0)
    (Lx : pw (PointList (half P)) l x=0) (Ly : pw (PointList (half P)) l y=0)
    (Ek : EdgeIn (PointList (half P)) k a x y) (El : EdgeIn (PointList (half P)) l a x y) :
    ∃ (g : Pt→Pt) (f : Nat→Nat), PhaseMove (half P) f g ∧
      ArrangementIso (PointList (half P)) g (permute f) ∧
      Image g (Component (Away (PointList (half P))) a)=OpenCap (PointList (half P)) := by
  let V := PointList (half P)
  have W : WitnessedTwoEdge V k l := by
    obtain ⟨v,Vv,Z,X,Y,_⟩ := Ek
    exact ⟨K,L,N,v,Vv,Z,x,y,NE,Kx,Lx,Ky,Ly,X,Y⟩
  have T : WitnessedTwoEdge V l k := by
    obtain ⟨v,Vv,Z,X,Y,_⟩ := El
    exact ⟨L,K,N.symm,v,Vv,Z,x,y,NE,Lx,Kx,Ly,Ky,X,Y⟩
  obtain ⟨f,F,R⟩ := witnessed_pair_maps_to_seed P O A U H S C k l W T
  have unit : ∀ i : Int,normSq (half P i).1 (half P i).2=1 := fun i=>U (2*i)
  have I : ∃ g,PhaseMove (half P) f g ∧ ArrangementIso V g (permute f) := by
    rcases F with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact ⟨_,⟨t,Or.inl ⟨rfl,rfl⟩⟩,rotation_arrangement (half P) (half_add P A) unit H t⟩
    · exact ⟨_,⟨t,Or.inr ⟨rfl,rfl⟩⟩,reflection_arrangement (half P) O (half_add P A) unit H t⟩
  obtain ⟨g,Mv,I⟩ := I
  have pointUnit (i : Nat) (_ : i<235) : norm (V i)=1 := U (2*(2*(i:Int)))
  have r1 := edge_in_map I k K a x y Ek
  have r2 := edge_in_map I l L a x y El
  have n : g x≠g y := fun H=>NE (I.topo.inj x y H)
  have kx : pw V (permute f k) (g x)=0 := by rwa [I.power k K]
  have ky : pw V (permute f k) (g y)=0 := by rwa [I.power k K]
  have lx : pw V (permute f l) (g x)=0 := by rwa [I.power l L]
  have ly : pw V (permute f l) (g y)=0 := by rwa [I.power l L]
  refine ⟨g,f,Mv,I,?_⟩
  rw [away_component_map I]
  rcases R with ⟨R1,R2⟩|⟨R1,R2⟩
  · rw [R1] at kx ky r1
    rw [R2] at lx ly r2
    exact seed_unique_given_edge_corners M pointUnit D (g a) _ _ n kx ky lx ly r1 r2
  · rw [R1] at kx ky r1
    rw [R2] at lx ly r2
    exact seed_unique_given_edge_corners M pointUnit D (g a) _ _ n lx ly kx ky r2 r1

end A359009.CapOrbitFace235
