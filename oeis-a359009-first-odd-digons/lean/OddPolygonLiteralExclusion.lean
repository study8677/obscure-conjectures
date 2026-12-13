import OddPolygonNoDangling
import OddPolygonWitnessCensus

namespace A359009.OddPolygonLiteralExclusion
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapConnected (Component Closure)
open OddPolygonCandidate OddPolygonArrangement OddPolygonCenterFinite OddPolygonCorners OddPolygonNoDangling
open OddPolygonWitnessCensus
open CapSharedExclude (half half_add)
open CanonicalRunReplay CanonicalRowReplay

abbrev Pt := ComplexPair Completion
local notation "pw" => Power

def EdgeIn (n : Nat) (P : Nat→Pt) (k : Label) (a x y : Pt) : Prop :=
  ∃ v : Pt,Regular n P v∧pw P k v=0∧
    Closure (Component (Regular n P) v) x∧Closure (Component (Regular n P) v) y∧
      ∀ z,Component (Regular n P) v z→Closure (Component (Away n P) a) z

theorem two_edges_share_corners_if_no_dangling {n : Nat} {P : Int→Completion×Completion}
    (U : OrderedPhase n P) (a : Pt)
    (F : LiteralFace n (Pts P) (Component (Away n (Pts P)) a)) (H : NoDanglingFaceEdge n (Pts P) a) :
    ∃ (k l : Label) (x y : Pt), k∈labels n∧l∈labels n∧k≠l∧x≠y∧
      pw (Pts P) k x=0∧pw (Pts P) k y=0∧pw (Pts P) l x=0∧pw (Pts P) l y=0∧
      EdgeIn n (Pts P) k a x y∧EdgeIn n (Pts P) l a x y := by
  obtain ⟨_,E,F,NE,Two⟩ := F
  have AE : FaceEdge n (Pts P) a E := (Two E).mpr (Or.inl rfl)
  have AF : FaceEdge n (Pts P) a F := (Two F).mpr (Or.inr rfl)
  obtain ⟨e,Er,Eeq⟩ := AE.1
  obtain ⟨f,Fr,Feq⟩ := AF.1
  obtain ⟨k,K,Ek,_⟩ := (show Regular n (Pts P) e from Er)
  obtain ⟨l,L,Fl,_⟩ := (show Regular n (Pts P) f from Fr)
  have EE : E=Component (Regular n (Pts P)) e := funext fun x=>propext (Eeq x)
  have FF : F=Component (Regular n (Pts P)) f := funext fun x=>propext (Feq x)
  obtain ⟨x,y,XY,Cert⟩ := polygon_edge_exact_singular_corners U k.1 k.2 K e Er Ek
  have ⟨Sx,Cx⟩ := (Cert x).mpr (Or.inl rfl)
  have ⟨Sy,Cy⟩ := (Cert y).mpr (Or.inr rfl)
  have support (q : Pt) (S : SingularAt n (Pts P) q) (C : Closure (Component (Regular n (Pts P)) e) q) :
      Closure (Component (Regular n (Pts P)) f) q := by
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
  refine ⟨k,l,x,y,K,L,KL,XY,edge_closure_on_carrier (Pts P) k K e x Er Ek Cx,
    edge_closure_on_carrier (Pts P) k K e y Er Ek Cy,
    edge_closure_on_carrier (Pts P) l L f x Fr Fl Fx,edge_closure_on_carrier (Pts P) l L f y Fr Fl Fy,
    ⟨e,Er,Ek,Cx,Cy,?_⟩,⟨f,Fr,Fl,Fx,Fy,?_⟩⟩
  · intro p Pp
    exact (AE.2 p ((Eeq p).mpr Pp)).1
  · intro p Pp
    exact (AF.2 p ((Feq p).mpr Pp)).1

theorem no_literal_digon_given_census
    (n : Nat) (N : 3≤n) (Odd : n%2=1) (P : Int→Completion×Completion) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P ((n:Int)+(n:Int))=(-1,0)) (S : ∀ i,0<i→i<(n:Int)+(n:Int)→0<(P i).2)
    (C : ∀ i j k : Nat,0<i→i<j→j<k→k<n→firstLabel i j≤k→k<pastLabel n i j→
      CutOrSingle n (Pts (half P)) i j k) (F : Pt→Prop) :
    ¬LiteralFace n (Pts (half P)) F := by
  intro G
  obtain ⟨a,_,Eq⟩ := G.1
  have E : F=Component (Away n (Pts (half P))) a := funext fun q=>propext (Eq q)
  rw [E] at G
  have H' : half P n=(-1,0) := by unfold half; rw [show (2:Int)*n=(n:Int)+n by omega]; exact H
  have B : OrderedPhase n (half P) :=
    ⟨N,Odd,O,half_add P A,fun j=>U (2*j),H',fun j I J=>S (2*j) (by omega) (by omega)⟩
  have No := arbitrary_literal_face_no_dangling B a G
  obtain ⟨k,l,x,y,K,L,KL,XY,Kx,Ky,Lx,Ly,Ek,El⟩ := two_edges_share_corners_if_no_dangling B a G No
  have K' : Valid n k := (label_iff n k.1 k.2).mp K
  have L' : Valid n l := (label_iff n l.1 l.2).mp L
  obtain ⟨u,Uu,EqU,Xu,Yu,_⟩ := Ek
  obtain ⟨v,Vv,EqV,Xv,Yv,_⟩ := El
  exact no_witnessed_pair_if_census_excludes_all n N Odd P O A U H S C k l
    ⟨K',L',KL,u,Uu,EqU,x,y,XY,Kx,Lx,Ky,Ly,Xu,Yu⟩
    ⟨L',K',KL.symm,v,Vv,EqV,x,y,XY,Lx,Kx,Ly,Ky,Xv,Yv⟩

end A359009.OddPolygonLiteralExclusion
