import OddPolygonCorners
import CapNoDangling235

namespace A359009.OddPolygonNoDangling
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open CapConnected (Connected Component Closure)
open CapArrangementIso (Boundary)
open CapLocalContinuity CapIntervalConnected CapTopoIso CapGapSmallLink CapStereoIntervals CapLinkTransverse CapPuncturedLink
open OddPolygonCandidate OddPolygonArrangement OddPolygonCenterFinite OddPolygonChambers OddPolygonEdgeGaps OddPolygonCorners
open OddPolygonCircularEdges (regular_self)
open OddPolygonNoAlternating (doubled_left doubled_right)
open CapNoDangling235 (isolate_finite)
open CapChambersOpen (box_reflexive)
open CapRegularBoundaryLocal (outside_closure_open)
open CircularEdgeObstruction (component_sub)
open ChordSeparation CapAlgebra

abbrev Pt := ComplexPair Completion
abbrev F := Completion
open CircularStereographic (all_except_pole)
open CapEdgeInterval235 (SameGap)
local notation "pw" => Power

def EdgeOf (n : Nat) (P : Nat→Pt) (E : Pt→Prop) : Prop :=
  ∃ p,Regular n P p∧∀ w,E w↔Component (Regular n P) p w

def LiteralFace (n : Nat) (P : Nat→Pt) (S : Pt→Prop) : Prop :=
  (∃ a,Away n P a∧∀ p,S p↔Component (Away n P) a p) ∧
    ∃ U V : Pt→Prop,U≠V∧
      ∀ E : Pt→Prop,(EdgeOf n P E∧(∀ p,E p→Boundary S p))↔E=U∨E=V

def FaceEdge (n : Nat) (P : Nat→Pt) (a : Pt) (E : Pt→Prop) : Prop :=
  EdgeOf n P E ∧ ∀ p,E p→Boundary (Component (Away n P) a) p

def NoDanglingFaceEdge (n : Nat) (P : Nat→Pt) (a : Pt) : Prop :=
  ∀ E,FaceEdge n P a E→∀ x,SingularAt n P x→Closure E x→
    ∃ F,FaceEdge n P a F∧F≠E∧Closure F x

theorem polygon_edge_single_hit_link {n : Nat} {P : Int→Completion×Completion} (U : OrderedPhase n P)
    (i j : Nat) (K : (i,j)∈labels n) (a p : Pt) (A : Regular n (Pts P) a)
    (Z : pw (Pts P) (i,j) a=0) (S : SingularAt n (Pts P) p)
    (L : Closure (Component (Regular n (Pts P)) a) p) (e : F) (E : 0<e) :
    let V := Pts P
    ∃ z, Component (Regular n V) a z∧0<norm (z-p)∧norm (z-p)<e*e∧
      (∀ w,Component (Regular n V) a w→norm (w-p)=norm (z-p)→w=z) := by
  let V := Pts P
  let c := V i+V j
  let u := p-c
  have ⟨I,J⟩ := (label_iff n i j).mp K
  have R : 0<norm (V j-V i) := norm_pos_of_ne_zero _ (fun Q=>point_ne U i j I J (by grind))
  have P0 := edge_closure_on_carrier V (i,j) K a p A Z L
  have Norm : norm u=norm (V j-V i) := radial_eq _ _ _ P0
  have U0 : 0<norm u := by rwa [Norm]
  have P' : c+u=p := by unfold u; grind
  have Ne : V i+V i≠V j+V j := by
    intro Q
    apply point_ne U i j I J
    have A := congrArg ComplexPair.re Q
    have B := congrArg ComplexPair.im Q
    simp only [re_add] at A
    simp only [im_add] at B
    apply ComplexPair.ext <;> grind
  have Ex : ∃ q, q≠p∧SingularAt n V q∧pw V (i,j) q=0 := by
    by_cases Q : V i+V i=p
    · exact ⟨V j+V j,fun E=>Ne (Q.trans E.symm),
        doubled_singular n U.atLeastThree V i j K j (Or.inr rfl),doubled_right V i j⟩
    · exact ⟨V i+V i,Q,doubled_singular n U.atLeastThree V i j K i (Or.inl rfl),doubled_left V i j⟩
  obtain ⟨q,Q,Sq,Zq⟩ := Ex
  obtain ⟨T,Tape⟩ := finite_singular_parameters n V (distinct_centers U) c u U0
  have Has : ∃ t,t∈T := by
    have Nq : norm (q-c)=norm u := by rw [Norm]; exact radial_eq _ _ _ Zq
    obtain ⟨t,W⟩ := all_except_pole c u q U0 Nq (by rw [P']; exact Q)
    exact ⟨t,(Tape t).mpr (W.symm ▸ Sq)⟩
  obtain ⟨x,X,Eq⟩ := edge_is_parameter_gap n V (i,j) K p a A Z S P0 R T Tape
  have Clo : Closure (ParamArc c u (SameGap T x)) (c+u) := by rwa [P',←Eq]
  obtain ⟨z,Z,_,N,B,Only⟩ := small_link_meets_gap_once c u U0 T Has x X Clo e E
  rw [P'] at N B Only
  exact ⟨z,Eq.symm ▸ Z,N,B,fun w W D=>Only w (Eq ▸ W) D⟩

theorem arbitrary_literal_face_no_dangling {n : Nat} {P : Int→Completion×Completion} (U : OrderedPhase n P)
    (f : Pt) (L : LiteralFace n (Pts P) (Component (Away n (Pts P)) f)) :
    NoDanglingFaceEdge n (Pts P) f := by
  classical
  let V := Pts P
  let Face := Component (Away n V) f
  obtain ⟨_,E1,E2,D,Two⟩ := L
  intro E AE p S Cl
  have Rival : ∃ F,FaceEdge n V f F∧F≠E∧∀ q,FaceEdge n V f q→q=E∨q=F := by
    rcases (Two E).mp AE with A|A
    · refine ⟨E2,(Two E2).mpr (Or.inr rfl),by rw [A]; exact D.symm,?_⟩
      intro q Q
      rw [A]
      exact (Two q).mp Q
    · refine ⟨E1,(Two E1).mpr (Or.inl rfl),by rw [A]; exact D,?_⟩
      intro q Q
      rw [A]
      exact ((Two q).mp Q).symm
  obtain ⟨F,AF,NE,Other⟩ := Rival
  by_cases A : Closure F p
  · exact ⟨F,AF,NE,A⟩
  · exfalso
    obtain ⟨d,D,B⟩ := outside_closure_open F p trivial A
    obtain ⟨list,Tape⟩ := polygon_singular_finite U
    obtain ⟨g,G,Isol⟩ := isolate_finite p list
    obtain ⟨v,Vr,VE⟩ := AE.1
    obtain ⟨⟨i,j⟩,K,Z,_⟩ := (show Regular n V v from Vr)
    have ⟨I,J⟩ := (label_iff n i j).mp K
    let c := V i+V j
    let r := norm (V j-V i)
    have R : 0<r := norm_pos_of_ne_zero _ (fun H=>point_ne U i j I J (by grind))
    have Eq : E=Component (Regular n V) v := funext fun z=>propext (VE z)
    have Cp : Closure (Component (Regular n V) v) p := Eq ▸ Cl
    have P0 := edge_closure_on_carrier V (i,j) K v p Vr Z Cp
    obtain ⟨h,H,H1,Hr⟩ := small_parameter (4*r) 1 (by grind) (by grind)
    let e := if d≤g then (if d≤h then d else h) else (if g≤h then g else h)
    have Ee : 0<e := by unfold e; split <;> split <;> grind
    have Ed : e≤d := by unfold e; split <;> split <;> grind
    have Eg : e≤g := by unfold e; split <;> split <;> grind
    have Eh : e≤h := by unfold e; split <;> split <;> grind
    obtain ⟨z,Zv,Z0,Zr,Only⟩ := polygon_edge_single_hit_link U i j K v p Vr Z S Cp e Ee
    have Zp := edge_zero_label v z Vr (i,j) K Z Zv
    have Zreg := component_sub Zv
    have Bz := AE.2 z ((VE z).mpr Zv)
    have Pn : norm (p-c)=r := radial_eq _ _ _ P0
    have Zn : norm (z-c)=r := radial_eq _ _ _ Zp
    have Zsmall : norm (z-p)<4*r := by
      have E1 := mul_le_mul_of_nonneg_left Eh (Std.le_of_lt Ee)
      have E2 := mul_le_mul_of_nonneg_right (show e≤1 by grind) (Std.le_of_lt Ee)
      grind
    have Af : Away n V f := by
      obtain ⟨q,Q,_⟩ := Bz.1 1 (by grind)
      obtain ⟨T,U,_,Sub,_⟩ := Q
      exact Sub f U
    have Sign : pw V (i,j) f<0∨0<pw V (i,j) f := by
      have NZ := Af (i,j) K
      grind
    have param : ∃ a b, PuncturedLink p (z-p) a∧PuncturedLink p (z-p) b∧Face a∧¬Face b := by
      have link (q : Pt) (H : norm (q-p)=norm (z-p)) (N : pw V (i,j) q≠0) :
          PuncturedLink p (z-p) q := by
        refine ⟨H,?_⟩
        intro E
        have F : q=z := by grind
        exact N (F ▸ Zp)
      rcases Sign with SF|SF
      · obtain ⟨k,K0,C⟩ := inside_near_in_face V (i,j) K f z Zreg Zp Bz.1 SF
        obtain ⟨a,b,Na,Nb,La,Lb,Pa,Pb⟩ := link_crossing_arbitrarily_near c p z r k Pn Zn Z0 Zsmall K0
        have Ap : pw V (i,j) a<0 := by unfold Power; rw [power_identity]; change norm (a-c)-r<0; grind
        have Bp : 0<pw V (i,j) b := by unfold Power; rw [power_identity]; change 0<norm (b-c)-r; grind
        exact ⟨a,b,link a La (by grind),link b Lb (by grind),C a Na Ap,
          fun H=>by have L := negative_in_component (i,j) K H SF; grind⟩
      · obtain ⟨k,K0,C⟩ := outside_near_in_face V (i,j) K f z Zreg Zp Bz.1 SF R
        obtain ⟨a,b,Na,Nb,La,Lb,Pa,Pb⟩ := link_crossing_arbitrarily_near c p z r k Pn Zn Z0 Zsmall K0
        have Ap : pw V (i,j) a<0 := by unfold Power; rw [power_identity]; change norm (a-c)-r<0; grind
        have Bp : 0<pw V (i,j) b := by unfold Power; rw [power_identity]; change 0<norm (b-c)-r; grind
        exact ⟨b,a,link b Lb (by grind),link a La (by grind),C b Nb Bp,
          fun H=>by have L := positive_in_component (i,j) K H SF; grind⟩
    obtain ⟨a,b,Aa,Ba,Fa,Fb⟩ := param
    obtain ⟨w,⟨Link,Wne⟩,Wb⟩ := connected_crosses_boundary _ _
      (component_open (n:=n) V f) (punctured_link_connected p (z-p) Z0) a b Aa Ba Fa Fb
    have Nw := square_near e Ee p w (by rwa [Link])
    have wne : w≠z := by intro W; exact Wne (by grind)
    rcases boundary_of_component_regular_or_singular V f w Wb with RegularW|SingularW
    · obtain ⟨k,K,Zero,_⟩ := (show Regular n V w from RegularW)
      have ⟨Ik,Jk⟩ := (label_iff n k.1 k.2).mp K
      have Kr := norm_pos_of_ne_zero (V k.2-V k.1) (fun H=>point_ne U k.1 k.2 Ik Jk (by grind))
      have EW : FaceEdge n V f (Component (Regular n V) w) :=
        ⟨⟨w,RegularW,fun _=>Iff.rfl⟩,regular_edge_all_boundary V k K f w RegularW Zero Wb.1 Kr⟩
      have Self := regular_self V w RegularW
      rcases Other _ EW with A|A
      · rw [A,Eq] at Self
        exact wne (Only w Self Link)
      · rw [A] at Self
        have Not := B w trivial ⟨close_mono Ed Nw.1,close_mono Ed Nw.2⟩
        exact Not (fun e E=>⟨w,Self,box_reflexive e E w⟩)
    · have E := Isol w ((Tape w).mpr SingularW) ⟨close_mono Eg Nw.1,close_mono Eg Nw.2⟩
      rw [E] at Link
      have T : norm (p-p)=0 := by
        unfold norm OrderedCircle.normSq
        simp only [re_sub,im_sub]
        grind
      grind

end A359009.OddPolygonNoDangling
