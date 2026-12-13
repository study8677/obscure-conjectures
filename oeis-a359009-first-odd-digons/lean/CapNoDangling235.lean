import CapLinkTransverse
import CapFaceIncidenceReduction

namespace A359009.CapNoDangling235
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open CapConnected CapArrangement CapArrangementIso CapChambersOpen CapLocalContinuity CapIntervalConnected CapTopoIso
open CapRegularPolygonCore CapSingularFinite CapEdgeInterval235 CapFiniteNeighbors CapPolygonEdges235 CapGapSmallLink
open CapRegularBoundaryLocal CapPuncturedLink CapLinkTransverse CapFaceIncidenceReduction ChordSeparation CapAlgebra
open CircularStereographic CircularEdgeObstruction CapPhaseIso CapAlternatingExclude CapStereoIntervals CapEdgeObstruction

abbrev F := Completion
abbrev Pt := ComplexPair F

theorem avoid_one_point (p q : Pt) (N : p≠q) :
    ∃ e : F,0<e∧¬Near e p q := by
  have D := norm_pos_of_ne_zero (q-p) (fun H=>N (by grind))
  obtain ⟨e,E,E1,L⟩ := small_parameter (norm (q-p)) 1 D (by grind)
  refine ⟨e/2,by grind,fun S=>?_⟩
  have L' := near_square_half e E p q S
  have M := mul_le_mul_of_nonneg_left E1 (Std.le_of_lt E)
  grind

theorem isolate_finite (p : Pt) (T : List Pt) :
    ∃ e : F,0<e∧∀ q∈T,Near e p q→q=p := by
  induction T with
  | nil => exact ⟨1,by grind,by simp⟩
  | cons q T IH =>
    obtain ⟨d,D,G⟩ := IH
    by_cases Q : q=p
    · refine ⟨d,D,?_⟩
      intro w W
      rcases List.mem_cons.mp W with rfl|Y
      · exact fun _=>Q
      · exact G w Y
    · obtain ⟨f,E,K⟩ := avoid_one_point p q (fun H=>Q H.symm)
      classical
      let e := if d≤f then d else f
      have E0 : 0<e := by unfold e; split <;> grind
      have Ed : e≤d := by unfold e; split <;> grind
      have Ef : e≤f := by unfold e; split <;> grind
      refine ⟨e,E0,?_⟩
      intro w W H
      rcases List.mem_cons.mp W with rfl|I
      · exact False.elim (K ⟨close_mono Ef H.1,close_mono Ef H.2⟩)
      · exact G _ I ⟨close_mono Ed H.1,close_mono Ed H.2⟩

theorem polygon_edge_single_hit_link {P : Int→Completion×Completion} (U : Ordered235 P)
    (i j : Nat) (K : (i,j)∈labels) (a p : Pt) (A : Regular (PointList P) a)
    (Z : pw (PointList P) (i,j) a=0) (S : SingularAt (PointList P) p)
    (L : Closure (Component (Regular (PointList P)) a) p) (e : F) (E : 0<e) :
    let V := PointList P
    ∃ z, Component (Regular V) a z∧0<norm (z-p)∧norm (z-p)<e*e∧
      (∀ w,Component (Regular V) a w→norm (w-p)=norm (z-p)→w=z) := by
  let V := PointList P
  let c := V i+V j
  let u := p-c
  have ⟨I,J⟩ := (label_iff i j).mp K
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
  have Ex : ∃ q, q≠p∧SingularAt V q∧pw V (i,j) q=0 := by
    by_cases Q : V i+V i=p
    · exact ⟨V j+V j,fun E=>Ne (Q.trans E.symm),
        doubled_singular V i j K j (Or.inr rfl),doubled_right V i j⟩
    · exact ⟨V i+V i,Q,doubled_singular V i j K i (Or.inl rfl),doubled_left V i j⟩
  obtain ⟨q,Q,Sq,Zq⟩ := Ex
  obtain ⟨T,Tape⟩ := finite_singular_parameters V (distinct_centers U) c u U0
  have Has : ∃ t,t∈T := by
    have Nq : norm (q-c)=norm u := by rw [Norm]; exact radial_eq _ _ _ Zq
    obtain ⟨t,W⟩ := all_except_pole c u q U0 Nq (by rw [P']; exact Q)
    exact ⟨t,(Tape t).mpr (W.symm ▸ Sq)⟩
  obtain ⟨x,X,Eq⟩ := edge_is_parameter_gap V (i,j) K p a A Z S P0 R T Tape
  have Clo : Closure (ParamArc c u (SameGap T x)) (c+u) := by rwa [P',←Eq]
  obtain ⟨z,Z,_,N,B,Only⟩ := small_link_meets_gap_once c u U0 T Has x X Clo e E
  rw [P'] at N B Only
  exact ⟨z,Eq.symm ▸ Z,N,B,fun w W D=>Only w (Eq ▸ W) D⟩

theorem arbitrary_literal_face_no_dangling {P : Int→Completion×Completion} (U : Ordered235 P)
    (f : Pt) (L : LiteralFace (PointList P) (Component (Away (PointList P)) f)) :
    NoDanglingFaceEdge (PointList P) f := by
  classical
  let V := PointList P
  let Face := Component (Away V) f
  obtain ⟨_,E1,E2,D,Two⟩ := L
  intro E AE p S Cl
  have Rival : ∃ F,FaceEdge V f F∧F≠E∧∀ q,FaceEdge V f q→q=E∨q=F := by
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
    obtain ⟨⟨i,j⟩,K,Z,_⟩ := (show Regular V v from Vr)
    have ⟨I,J⟩ := (label_iff i j).mp K
    let c := V i+V j
    let r := norm (V j-V i)
    have R : 0<r := norm_pos_of_ne_zero _ (fun H=>point_ne U i j I J (by grind))
    have Eq : E=Component (Regular V) v := funext fun z=>propext (VE z)
    have Cp : Closure (Component (Regular V) v) p := Eq ▸ Cl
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
    have Af : Away V f := by
      obtain ⟨q,Q,_⟩ := Bz.1 1 (by grind)
      obtain ⟨T,U,_,Sub,_⟩ := Q
      exact Sub f U
    have Sign : pw V (i,j) f<0∨0<pw V (i,j) f := by
      have NZ := (away_labels V f).mp Af (i,j) K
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
        have Ap : pw V (i,j) a<0 := by unfold pw; rw [power_identity]; change norm (a-c)-r<0; grind
        have Bp : 0<pw V (i,j) b := by unfold pw; rw [power_identity]; change 0<norm (b-c)-r; grind
        exact ⟨a,b,link a La (by grind),link b Lb (by grind),C a Na Ap,
          fun H=>by have L := negative_in_component (i,j) K H SF; grind⟩
      · obtain ⟨k,K0,C⟩ := outside_near_in_face V (i,j) K f z Zreg Zp Bz.1 SF R
        obtain ⟨a,b,Na,Nb,La,Lb,Pa,Pb⟩ := link_crossing_arbitrarily_near c p z r k Pn Zn Z0 Zsmall K0
        have Ap : pw V (i,j) a<0 := by unfold pw; rw [power_identity]; change norm (a-c)-r<0; grind
        have Bp : 0<pw V (i,j) b := by unfold pw; rw [power_identity]; change 0<norm (b-c)-r; grind
        exact ⟨b,a,link b Lb (by grind),link a La (by grind),C b Nb Bp,
          fun H=>by have L := positive_in_component (i,j) K H SF; grind⟩
    obtain ⟨a,b,Aa,Ba,Fa,Fb⟩ := param
    obtain ⟨w,Link,Wne,Wb⟩ := chamber_link_crosses_elsewhere V f p (z-p) a b Z0 Aa Ba Fa Fb
    have Nw := square_near e Ee p w (by rwa [Link])
    have wne : w≠z := by intro W; exact Wne (by grind)
    rcases boundary_of_component_regular_or_singular V f w Wb with RegularW|SingularW
    · obtain ⟨k,K,Zero,_⟩ := (show Regular V w from RegularW)
      have ⟨Ik,Jk⟩ := (label_iff k.1 k.2).mp K
      have Kr := norm_pos_of_ne_zero (V k.2-V k.1) (fun H=>point_ne U k.1 k.2 Ik Jk (by grind))
      have EW : FaceEdge V f (Component (Regular V) w) :=
        ⟨⟨w,RegularW,fun _=>Iff.rfl⟩,regular_edge_all_boundary V k K f w RegularW Zero Wb.1 Kr⟩
      have Self := CapLiteral235.regular_self V w RegularW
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

end A359009.CapNoDangling235
