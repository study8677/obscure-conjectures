import CapPolygonEdges235

namespace A359009.CapEdgeCornerExact
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open CapConnected CapArrangement CapArrangementIso CapLabelPermutation CapPhaseIso CapAlternatingExclude
open CapSingularFinite CapRegularPolygonCore CapEdgeEndpoints235 CapPolygonEdges235 CapFiniteNeighbors CapStereoIntervals
open CapEdgeInterval235 CircularStereographic CircularArcConnected CircularArcNoHoles ChordSeparation CapLocalContinuity

abbrev F := Completion
abbrev Pt := ComplexPair F

theorem singular_param_closure_nearest (c u : Pt) (N : 0<norm u) (T : List F) (x v : F)
    (X : x∉T) (V : v∈T)
    (C : Closure (ParamArc c u (SameGap T x)) (point c u v)) :
    (v<x∧∀ w∈T,w<x→w≤v)∨(x<v∧∀ w∈T,x<w→v≤w) := by
  have NE : v≠x := fun E=>X (E ▸ V)
  by_cases H : v<x
  · refine Or.inl ⟨H,?_⟩
    intro w W Wx
    by_cases E : w≤v
    · exact E
    · have VW : v<w := by grind
      have Pos := (side_parameter_iff c u w v N).1.mpr VW
      obtain ⟨ε,E',J⟩ := side_pos_open (fun _=>True) (c+u) (point c u w)
        (point c u v) trivial Pos
      obtain ⟨q,Q,R⟩ := C ε E'
      obtain ⟨t,S,rfl⟩ := Q
      have P := J _ trivial R
      have B := (side_parameter_iff c u w t N).1.mp P
      have A := (S w W).1 Wx
      grind
  · have H' : x<v := by grind
    refine Or.inr ⟨H',?_⟩
    intro w W Wx
    by_cases E : v≤w
    · exact E
    · have WV : w<v := by grind
      have Neg := (side_parameter_iff c u w v N).2.mpr WV
      obtain ⟨ε,E',J⟩ := side_neg_open (fun _=>True) (c+u) (point c u w)
        (point c u v) trivial Neg
      obtain ⟨q,Q,R⟩ := C ε E'
      obtain ⟨t,S,rfl⟩ := Q
      have P := J _ trivial R
      have B := (side_parameter_iff c u w t N).2.mp P
      have A := (S w W).2 Wx
      grind

theorem bounded_gap_not_pole (c u : Pt) (N : 0<norm u) (T : List F) (x a b : F)
    (A : a∈T) (B : b∈T) (L : a<x) (R : x<b) :
    ¬Closure (ParamArc c u (SameGap T x)) (c+u) := by
  let m := mag a+mag b
  have Ma := mag_spec a
  have Mb := mag_spec b
  apply pole_not_in_closure _ c u N m (by unfold m; grind)
  rintro q ⟨t,W,E⟩
  have At := (W a A).1 L
  have Bt := (W b B).2 R
  exact ⟨t,E,by unfold m; grind,by unfold m; grind⟩

theorem gap_has_exactly_two_singular_closure_points
    (P : Nat→Pt) (c u : Pt) (N : 0<norm u)
    (Pole : SingularAt P (c+u)) (T : List F)
    (Tape : ∀ t,t∈T↔SingularAt P (point c u t)) (Has : ∃ v,v∈T) (x : F) (X : x∉T)
    (On : ∀ q, Closure (ParamArc c u (SameGap T x)) q→norm (q-c)=norm u) :
    ∃ l r, l≠r ∧ ∀ q, (SingularAt P q∧Closure (ParamArc c u (SameGap T x)) q) ↔ q=l∨q=r := by
  have LC (a : F) (A : a<x) (Max : ∀ v∈T,v<x→v≤a) :
      Closure (ParamArc c u (SameGap T x)) (point c u a) :=
    endpoint_left c u N _ a x A (fun t At Tx v V=>⟨fun H=>by have K := Max v V H; grind,
      fun H=>by grind⟩)
  have RC (b : F) (B : x<b) (Min : ∀ v∈T,x<v→b≤v) :
      Closure (ParamArc c u (SameGap T x)) (point c u b) :=
    endpoint_right c u N _ x b B (fun t Xt Tb v V=>⟨fun H=>by grind,
      fun H=>by have K := Min v V H; grind⟩)
  have Lpole (No : ∀ v∈T,x≤v) : Closure (ParamArc c u (SameGap T x)) (c+u) := by
    intro e E
    obtain ⟨K,K0,H⟩ := pole_approx c u e E
    let t := -K-mag x-1
    have M := mag_spec x
    have L : t<x := by unfold t; grind
    have W : t< -K := by unfold t; grind
    refine ⟨point c u t,⟨t,?_,rfl⟩,H t (Or.inr W)⟩
    intro v V
    have D := No v V
    exact ⟨fun J=>False.elim (by grind),fun J=>by grind⟩
  have Rpole (No : ∀ v∈T,v≤x) : Closure (ParamArc c u (SameGap T x)) (c+u) := by
    intro e E
    obtain ⟨K,K0,H⟩ := pole_approx c u e E
    let t := K+mag x+1
    have M := mag_spec x
    have L : x<t := by unfold t; grind
    have W : K<t := by unfold t; grind
    refine ⟨point c u t,⟨t,?_,rfl⟩,H t (Or.inl W)⟩
    intro v V
    have D := No v V
    exact ⟨fun J=>by grind,fun J=>False.elim (by grind)⟩
  have near (q : Pt) (S : SingularAt P q) (C : Closure (ParamArc c u (SameGap T x)) q) (NE : q≠c+u) :
      ∃ t∈T,point c u t=q ∧ ((t<x∧∀ w∈T,w<x→w≤t)∨(x<t∧∀ w∈T,x<w→t≤w)) := by
    obtain ⟨t,H⟩ := all_except_pole c u q N (On q C) NE
    have L := (Tape t).mpr (H.symm ▸ S)
    exact ⟨t,L,H,singular_param_closure_nearest c u N T x t X L (H.symm ▸ C)⟩
  rcases nearest_left T x with ⟨a,A,Ax,Max⟩|NoL <;> rcases nearest_right T x with ⟨b,B,Xb,Min⟩|NoR
  · refine ⟨point c u a,point c u b,fun G=>by have := param_injective c u N _ _ G; grind,fun q=>⟨?_,?_⟩⟩
    · rintro ⟨S,C⟩
      have NE : q≠c+u := fun E=> bounded_gap_not_pole c u N T x a b A B Ax Xb (E ▸ C)
      obtain ⟨t,Tt,Et,(⟨L,LM⟩|⟨R,RM⟩)⟩ := near q S C NE
      · have F : t=a := by have := Max t Tt L; have := LM a A Ax; grind
        exact Or.inl (Et.symm.trans (congrArg (point c u) F))
      · have F : t=b := by have := Min t Tt R; have := RM b B Xb; grind
        exact Or.inr (Et.symm.trans (congrArg (point c u) F))
    · rintro (rfl|rfl)
      · exact ⟨(Tape a).mp A,LC a Ax Max⟩
      · exact ⟨(Tape b).mp B,RC b Xb Min⟩
  · refine ⟨point c u a,c+u,not_pole c u a N,fun q=>⟨?_,?_⟩⟩
    · rintro ⟨S,C⟩
      by_cases E : q=c+u
      · exact Or.inr E
      · obtain ⟨t,Tt,Et,(⟨L,LM⟩|⟨R,_⟩)⟩ := near q S C E
        · have F : t=a := by have := Max t Tt L; have := LM a A Ax; grind
          exact Or.inl (Et.symm.trans (congrArg (point c u) F))
        · have := NoR t Tt
          grind
    · rintro (rfl|rfl)
      · exact ⟨(Tape a).mp A,LC a Ax Max⟩
      · exact ⟨Pole,Rpole NoR⟩
  · refine ⟨c+u,point c u b,(not_pole c u b N).symm,fun q=>⟨?_,?_⟩⟩
    · rintro ⟨S,C⟩
      by_cases E : q=c+u
      · exact Or.inl E
      · obtain ⟨t,Tt,Et,(⟨L,_⟩|⟨R,RM⟩)⟩ := near q S C E
        · have := NoL t Tt
          grind
        · have F : t=b := by have := Min t Tt R; have := RM b B Xb; grind
          exact Or.inr (Et.symm.trans (congrArg (point c u) F))
    · rintro (rfl|rfl)
      · exact ⟨Pole,Lpole NoL⟩
      · exact ⟨(Tape b).mp B,RC b Xb Min⟩
  · obtain ⟨v,V⟩ := Has
    have E : v=x := by have := NoL v V; have := NoR v V; grind
    exact False.elim (X (E ▸ V))

theorem polygon_edge_exact_singular_corners {P : Int→Completion×Completion} (U : Ordered235 P)
    (i j : Nat) (K : (i,j)∈labels) (a : Pt) (A : Regular (PointList P) a)
    (Z : pw (PointList P) (i,j) a=0) :
    let V := PointList P
    ∃ l r : Pt, l≠r ∧ ∀ q, (SingularAt V q∧Closure (Component (Regular V) a) q) ↔ q=l∨q=r := by
  let V := PointList P
  let p := V i+V i
  let q := V j+V j
  let c := V i+V j
  let u := p-c
  have ⟨I,J⟩ := (label_iff i j).mp K
  have N : V i≠V j := point_ne U i j I J
  have pq : p≠q := by
    intro E
    apply N
    have Er := congrArg ComplexPair.re E
    have Ei := congrArg ComplexPair.im E
    unfold p q at Er Ei
    simp only [re_add] at Er
    simp only [im_add] at Ei
    apply ComplexPair.ext <;> grind
  have R : 0<norm (V j-V i) := norm_pos_of_ne_zero _ (fun E=>N (by grind))
  have P0 := doubled_left V i j
  have S := doubled_singular V i j K i (Or.inl rfl)
  have B := doubled_singular V i j K j (Or.inr rfl)
  have Pe : c+u=p := by unfold u; grind
  have Nu : norm u=norm (V j-V i) := radial_eq _ _ _ P0
  have Un : 0<norm u := by rwa [Nu]
  obtain ⟨T,Tape⟩ := finite_singular_parameters V (distinct_centers U) c u Un
  have H : ∃ v,v∈T := by
    have Qn : norm (q-c)=norm u := by rw [Nu]; exact radial_eq _ _ _ (doubled_right V i j)
    obtain ⟨v,Vv⟩ := all_except_pole c u q Un Qn (by rw [Pe]; exact pq.symm)
    exact ⟨v,(Tape v).mpr (Vv.symm ▸ B)⟩
  obtain ⟨x,X,W⟩ := edge_is_parameter_gap V (i,j) K p a A Z S P0 R T Tape
  have On (w : Pt) (Cl : Closure (ParamArc c u (SameGap T x)) w) : norm (w-c)=norm u := by
    rw [←W] at Cl
    rw [Nu]
    exact radial_eq _ _ _ (edge_closure_on_carrier V (i,j) K a w A Z Cl)
  change ∃ l r : Pt, l≠r ∧ ∀ q, (SingularAt V q∧Closure (Component (Regular V) a) q) ↔ q=l∨q=r
  rw [W]
  exact gap_has_exactly_two_singular_closure_points V c u Un (Pe.symm ▸ S) T Tape H x X On

end A359009.CapEdgeCornerExact
