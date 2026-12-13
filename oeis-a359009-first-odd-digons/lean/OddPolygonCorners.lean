import OddPolygonEdgeGaps
import OddPolygonNoAlternating
import CapEdgeCornerExact

namespace A359009.OddPolygonCorners
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open CapConnected CapStereoIntervals CircularStereographic CircularArcConnected ChordSeparation
open OddPolygonCandidate OddPolygonArrangement OddPolygonCenterFinite OddPolygonEdgeGaps OddPolygonCircularEdges
open OddPolygonNoAlternating (doubled_left doubled_right)
open CapEdgeCornerExact (singular_param_closure_nearest bounded_gap_not_pole)
open CapEdgeInterval235 (SameGap)
open CapFiniteNeighbors (nearest_left nearest_right param_injective)
open CapLocalContinuity (mag mag_spec)
open CapLabelPermutation (sorted)
open RadicalPower SharedAnchorArcBlock AnchorIntersections

abbrev Pt := ComplexPair Completion
abbrev F := Completion
local notation "pw" => Power

theorem doubled_singular (n : Nat) (N3 : 3≤n) (V : Nat→Pt) (i j : Nat) (K : (i,j)∈labels n) (u : Nat)
    (U : u=i∨u=j) : SingularAt n V (V u+V u) := by
  have ⟨I,J⟩ := (label_iff n i j).mp K
  have e : ∃ t : Nat,t<n∧t≠i∧t≠j := by
    by_cases A : i=0
    · by_cases B : j=1
      · exact ⟨2,by omega,by omega,by omega⟩
      · exact ⟨1,by omega,by omega,by omega⟩
    · exact ⟨0,by omega,by omega,by omega⟩
  obtain ⟨t,T,Nt,Nj⟩ := e
  have N : u≠t := by rcases U with rfl|rfl <;> omega
  have uN : u<n := by rcases U with rfl|rfl <;> omega
  have Z : pw V (i,j) (V u+V u)=0 := by
    rcases U with E|E
    · rw [E]; exact doubled_left V i j
    · rw [E]; exact doubled_right V i j
  have Tak : (i,j)≠sorted u t := by
    intro E
    unfold sorted at E
    split at E <;> cases E <;> omega
  have Z' : pw V (sorted u t) (V u+V u)=0 := by
    rw [sorted_power]
    exact SharedAnchorArcBlock.residual_left _ _
  exact ⟨(i,j),K,sorted u t,((label_iff n _ _).mpr (sorted_valid u t uN T N)),Tak,Z,Z'⟩

theorem edge_closure_on_carrier {n : Nat} (V : Nat→Pt) (k : Label) (K : k∈labels n) (a v : Pt)
    (A : Regular n V a) (Z : pw V k a=0)
    (B : Closure (Component (Regular n V) a) v) : pw V k v=0 := by
  by_cases N : pw V k v=0
  · exact N
  · have Q : 0<pw V k v∨pw V k v<0 := by grind
    rcases Q with Q|Q
    · obtain ⟨x,X,S⟩ := CapEdgeObstruction.closure_positive B Q
      have T := OddPolygonArrangement.edge_zero_label a x A k K Z X
      unfold Power at T
      grind
    · obtain ⟨x,X,S⟩ := CapEdgeObstruction.closure_negative B Q
      have T := OddPolygonArrangement.edge_zero_label a x A k K Z X
      unfold Power at T
      grind

theorem gap_has_exactly_two_singular_closure_points
    (Sing : Pt→Prop) (c u : Pt) (N : 0<norm u)
    (Pole : Sing (c+u)) (T : List F)
    (Tape : ∀ t,t∈T↔Sing (point c u t)) (Has : ∃ v,v∈T) (x : F) (X : x∉T)
    (On : ∀ q, Closure (ParamArc c u (SameGap T x)) q→norm (q-c)=norm u) :
    ∃ l r, l≠r ∧ ∀ q, (Sing q∧Closure (ParamArc c u (SameGap T x)) q) ↔ q=l∨q=r := by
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
  have near (q : Pt) (S : Sing q) (C : Closure (ParamArc c u (SameGap T x)) q) (NE : q≠c+u) :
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

theorem polygon_edge_exact_singular_corners {n : Nat} {P : Int→Completion×Completion} (U : OrderedPhase n P)
    (i j : Nat) (K : (i,j)∈labels n) (a : Pt) (A : Regular n (Pts P) a)
    (Z : pw (Pts P) (i,j) a=0) :
    let V := Pts P
    ∃ l r : Pt, l≠r ∧ ∀ q, (SingularAt n V q∧Closure (Component (Regular n V) a) q) ↔ q=l∨q=r := by
  let V := Pts P
  let p := V i+V i
  let q := V j+V j
  let c := V i+V j
  let u := p-c
  have ⟨I,J⟩ := (label_iff n i j).mp K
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
  have S := doubled_singular n U.atLeastThree V i j K i (Or.inl rfl)
  have B := doubled_singular n U.atLeastThree V i j K j (Or.inr rfl)
  have Pe : c+u=p := by unfold u; grind
  have Nu : norm u=norm (V j-V i) := radial_eq _ _ _ P0
  have Un : 0<norm u := by rwa [Nu]
  obtain ⟨T,Tape⟩ := finite_singular_parameters n V (distinct_centers U) c u Un
  have H : ∃ v,v∈T := by
    have Qn : norm (q-c)=norm u := by rw [Nu]; exact radial_eq _ _ _ (doubled_right V i j)
    obtain ⟨v,Vv⟩ := all_except_pole c u q Un Qn (by rw [Pe]; exact pq.symm)
    exact ⟨v,(Tape v).mpr (Vv.symm ▸ B)⟩
  obtain ⟨x,X,W⟩ := edge_is_parameter_gap n V (i,j) K p a A Z S P0 R T Tape
  have On (w : Pt) (Cl : Closure (ParamArc c u (SameGap T x)) w) : norm (w-c)=norm u := by
    rw [←W] at Cl
    rw [Nu]
    exact radial_eq _ _ _ (edge_closure_on_carrier V (i,j) K a w A Z Cl)
  change ∃ l r : Pt, l≠r ∧ ∀ q, (SingularAt n V q∧Closure (Component (Regular n V) a) q) ↔ q=l∨q=r
  rw [W]
  exact gap_has_exactly_two_singular_closure_points (SingularAt n V) c u Un (Pe.symm ▸ S) T Tape H x X On

theorem three_singular_on_carrier {n : Nat} {P : Int→Completion×Completion} (U : OrderedPhase n P)
    (i j : Nat) (K : (i,j)∈labels n) :
    let V := Pts P
    ∃ p q r : Pt, p≠q ∧ p≠r ∧ q≠r ∧
      SingularAt n V p ∧ SingularAt n V q ∧ SingularAt n V r ∧
      pw V (i,j) p=0 ∧ pw V (i,j) q=0 ∧ pw V (i,j) r=0 := by
  let V := Pts P
  have N3 := U.atLeastThree
  have ⟨I,J⟩ := (label_iff n i j).mp K
  have e : ∃ t : Nat,t<n∧t≠i∧t≠j := by
    by_cases A : i=0
    · by_cases B : j=1
      · exact ⟨2,by omega,by omega,by omega⟩
      · exact ⟨1,by omega,by omega,by omega⟩
    · exact ⟨0,by omega,by omega,by omega⟩
  obtain ⟨t,T,Ti,Tj⟩ := e
  let p := V i+V i
  let q := V j+V j
  let r := twiceMeet (V i) (V j) (V t)
  have Bij : V i≠V j := point_ne U i j I J
  have Bit : V i≠V t := fun E=>Ti (points_inj U i t (by omega) T E).symm
  have Bjt : V j≠V t := fun E=>Tj (points_inj U j t J T E).symm
  have Ut (a : Nat) : norm (V a)=1 := point_norm U a
  have Rk : pw V (i,j) r=0 := twice_on_first _ _ _ (Ut i) (Ut t)
  have Rt : pw V (sorted i t) r=0 := by
    rw [sorted_power]
    exact twice_on_second _ _ _ (Ut i) (Ut j)
  have Rp : p≠r := (twiceMeet_ne_anchor _ _ _ (Ut i) Bij Bit).symm
  have Rq : q≠r := by
    intro E
    rw [←E,sorted_power] at Rt
    have No : V i+V t≠0 := by
      rcases Nat.lt_or_gt_of_ne Ti.symm with H|H
      · exact no_antipodes U i t H T
      · have X := no_antipodes U t i H (by omega)
        exact fun E=>X (by grind)
    have W := UnitCircleEndpoints.outer_vertex_on_diameter (V i) (V t) (V j) (Ut i) (Ut t) (Ut j) No Rt
    exact W.elim Bij.symm Bjt
  have pq : p≠q := by
    intro E
    apply Bij
    have Er := congrArg ComplexPair.re E
    have Ei := congrArg ComplexPair.im E
    unfold p q at Er Ei
    simp only [re_add] at Er
    simp only [im_add] at Ei
    apply ComplexPair.ext <;> grind
  have NE : (i,j)≠sorted i t := by
    intro E
    unfold sorted at E
    split at E <;> cases E <;> omega
  exact ⟨p,q,r,pq,Rp,Rq,doubled_singular n U.atLeastThree V i j K i (Or.inl rfl),doubled_singular n U.atLeastThree V i j K j (Or.inr rfl),
    ⟨(i,j),K,sorted i t,((label_iff n _ _).mpr (sorted_valid _ _ (by omega) T Ti.symm)),NE,Rk,Rt⟩,
    doubled_left V i j,doubled_right V i j,Rk⟩

theorem different_edges_same_corners_different_carriers {n : Nat} {P : Int→Completion×Completion} (U : OrderedPhase n P)
    (i j : Nat) (K : (i,j)∈labels n) (a b x y : Pt)
    (A : Regular n (Pts P) a) (B : Regular n (Pts P) b)
    (Za : pw (Pts P) (i,j) a=0) (Zb : pw (Pts P) (i,j) b=0) (NE : x≠y)
    (SX : SingularAt n (Pts P) x) (SY : SingularAt n (Pts P) y)
    (Ax : Closure (Component (Regular n (Pts P)) a) x)
    (Ay : Closure (Component (Regular n (Pts P)) a) y)
    (Bx : Closure (Component (Regular n (Pts P)) b) x)
    (By : Closure (Component (Regular n (Pts P)) b) y) :
    Component (Regular n (Pts P)) a=Component (Regular n (Pts P)) b := by
  let V := Pts P
  obtain ⟨p,q,r,pq,pr,qr,Sp,Sq,Sr,Zp,Zq,Zr⟩ := three_singular_on_carrier U i j K
  have H : ∃ w, SingularAt n V w∧pw V (i,j) w=0∧w≠x∧w≠y := by
    by_cases X : p=x∨p=y
    · by_cases Y : q=x∨q=y
      · exact ⟨r,Sr,Zr,by rcases X with X|X <;> rcases Y with Y|Y <;> grind,
          by rcases X with X|X <;> rcases Y with Y|Y <;> grind⟩
      · exact ⟨q,Sq,Zq,fun E=>Y (Or.inl E),fun E=>Y (Or.inr E)⟩
    · exact ⟨p,Sp,Zp,fun E=>X (Or.inl E),fun E=>X (Or.inr E)⟩
  obtain ⟨w,Sw,Zw,wx,wy⟩ := H
  have ⟨I,J⟩ := (label_iff n i j).mp K
  have D := norm_pos_of_ne_zero (V j-V i) (fun E=>point_ne U i j I J (by grind))
  have X := edge_closure_on_carrier V (i,j) K a x A Za Ax
  have Y := edge_closure_on_carrier V (i,j) K a y A Za Ay
  have W : side x y w≠0 := by
    intro E
    exact (secant_at_most_two _ _ _ _ _ (radial_eq _ _ _ X) (radial_eq _ _ _ Y)
      (radial_eq _ _ _ Zw) NE E).elim wx wy
  exact at_most_one_sector V (i,j) K a b x y w A Za B Zb NE X Y
    (fun H=>regular_cannot_be_singular H SX) (fun H=>regular_cannot_be_singular H SY)
    D Zw (fun H=>regular_cannot_be_singular H Sw) W Ax Ay Bx By

end A359009.OddPolygonCorners
