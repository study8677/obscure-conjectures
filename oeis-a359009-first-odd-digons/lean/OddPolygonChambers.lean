import OddPolygonCenterFinite
import OddPolygonCircularEdges
import CapRegularBoundaryLocal

namespace A359009.OddPolygonChambers
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier SupportGeometry
open CapConnected (OpenIn Connected Component Closure Star star_connected affine_zero affine_one positive_rigid negative_rigid)
open CapArrangementIso (Boundary)
open CapLocalContinuity CapIntervalConnected RadicalPower ChordSeparation CapStar CapAlgebra
open OddPolygonCandidate OddPolygonArrangement OddPolygonCenterFinite
open OddPolygonCircularEdges (regular_self)
open CapArrangement (all_open nonzero_open)
open CapChambersOpen (box_reflexive)
open CapInsideComponentUnique (near_convex component_trans)
open CapRegularBoundaryLocal (approach_affine dot_beats_near outward_anchor outside_closure_open)
open CircularEdgeObstruction (connected_component component_sub restrict_open)

abbrev Pt := ComplexPair Completion
abbrev F := Completion
open UnlabelledChords (dot_symm)
local notation "pw" => Power
variable {n : Nat}

theorem away_open (P : Nat→Pt) : OpenIn (fun _=>True) (Away n P) := by
  have F := all_open (fun _=>True) (fun l=>fun q=>pw P l q≠0)
    (fun l=>nonzero_open (fun _=>True) P l) (labels n)
  intro p _ A
  obtain ⟨e,E,G⟩ := F p trivial A
  exact ⟨e,E,fun q _ Q=>G q trivial Q⟩

theorem near_away_component {P : Nat→Pt} {p : Pt} (A : Away n P p) :
    ∃ e : Completion,0<e∧∀ q,Near e p q→Component (Away n P) p q := by
  obtain ⟨e,E,F⟩ := away_open P p trivial A
  let B := fun q=>Near e p q
  have StarB : Star B p := ⟨box_reflexive e E p,fun q Q t T=>near_convex e p p q t T (box_reflexive e E p) Q⟩
  have Con := star_connected B p StarB
  exact ⟨e,E,fun q Q=>⟨B,StarB.1,Q,fun x X=>F x trivial X,Con⟩⟩

theorem component_open (P : Nat→Pt) (a : Pt) :
    OpenIn (fun _=>True) (Component (Away n P) a) := by
  intro p _ C
  have A := CircularEdgeObstruction.component_sub C
  obtain ⟨e,E,G⟩ := near_away_component A
  exact ⟨e,E,fun q _ N=>component_trans C (G q N)⟩

theorem component_complement_relative_open (P : Nat→Pt) (a : Pt) :
    OpenIn (Away n P) (fun p=>¬Component (Away n P) a p) := by
  intro p A H
  obtain ⟨e,E,G⟩ := near_away_component A
  refine ⟨e,E,fun q _ N C=>?_⟩
  have T := G q N
  obtain ⟨S,U,V,Sub,Con⟩ := T
  exact H (component_trans C ⟨S,V,U,Sub,Con⟩)

theorem boundary_of_component_on_arrangement (P : Nat→Pt) (a p : Pt)
    (B : Boundary (Component (Away n P) a) p) : ¬Away n P p := by
  intro A
  obtain ⟨e,E,F⟩ := component_complement_relative_open P a p A B.2
  obtain ⟨q,Q,N⟩ := B.1 e E
  exact F q (CircularEdgeObstruction.component_sub Q) N Q

theorem boundary_of_component_regular_or_singular (P : Nat→Pt) (a p : Pt)
    (B : Boundary (Component (Away n P) a) p) : Regular n P p∨SingularAt n P p :=
  regular_or_singular n P p (boundary_of_component_on_arrangement P a p B)

theorem carrier_safe_box (P : Nat→Pt) (k : Label) (K : k∈labels n)
    (p : Pt) (A : Regular n P p) (Z : pw P k p=0) :
    ∃ e : F,0<e∧∀ q,Near e p q→pw P k q≠0→Away n P q := by
  let Safe := fun q : Pt=>∀ l∈labels n,l=k∨pw P l q≠0
  have R : Safe p := by
    intro l L
    by_cases I : l=k
    · exact Or.inl I
    · exact Or.inr (existing_zero_only A K L Z I)
  have safe_open : OpenIn (fun _=>True) Safe := by
    apply all_open _ _ _ (labels n)
    intro l q _ Q
    rcases Q with Q|Q
    · exact ⟨1,by grind,fun _ _ _=>Or.inl Q⟩
    · obtain ⟨e,E,H⟩ := nonzero_open (fun _=>True) P l q trivial Q
      exact ⟨e,E,fun z _ X=>Or.inr (H z trivial X)⟩
  obtain ⟨e,E,G⟩ := safe_open p trivial R
  refine ⟨e,E,fun q N Q=>(fun l L=>?_ )⟩
  rcases G q trivial N l L with Y|Y
  · rwa [Y]
  · exact Y

theorem segment_component (P : Nat→Pt) (p q : Pt)
    (S : ∀ t : F,Unit t→Away n P (affine t p q)) : Component (Away n P) p q := by
  let W := fun w=>∃ t : F,Unit t∧w=affine t p q
  have p0 : W p := ⟨0,⟨by grind,by grind⟩,(CapConnected.affine_zero p q).symm⟩
  have q1 : W q := ⟨1,⟨by grind,by grind⟩,(CapConnected.affine_one p q).symm⟩
  have StarW : Star W p := by
    refine ⟨p0,?_⟩
    rintro _ ⟨v,V,rfl⟩ t T
    have N := mul_nonneg T.1 V.1
    have M : t*v≤1 := by
      have L := mul_le_mul_of_nonneg_right T.2 V.1
      have V2 := V.2
      grind
    refine ⟨t*v,⟨N,M⟩,?_⟩
    simp only [affine]
    apply ComplexPair.ext <;> simp only [re_add,im_add,real_mul] <;> grind
  refine ⟨W,p0,q1,?_ ,star_connected W p StarW⟩
  rintro _ ⟨t,T,rfl⟩
  exact S t T

theorem positive_in_component {P : Nat→Pt} {a b : Pt} (k : Label) (K : k∈labels n)
    (A : Component (Away n P) a b) (H : 0<pw P k a) : 0<pw P k b := by
  obtain ⟨T,U,V,Sub,Con⟩ := A
  exact positive_rigid _ Con _ _ _ _ (fun q Q=>(Sub q Q) _ K) U V H

theorem negative_in_component {P : Nat→Pt} {a b : Pt} (k : Label) (K : k∈labels n)
    (A : Component (Away n P) a b) (H : pw P k a<0) : pw P k b<0 := by
  obtain ⟨T,U,V,Sub,Con⟩ := A
  exact negative_rigid _ Con _ _ _ _ (fun q Q=>(Sub q Q) _ K) U V H

theorem closure_propagates_inside (P : Nat→Pt) (k : Label) (K : k∈labels n) (a p : Pt)
    (A : Regular n P p) (Z : pw P k p=0) (C : Closure (Component (Away n P) a) p)
    (H : pw P k a<0) : ∃ e : F,0<e∧∀ q, Near e p q→pw P k q=0→Closure (Component (Away n P) a) q := by
  obtain ⟨e,E,B⟩ := carrier_safe_box P k K p A Z
  obtain ⟨v,V,N⟩ := C e E
  have J := negative_in_component k K V H
  refine ⟨e,E,fun q Q R ε Eε=>?_⟩
  have W (t : F) (T0 : 0≤t) (T1 : t<1) : Away n P (affine t v q) := by
    have H1 := J
    have H2 := R
    unfold Power at H1 H2
    rw [power_identity] at H1 H2
    have L := small_segment (P k.1+P k.2) v q (norm (P k.2-P k.1)) t
      (by grind) (by grind) T0 T1
    apply B _ (near_convex e p v q t ⟨T0,by grind⟩ N Q)
    unfold Power
    rw [power_identity]
    grind
  obtain ⟨t,T0,T1,L⟩ := approach_affine v q ε Eε
  refine ⟨affine t v q,component_trans V (segment_component P v _ fun s S=>?_ ),L⟩
  have Eq : affine s v (affine t v q)=affine (s*t) v q := by
    simp only [affine]
    apply ComplexPair.ext <;> simp only [re_add,im_add,real_mul] <;> grind
  have N := mul_nonneg S.1 T0
  have P' := mul_le_mul_of_nonneg_right S.2 T0
  rw [Eq]
  exact W _ N (by grind)

theorem closure_propagates_outside (P : Nat→Pt) (k : Label) (K : k∈labels n) (a p : Pt)
    (A : Regular n P p) (Z : pw P k p=0) (C : Closure (Component (Away n P) a) p)
    (H : 0<pw P k a) (R : 0<norm (P k.2-P k.1)) :
    ∃ e : F,0<e∧∀ q, Near e p q→pw P k q=0→Closure (Component (Away n P) a) q := by
  classical
  obtain ⟨e,E,B⟩ := carrier_safe_box P k K p A Z
  let c := P k.1+P k.2
  let r := norm (P k.2-P k.1)
  have Pn : norm (p-c)=r := radial_eq _ _ _ Z
  obtain ⟨w,Nw,W,Wp⟩ := outward_anchor c p r e R Pn E
  obtain ⟨d,D,G⟩ := dot_beats_near c w p r Wp
  let δ := if d≤e then d else e
  have δ0 : 0<δ := by unfold δ; split <;> grind
  have δd : δ≤d := by unfold δ; split <;> grind
  have δe : δ≤e := by unfold δ; split <;> grind
  have Bg (z : Pt) (N : Near δ p z) : Near e p z ∧ r<dot (w-c) (z-c) := by
    have G' := G z ⟨close_mono δd N.1,close_mono δd N.2⟩
    rw [dot_symm] at G'
    exact ⟨⟨close_mono δe N.1,close_mono δe N.2⟩,G'⟩
  have seg (z : Pt) (Nz : Near e p z) (Z : r≤norm (z-c)) (Wz : r<dot (w-c) (z-c))
      (t : F) (T0 : 0≤t) (T1 : t<1) : Away n P (affine t w z) := by
    have J := outside_segment c w z r t W Z Wz T0 T1
    apply B _ (near_convex e p w z t ⟨T0,by grind⟩ Nw Nz)
    unfold Power
    rw [power_identity]
    change norm (affine t w z-c)-r≠0
    grind
  obtain ⟨v,V,Nv⟩ := C δ δ0
  have Vp := positive_in_component k K V H
  have Va := component_sub V
  have Vn : r<norm (v-c) := by
    change 0<residual _ _ v at Vp
    rw [power_identity] at Vp
    change 0<norm (v-c)-r at Vp
    grind
  have Vw : Component (Away n P) w v := by
    apply segment_component P w v
    intro t T
    by_cases E : t=1
    · simpa only [E,CapConnected.affine_one] using Va
    · exact seg v (Bg _ Nv).1 (Std.le_of_lt Vn) (Bg _ Nv).2 t T.1 (by have := T.2; grind)
  have Wa : Component (Away n P) a w := by
    obtain ⟨X,F,G,S,L⟩ := Vw
    exact component_trans V ⟨X,G,F,S,L⟩
  refine ⟨δ,δ0,fun q Q Z ε Eε=>?_⟩
  obtain ⟨t,T0,T1,L⟩ := approach_affine w q ε Eε
  have Qr : norm (q-c)=r := radial_eq _ _ _ Z
  refine ⟨affine t w q,component_trans Wa (segment_component P w _ fun j J=>?_ ),L⟩
  have Eq : affine j w (affine t w q)=affine (j*t) w q := by
    simp only [affine]
    apply ComplexPair.ext <;> simp only [re_add,im_add,real_mul] <;> grind
  have N := mul_nonneg J.1 T0
  have P' := mul_le_mul_of_nonneg_right J.2 T0
  rw [Eq]
  exact seg q (Bg _ Q).1 (Std.le_of_eq Qr.symm) (Bg _ Q).2 _ N (by grind)

theorem regular_edge_all_boundary (P : Nat→Pt) (k : Label) (K : k∈labels n) (a v : Pt)
    (V : Regular n P v) (Z : pw P k v=0) (B : Closure (Component (Away n P) a) v)
    (R : 0<norm (P k.2-P k.1)) :
    ∀ q,Component (Regular n P) v q→Boundary (Component (Away n P) a) q := by
  let Edge := Component (Regular n P) v
  let Face := Component (Away n P) a
  have Lopen : OpenIn Edge (Closure Face) := by
    intro p E Pp
    have Pv := component_sub E
    have Pz := edge_zero_label v p V k K Z E
    have Ae : Away n P a := by
      obtain ⟨z,A,_⟩ := Pp 1 (by grind)
      obtain ⟨T,X,Y,S,_⟩ := A
      exact S a X
    have Nz := Ae k K
    have Sign : pw P k a<0∨0<pw P k a := by grind
    have Q : ∃ ε : F,0<ε∧∀ q,Near ε p q→pw P k q=0→Closure Face q := by
      rcases Sign with H|H
      · exact closure_propagates_inside P k K a p Pv Pz Pp H
      · exact closure_propagates_outside P k K a p Pv Pz Pp H R
    obtain ⟨e,Ee,U⟩ := Q
    exact ⟨e,Ee,fun z Ez N=>U z N (edge_zero_label v z V k K Z Ez)⟩
  intro q Q
  have Qz := edge_zero_label v q V k K Z Q
  have Non : ¬Face q := fun F=>(component_sub F) k K Qz
  refine ⟨?_,Non⟩
  classical
  by_cases H : Closure Face q
  · exact H
  · exact False.elim ((connected_component (Regular n P) v) (Closure Face) (fun p=>¬Closure Face p)
      Lopen (restrict_open (fun _ _=>trivial) (outside_closure_open Face))
      (fun p _=>Classical.em _) (fun p _ A B=>B A) v q
      (regular_self P v V) Q B H)

theorem inside_near_in_face (P : Nat→Pt) (k : Label) (K : k∈labels n) (a p : Pt)
    (A : Regular n P p) (Z : pw P k p=0) (C : Closure (Component (Away n P) a) p)
    (H : pw P k a<0) :
    ∃ e : F,0<e∧∀ q, Near e p q→pw P k q<0→Component (Away n P) a q := by
  obtain ⟨e,E,B⟩ := carrier_safe_box P k K p A Z
  obtain ⟨v,V,N⟩ := C e E
  have J := negative_in_component k K V H
  refine ⟨e,E,fun q Q R=>component_trans V (segment_component P v q ?_)⟩
  intro t T
  apply B _ (near_convex e p v q t T N Q)
  unfold Power at J R ⊢
  by_cases t1 : t=1
  · rw [t1,CapConnected.affine_one]
    exact fun H=>by rw [H] at R; exact Std.lt_irrefl R
  · rw [power_identity] at J R ⊢
    have S := small_segment (P k.1+P k.2) v q (norm (P k.2-P k.1)) t
      (by grind) (by grind) T.1 (by have := T.2; grind)
    grind

theorem outside_near_in_face (P : Nat→Pt) (k : Label) (K : k∈labels n) (a p : Pt)
    (A : Regular n P p) (Z : pw P k p=0) (C : Closure (Component (Away n P) a) p)
    (H : 0<pw P k a) (R : 0<norm (P k.2-P k.1)) :
    ∃ e : F,0<e∧∀ q, Near e p q→0<pw P k q→Component (Away n P) a q := by
  classical
  obtain ⟨e,E,B⟩ := carrier_safe_box P k K p A Z
  let c := P k.1+P k.2
  let r := norm (P k.2-P k.1)
  have Pn : norm (p-c)=r := radial_eq _ _ _ Z
  obtain ⟨w,Nw,W,Wp⟩ := outward_anchor c p r e R Pn E
  obtain ⟨d,D,G⟩ := dot_beats_near c w p r Wp
  let δ := if d≤e then d else e
  have δ0 : 0<δ := by unfold δ; split <;> grind
  have δd : δ≤d := by unfold δ; split <;> grind
  have δe : δ≤e := by unfold δ; split <;> grind
  have move (z : Pt) (N : Near δ p z) (Q : 0<pw P k z) : Component (Away n P) w z := by
    have G' := G z ⟨close_mono δd N.1,close_mono δd N.2⟩
    rw [dot_symm] at G'
    have Ne : Near e p z := ⟨close_mono δe N.1,close_mono δe N.2⟩
    have Zr : r<norm (z-c) := by
      unfold Power at Q
      rw [power_identity] at Q
      change 0<norm (z-c)-r at Q
      grind
    apply segment_component P w z
    intro t T
    apply B _ (near_convex e p w z t T Nw Ne)
    by_cases t1 : t=1
    · rw [t1,CapConnected.affine_one]
      exact fun H=>by rw [H] at Q; exact Std.lt_irrefl Q
    · unfold Power
      rw [power_identity]
      change norm (affine t w z-c)-r≠0
      have H' := outside_segment c w z r t W (Std.le_of_lt Zr) G' T.1 (by have := T.2; grind)
      grind
  obtain ⟨v,V,Nv⟩ := C δ δ0
  have Vw := move v Nv (positive_in_component k K V H)
  have Wa : Component (Away n P) a w := by
    obtain ⟨X,F,G,S,L⟩ := Vw
    exact component_trans V ⟨X,G,F,S,L⟩
  exact ⟨δ,δ0,fun q Q H=>component_trans Wa (move q Q H)⟩

end A359009.OddPolygonChambers
