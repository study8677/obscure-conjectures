import CapChambersOpen
import CapRegularPolygonCore

namespace A359009.CapRegularBoundaryLocal
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier SupportGeometry UnlabelledChords
open Field.IsOrdered RadicalPower ChordSeparation CapConnected CapArrangement CapArrangementIso CapChambersOpen
open CapLocalContinuity CapIntervalConnected CapInsideComponentUnique CapStar CapAlgebra CircularEdgeObstruction CapEdgeObstruction

abbrev F := Completion
abbrev Pt := ComplexPair F

theorem dot_near_left (p v : Pt) (e : F) (E : 0<e) :
    ∃ d : F,0<d∧∀ q,Near d p q→Close e (dot q v-dot p v) := by
  let K := mag v.re+mag v.im+1
  have Hr := mag_spec v.re
  have Hi := mag_spec v.im
  have K0 : 0<K := by unfold K; grind
  obtain ⟨d,D,_,L⟩ := small_parameter e (K+K) E (by grind)
  refine ⟨d,D,?_⟩
  intro q Q
  have A := close_times D K0 Q.1 (show -K≤v.re∧v.re≤K by unfold K; grind)
  have B := close_times D K0 Q.2 (show -K≤v.im∧v.im≤K by unfold K; grind)
  have S := close_sum A B
  have Eq : dot q v-dot p v=(q.re-p.re)*v.re+(q.im-p.im)*v.im := by
    simp only [dot_formula]
    grind
  rw [Eq]
  exact close_mono (show d*K+d*K≤e by grind) S

theorem dot_beats_near (C q p : Pt) (r : F) (H : r<dot (p-C) (q-C)) :
    ∃ d : F,0<d∧∀ z,Near d p z→r<dot (z-C) (q-C) := by
  obtain ⟨d,D,G⟩ := dot_near_left (p-C) (q-C) (dot (p-C) (q-C)-r) (by grind)
  refine ⟨d,D,?_⟩
  intro z Z
  have C' : Near d (p-C) (z-C) := by
    unfold Near
    simp only [re_sub,im_sub]
    have Eq1 : z.re-C.re-(p.re-C.re)=z.re-p.re := by grind
    have Eq2 : z.im-C.im-(p.im-C.im)=z.im-p.im := by grind
    rw [Eq1,Eq2]
    exact Z
  have L := (G (z-C) C').1
  grind

theorem approach_affine (a b : Pt) (e : F) (E : 0<e) :
    ∃ t : F,0≤t∧t<1∧Near e b (affine t a b) := by
  classical
  obtain ⟨d,D,G⟩ := near_affine a b 1 e E
  let h : F := if d≤1 then d/2 else 1/2
  have h0 : 0<h := by unfold h; split <;> grind
  have h1 : h≤1 := by unfold h; split <;> grind
  have hd : h<d := by unfold h; split <;> grind
  refine ⟨1-h,by grind,by grind,?_⟩
  have C : Close d (1-h-1) := by unfold Close; grind
  have A := G (1-h) C
  rwa [CapConnected.affine_one] at A

theorem carrier_safe_box (P : Nat→Pt) (k : Label) (K : k∈labels)
    (p : Pt) (A : Regular P p) (Z : pw P k p=0) :
    ∃ e : F,0<e∧∀ q,Near e p q→pw P k q≠0→Away P q := by
  let Safe := fun q : Pt=>∀ l∈labels,l=k∨pw P l q≠0
  have R : Safe p := by
    intro l L
    by_cases I : l=k
    · exact Or.inl I
    · exact Or.inr (existing_zero_only A K L Z I)
  have safe_open : OpenIn (fun _=>True) Safe := by
    apply all_open _ _ _ labels
    intro l q _ Q
    rcases Q with Q|Q
    · exact ⟨1,by grind,fun _ _ _=>Or.inl Q⟩
    · obtain ⟨e,E,H⟩ := nonzero_open (fun _=>True) P l q trivial Q
      exact ⟨e,E,fun z _ X=>Or.inr (H z trivial X)⟩
  obtain ⟨e,E,G⟩ := safe_open p trivial R
  refine ⟨e,E,fun q N Q=>(away_labels P q).mpr (fun l L=>?_ )⟩
  rcases G q trivial N l L with Y|Y
  · rwa [Y]
  · exact Y

theorem segment_component (P : Nat→Pt) (p q : Pt)
    (S : ∀ t : F,Unit t→Away P (affine t p q)) : Component (Away P) p q := by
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

theorem positive_in_component {P : Nat→Pt} {a b : Pt} (k : Label) (K : k∈labels)
    (A : Component (Away P) a b) (H : 0<pw P k a) : 0<pw P k b := by
  obtain ⟨T,U,V,Sub,Con⟩ := A
  exact positive_rigid _ Con _ _ _ _ (fun q Q=>(away_labels P _).mp (Sub q Q) _ K) U V H

theorem negative_in_component {P : Nat→Pt} {a b : Pt} (k : Label) (K : k∈labels)
    (A : Component (Away P) a b) (H : pw P k a<0) : pw P k b<0 := by
  obtain ⟨T,U,V,Sub,Con⟩ := A
  exact negative_rigid _ Con _ _ _ _ (fun q Q=>(away_labels P _).mp (Sub q Q) _ K) U V H

theorem closure_propagates_inside (P : Nat→Pt) (k : Label) (K : k∈labels) (a p : Pt)
    (A : Regular P p) (Z : pw P k p=0) (C : Closure (Component (Away P) a) p)
    (H : pw P k a<0) : ∃ e : F,0<e∧∀ q, Near e p q→pw P k q=0→Closure (Component (Away P) a) q := by
  obtain ⟨e,E,B⟩ := carrier_safe_box P k K p A Z
  obtain ⟨v,V,N⟩ := C e E
  have J := negative_in_component k K V H
  refine ⟨e,E,fun q Q R ε Eε=>?_⟩
  have W (t : F) (T0 : 0≤t) (T1 : t<1) : Away P (affine t v q) := by
    have H1 := J
    have H2 := R
    unfold pw at H1 H2
    rw [power_identity] at H1 H2
    have L := small_segment (P k.1+P k.2) v q (norm (P k.2-P k.1)) t
      (by grind) (by grind) T0 T1
    apply B _ (near_convex e p v q t ⟨T0,by grind⟩ N Q)
    unfold pw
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

theorem outward_anchor (c p : Pt) (r e : F)
    (R : 0<r) (P : norm (p-c)=r) (E : 0<e) :
    ∃ q : Pt,Near e p q∧r<norm (q-c)∧r<dot (p-c) (q-c) := by
  obtain ⟨d,D,G⟩ := near_affine c p 1 e E
  let t := 1+d/2
  let q := affine t c p
  have NearQ : Near e p q := by
    have C : Close d (t-1) := by unfold Close t; grind
    have Q := G t C
    rwa [CapConnected.affine_one] at Q
  have Eq : q-c=real t*(p-c) := by
    unfold q affine
    apply ComplexPair.ext <;> simp only [re_add,im_add,re_sub,im_sub,real_mul] <;> grind
  have A : norm (q-c)=t*t*r := by
    rw [Eq,norm_prod,P]
    unfold norm OrderedCircle.normSq
    change (t*t+(0:F)*0)*r=t*t*r
    grind
  have B : dot (p-c) (q-c)=t*r := by
    rw [Eq, dot_formula]
    simp only [real_mul]
    have G' : norm (p-c)=(p-c).re*(p-c).re+(p-c).im*(p-c).im := rfl
    grind
  have L : 1<t := by unfold t; grind
  have T : t*r>r := by have := mul_lt_mul_of_pos_right L R; grind
  have U : t*(t*r)>t*r := by
    have := mul_lt_mul_of_pos_left T (show 0<t by grind)
    grind
  exact ⟨q,NearQ,by grind,by grind⟩

theorem closure_propagates_outside (P : Nat→Pt) (k : Label) (K : k∈labels) (a p : Pt)
    (A : Regular P p) (Z : pw P k p=0) (C : Closure (Component (Away P) a) p)
    (H : 0<pw P k a) (R : 0<norm (P k.2-P k.1)) :
    ∃ e : F,0<e∧∀ q, Near e p q→pw P k q=0→Closure (Component (Away P) a) q := by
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
      (t : F) (T0 : 0≤t) (T1 : t<1) : Away P (affine t w z) := by
    have J := outside_segment c w z r t W Z Wz T0 T1
    apply B _ (near_convex e p w z t ⟨T0,by grind⟩ Nw Nz)
    unfold pw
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
  have Vw : Component (Away P) w v := by
    apply segment_component P w v
    intro t T
    by_cases E : t=1
    · simpa only [E,CapConnected.affine_one] using Va
    · exact seg v (Bg _ Nv).1 (Std.le_of_lt Vn) (Bg _ Nv).2 t T.1 (by have := T.2; grind)
  have Wa : Component (Away P) a w := by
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

theorem near_chain {d e : F} {a b c : Pt} (X : Near d a b) (Y : Near e b c) :
    Near (d+e) a c := by
  refine ⟨?_,?_⟩
  · change Close (d+e) (c.re-a.re)
    rw [show c.re-a.re=(b.re-a.re)+(c.re-b.re) by grind]
    exact close_sum X.1 Y.1
  · change Close (d+e) (c.im-a.im)
    rw [show c.im-a.im=(b.im-a.im)+(c.im-b.im) by grind]
    exact close_sum X.2 Y.2

theorem outside_closure_open (S : Pt→Prop) : OpenIn (fun _=>True) (fun q=>¬Closure S q) := by
  classical
  intro q _ A
  have B : ∃ e : F, 0<e∧¬∃ r,S r∧Near e q r := by
    obtain ⟨e,E⟩ := Classical.not_forall.mp A
    have R : 0<e := Classical.not_not.mp (fun H=>E (fun Y=>False.elim (H Y)))
    exact ⟨e,R,fun T=>E (fun _=>T)⟩
  obtain ⟨e,E,B⟩ := B
  refine ⟨e/2,by grind,fun w _ N H=>?_⟩
  obtain ⟨r,R,D⟩ := H (e/2) (by grind)
  have G := near_chain N D
  have T : e/2+e/2=e := by grind
  exact B ⟨r,R,T ▸ G⟩

theorem regular_edge_all_boundary (P : Nat→Pt) (k : Label) (K : k∈labels) (a v : Pt)
    (V : Regular P v) (Z : pw P k v=0) (B : Closure (Component (Away P) a) v)
    (R : 0<norm (P k.2-P k.1)) :
    ∀ q,Component (Regular P) v q→Boundary (Component (Away P) a) q := by
  let Edge := Component (Regular P) v
  let Face := Component (Away P) a
  have Lopen : OpenIn Edge (Closure Face) := by
    intro p E Pp
    have Pv := component_sub E
    have Pz := edge_zero_label v p V k K Z E
    have Ae : Away P a := by
      obtain ⟨z,A,_⟩ := Pp 1 (by grind)
      obtain ⟨T,X,Y,S,_⟩ := A
      exact S a X
    have Nz := (away_labels P a).mp Ae k K
    have Sign : pw P k a<0∨0<pw P k a := by grind
    have Q : ∃ ε : F,0<ε∧∀ q,Near ε p q→pw P k q=0→Closure Face q := by
      rcases Sign with H|H
      · exact closure_propagates_inside P k K a p Pv Pz Pp H
      · exact closure_propagates_outside P k K a p Pv Pz Pp H R
    obtain ⟨e,Ee,U⟩ := Q
    exact ⟨e,Ee,fun z Ez N=>U z N (edge_zero_label v z V k K Z Ez)⟩
  intro q Q
  have Qz := edge_zero_label v q V k K Z Q
  have Non : ¬Face q := fun F=>(away_labels P q).mp (component_sub F) k K Qz
  refine ⟨?_,Non⟩
  classical
  by_cases H : Closure Face q
  · exact H
  · exact False.elim ((connected_component (Regular P) v) (Closure Face) (fun p=>¬Closure Face p)
      Lopen (restrict_open (fun _ _=>trivial) (outside_closure_open Face))
      (fun p _=>Classical.em _) (fun p _ A B=>B A) v q
      (CapLiteral235.regular_self P v V) Q B H)

theorem inside_near_in_face (P : Nat→Pt) (k : Label) (K : k∈labels) (a p : Pt)
    (A : Regular P p) (Z : pw P k p=0) (C : Closure (Component (Away P) a) p)
    (H : pw P k a<0) :
    ∃ e : F,0<e∧∀ q, Near e p q→pw P k q<0→Component (Away P) a q := by
  obtain ⟨e,E,B⟩ := carrier_safe_box P k K p A Z
  obtain ⟨v,V,N⟩ := C e E
  have J := negative_in_component k K V H
  refine ⟨e,E,fun q Q R=>component_trans V (segment_component P v q ?_)⟩
  intro t T
  apply B _ (near_convex e p v q t T N Q)
  unfold pw at J R ⊢
  by_cases t1 : t=1
  · rw [t1,CapConnected.affine_one]
    exact fun H=>by rw [H] at R; exact Std.lt_irrefl R
  · rw [power_identity] at J R ⊢
    have S := small_segment (P k.1+P k.2) v q (norm (P k.2-P k.1)) t
      (by grind) (by grind) T.1 (by have := T.2; grind)
    grind

theorem outside_near_in_face (P : Nat→Pt) (k : Label) (K : k∈labels) (a p : Pt)
    (A : Regular P p) (Z : pw P k p=0) (C : Closure (Component (Away P) a) p)
    (H : 0<pw P k a) (R : 0<norm (P k.2-P k.1)) :
    ∃ e : F,0<e∧∀ q, Near e p q→0<pw P k q→Component (Away P) a q := by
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
  have move (z : Pt) (N : Near δ p z) (Q : 0<pw P k z) : Component (Away P) w z := by
    have G' := G z ⟨close_mono δd N.1,close_mono δd N.2⟩
    rw [dot_symm] at G'
    have Ne : Near e p z := ⟨close_mono δe N.1,close_mono δe N.2⟩
    have Zr : r<norm (z-c) := by
      unfold pw at Q
      rw [power_identity] at Q
      change 0<norm (z-c)-r at Q
      grind
    apply segment_component P w z
    intro t T
    apply B _ (near_convex e p w z t T Nw Ne)
    by_cases t1 : t=1
    · rw [t1,CapConnected.affine_one]
      exact fun H=>by rw [H] at Q; exact Std.lt_irrefl Q
    · unfold pw
      rw [power_identity]
      change norm (affine t w z-c)-r≠0
      have H' := outside_segment c w z r t W (Std.le_of_lt Zr) G' T.1 (by have := T.2; grind)
      grind
  obtain ⟨v,V,Nv⟩ := C δ δ0
  have Vw := move v Nv (positive_in_component k K V H)
  have Wa : Component (Away P) a w := by
    obtain ⟨X,F,G,S,L⟩ := Vw
    exact component_trans V ⟨X,G,F,S,L⟩
  exact ⟨δ,δ0,fun q Q H=>component_trans Wa (move q Q H)⟩

end A359009.CapRegularBoundaryLocal
