import CircularEdgeObstruction
import CapArrangementIso

namespace A359009.CapInsideComponentUnique
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier SupportGeometry
open CapConnected CapArrangement CapArrangementIso CapEdgeObstruction CapStar CapAlgebra CapIntervalConnected
open CapLocalContinuity CircularEdgeObstruction RadicalPower

abbrev Pt := ComplexPair Completion

theorem near_convex (ε : Completion) (p a b : Pt) (t : Completion)
    (T : Unit t) (A : Near ε p a) (B : Near ε p b) : Near ε p (affine t a b) := by
  have bounds (u v w : Completion) (X : Close ε (v-u)) (Y : Close ε (w-u)) :
      Close ε (((1-t)*v+t*w)-u) := by
    have T0 := T.1
    have T1 := T.2
    unfold Close at X Y ⊢
    by_cases Q : t=1
    · rw [Q]
      grind
    · have p := show 0<1-t by grind
      have A := mul_lt_mul_of_pos_left X.1 p
      have B := mul_lt_mul_of_pos_left X.2 p
      have C := mul_le_mul_of_nonneg_left (Std.le_of_lt Y.1) T0
      have D := mul_le_mul_of_nonneg_left (Std.le_of_lt Y.2) T0
      grind
  exact ⟨by
    change Close ε ((affine t a b).re-p.re)
    simp only [affine,re_add,real_mul]
    exact bounds p.re a.re b.re A.1 B.1,
    by
    change Close ε ((affine t a b).im-p.im)
    simp only [affine,im_add,real_mul]
    exact bounds p.im a.im b.im A.2 B.2⟩

theorem connected_union_at {A B : Pt→Prop} {p : Pt}
    (X : A p) (Y : B p) (C : Connected A) (D : Connected B) :
    Connected (fun x=>A x∨B x) := by
  intro U V Uo Vo Cover Disjoint a b Aa Bb Ua Vb
  have ua := restrict_open (fun _ X=>Or.inl X) Uo
  have ub := restrict_open (fun _ X=>Or.inr X) Uo
  have va := restrict_open (fun _ X=>Or.inl X) Vo
  have vb := restrict_open (fun _ X=>Or.inr X) Vo
  rcases Cover p (Or.inl X) with Up|Vp
  · rcases Bb with Bb|Bb
    · exact C U V ua va (fun _ Q=>Cover _ (Or.inl Q)) (fun _ Q=>Disjoint _ (Or.inl Q)) p b X Bb Up Vb
    · exact D U V ub vb (fun _ Q=>Cover _ (Or.inr Q)) (fun _ Q=>Disjoint _ (Or.inr Q)) p b Y Bb Up Vb
  · rcases Aa with Aa|Aa
    · exact C U V ua va (fun _ Q=>Cover _ (Or.inl Q)) (fun _ Q=>Disjoint _ (Or.inl Q)) a p Aa X Ua Vp
    · exact D U V ub vb (fun _ Q=>Cover _ (Or.inr Q)) (fun _ Q=>Disjoint _ (Or.inr Q)) a p Aa Y Ua Vp

theorem component_trans {S : Pt→Prop} {a b c : Pt}
    (A : Component S a b) (B : Component S b c) : Component S a c := by
  obtain ⟨U,E,F,SU,CU⟩ := A
  obtain ⟨V,G,H,SV,CV⟩ := B
  exact ⟨fun p=>U p∨V p,Or.inl E,Or.inr H,fun p Q=>Q.elim (SU p) (SV p),
    connected_union_at F G CU CV⟩

theorem equal_component {S : Pt→Prop} {a b : Pt} (A : Component S a b) :
    Component S a=Component S b := by
  obtain ⟨T,X,Y,F,C⟩ := A
  exact funext fun x=>propext
    ⟨fun Q=>component_trans ⟨T,Y,X,F,C⟩ Q,fun Q=>component_trans ⟨T,X,Y,F,C⟩ Q⟩

theorem same_inner_face_at_regular (P : Nat→Pt) (k : Label) (K : k∈labels)
    (p a b : Pt) (Reg : Regular P p) (Z : pw P k p=0)
    (A : Closure (Component (Away P) a) p) (B : Closure (Component (Away P) b) p)
    (Na : pw P k a<0) (Nb : pw P k b<0) :
    Component (Away P) a=Component (Away P) b := by
  have rest (l : Label) (L : l∈labels) : l=k∨pw P l p≠0 := by
    by_cases N : l=k
    · exact Or.inl N
    · exact Or.inr (existing_zero_only Reg K L Z N)
  let Safe := fun q : Pt=>∀ l∈labels,l=k∨pw P l q≠0
  have safe_open : OpenIn (fun _=>True) Safe := by
    apply all_open _ _ _ labels
    intro l q _ Q
    rcases Q with Q|Q
    · exact ⟨1,by grind,fun _ _ _=>Or.inl Q⟩
    · obtain ⟨e,E,H⟩ := nonzero_open (fun _=>True) P l q trivial Q
      exact ⟨e,E,fun z _ X=>Or.inr (H z trivial X)⟩
  obtain ⟨ε,E,G⟩ := safe_open p trivial rest
  obtain ⟨x,X,Nx⟩ := A ε E
  obtain ⟨y,Y,Ny⟩ := B ε E
  have neg (c d : Pt) (C : Component (Away P) c d) (H : pw P k c<0) : pw P k d<0 := by
    obtain ⟨T,X,Y,S,J⟩ := C
    exact negative_rigid T J (P k.1) (P k.2) c d
      (fun q Q=>(away_labels P q).mp (S q Q) k K) X Y H
  have N1 := neg a x X Na
  have N2 := neg b y Y Nb
  let L := fun q : Pt=>Near ε p q ∧ pw P k q<0
  have Lsub (q : Pt) (Q : L q) : Away P q := by
    apply (away_labels P q).mpr
    intro l L'
    rcases G q trivial Q.1 l L' with L''|L''
    · rw [L'']
      exact fun Z=>by have B := Q.2; change pw P k q<0 at B; rw [Z] at B; exact Std.lt_irrefl B
    · exact L''
  have LC : Star L x := by
    refine ⟨⟨Nx,N1⟩,?_⟩
    intro q Q t T
    have NQ := Q.2
    unfold pw at N1 NQ
    rw [power_identity] at N1 NQ
    refine ⟨near_convex _ _ _ _ _ T Nx Q.1,?_⟩
    change residual _ _ _<0
    rw [power_identity]
    by_cases t1 : t=1
    · rw [t1,affine_one]
      exact NQ
    · have N1' : norm (x-(P k.1+P k.2))<norm (P k.2-P k.1) := by grind
      have NQ' : norm (q-(P k.1+P k.2))≤norm (P k.2-P k.1) := by grind
      have H := small_segment (P k.1+P k.2) x q (norm (P k.2-P k.1)) t
        N1' NQ' T.1 (by have := T.2; grind)
      grind
  have Zxy : Component (Away P) x y := ⟨L,LC.1,⟨Ny,N2⟩,Lsub,star_connected L x LC⟩
  have Zyb : Component (Away P) y b := by
    obtain ⟨U,V,W,Sub,Conn⟩ := Y
    exact ⟨U,W,V,Sub,Conn⟩
  exact equal_component (component_trans X (component_trans Zxy Zyb))

theorem closure_inside_forces_inside (P : Nat→Pt) (k : Label) (K : k∈labels) (a q : Pt)
    (C : Closure (Component (Away P) a) q) (N : pw P k q<0) : pw P k a<0 := by
  obtain ⟨b,B,X⟩ := closure_negative C N
  obtain ⟨T,A,B',Sub,Conn⟩ := B
  exact negative_rigid T Conn (P k.1) (P k.2) b a
    (fun p Q=>(away_labels P p).mp (Sub p Q) k K) B' A X

theorem two_points_force_same_inside (P : Nat→Pt) (k : Label) (K : k∈labels)
    (p q a b : Pt) (R : Regular P p) (Z : pw P k p=0) (N : pw P k q<0)
    (Ap : Closure (Component (Away P) a) p) (Bp : Closure (Component (Away P) b) p)
    (Aq : Closure (Component (Away P) a) q) (Bq : Closure (Component (Away P) b) q) :
    Component (Away P) a=Component (Away P) b :=
  same_inner_face_at_regular P k K p a b R Z Ap Bp
    (closure_inside_forces_inside P k K a q Aq N) (closure_inside_forces_inside P k K b q Bq N)

end A359009.CapInsideComponentUnique
