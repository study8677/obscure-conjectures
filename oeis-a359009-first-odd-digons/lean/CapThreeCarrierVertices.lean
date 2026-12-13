import CapEdgeCornerExact

namespace A359009.CapThreeCarrierVertices
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open CapConnected CapArrangement CapArrangementIso CapLabelPermutation CapPhaseIso CapAlternatingExclude
open CapSingularFinite CapRegularPolygonCore CapPolygonEdges235 RadicalPower AnchorIntersections ChordSeparation
open CircularEdgeObstruction CapEdgeInterval235

abbrev Pt := ComplexPair Completion

theorem three_singular_on_carrier {P : Int→Completion×Completion} (U : Ordered235 P)
    (i j : Nat) (K : (i,j)∈labels) :
    let V := PointList P
    ∃ p q r : Pt, p≠q ∧ p≠r ∧ q≠r ∧
      SingularAt V p ∧ SingularAt V q ∧ SingularAt V r ∧
      pw V (i,j) p=0 ∧ pw V (i,j) q=0 ∧ pw V (i,j) r=0 := by
  let V := PointList P
  have ⟨I,J⟩ := (label_iff i j).mp K
  have e : ∃ t : Nat,t<235∧t≠i∧t≠j := by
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
  exact ⟨p,q,r,pq,Rp,Rq,doubled_singular V i j K i (Or.inl rfl),doubled_singular V i j K j (Or.inr rfl),
    ⟨(i,j),K,sorted i t,sorted_valid _ _ (by omega) T Ti.symm,NE,Rk,Rt⟩,
    doubled_left V i j,doubled_right V i j,Rk⟩

theorem different_edges_same_corners_different_carriers {P : Int→Completion×Completion} (U : Ordered235 P)
    (i j : Nat) (K : (i,j)∈labels) (a b x y : Pt)
    (A : Regular (PointList P) a) (B : Regular (PointList P) b)
    (Za : pw (PointList P) (i,j) a=0) (Zb : pw (PointList P) (i,j) b=0) (NE : x≠y)
    (SX : SingularAt (PointList P) x) (SY : SingularAt (PointList P) y)
    (Ax : Closure (Component (Regular (PointList P)) a) x)
    (Ay : Closure (Component (Regular (PointList P)) a) y)
    (Bx : Closure (Component (Regular (PointList P)) b) x)
    (By : Closure (Component (Regular (PointList P)) b) y) :
    Component (Regular (PointList P)) a=Component (Regular (PointList P)) b := by
  let V := PointList P
  obtain ⟨p,q,r,pq,pr,qr,Sp,Sq,Sr,Zp,Zq,Zr⟩ := three_singular_on_carrier U i j K
  have H : ∃ w, SingularAt V w∧pw V (i,j) w=0∧w≠x∧w≠y := by
    by_cases X : p=x∨p=y
    · by_cases Y : q=x∨q=y
      · exact ⟨r,Sr,Zr,by rcases X with X|X <;> rcases Y with Y|Y <;> grind,
          by rcases X with X|X <;> rcases Y with Y|Y <;> grind⟩
      · exact ⟨q,Sq,Zq,fun E=>Y (Or.inl E),fun E=>Y (Or.inr E)⟩
    · exact ⟨p,Sp,Zp,fun E=>X (Or.inl E),fun E=>X (Or.inr E)⟩
  obtain ⟨w,Sw,Zw,wx,wy⟩ := H
  have ⟨I,J⟩ := (label_iff i j).mp K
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

end A359009.CapThreeCarrierVertices
