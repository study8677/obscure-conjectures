import CapEdgeEndpoints235

namespace A359009.CapPolygonEdges235
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open CapConnected CapArrangement CapArrangementIso CapLabelPermutation CapPhaseIso CapAlternatingExclude
open CapSingularFinite CapRegularPolygonCore CapEdgeEndpoints235 RadicalPower

abbrev Pt := ComplexPair Completion

theorem doubled_singular (V : Nat→Pt) (i j : Nat) (K : (i,j)∈labels) (u : Nat)
    (U : u=i∨u=j) : SingularAt V (V u+V u) := by
  have ⟨I,J⟩ := (label_iff i j).mp K
  have e : ∃ t : Nat,t<235∧t≠i∧t≠j := by
    by_cases A : i=0
    · by_cases B : j=1
      · exact ⟨2,by omega,by omega,by omega⟩
      · exact ⟨1,by omega,by omega,by omega⟩
    · exact ⟨0,by omega,by omega,by omega⟩
  obtain ⟨t,T,Nt,Nj⟩ := e
  have N : u≠t := by rcases U with rfl|rfl <;> omega
  have uN : u<235 := by rcases U with rfl|rfl <;> omega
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
  exact ⟨(i,j),K,sorted u t,sorted_valid u t uN T N,Tak,Z,Z'⟩

theorem edge_closure_on_carrier (V : Nat→Pt) (k : Label) (K : k∈labels) (a v : Pt)
    (A : Regular V a) (Z : pw V k a=0)
    (B : Closure (Component (Regular V) a) v) : pw V k v=0 := by
  by_cases N : pw V k v=0
  · exact N
  · have Q : 0<pw V k v∨pw V k v<0 := by grind
    rcases Q with Q|Q
    · obtain ⟨x,X,S⟩ := CapEdgeObstruction.closure_positive B Q
      have T := CapEdgeObstruction.edge_zero_label a x A k K Z X
      unfold pw at T
      grind
    · obtain ⟨x,X,S⟩ := CapEdgeObstruction.closure_negative B Q
      have T := CapEdgeObstruction.edge_zero_label a x A k K Z X
      unfold pw at T
      grind

theorem polygon_edge_has_two_corners {P : Int→Completion×Completion} (U : Ordered235 P)
    (i j : Nat) (K : (i,j)∈labels) (a : Pt)
    (A : Regular (PointList P) a) (Z : pw (PointList P) (i,j) a=0) :
    let V := PointList P
    ∃ l r : Pt, l≠r ∧ SingularAt V l ∧ SingularAt V r ∧
      pw V (i,j) l=0 ∧ pw V (i,j) r=0 ∧
      Closure (Component (Regular V) a) l ∧ Closure (Component (Regular V) a) r := by
  let V := PointList P
  let p := V i+V i
  let q := V j+V j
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
    apply ComplexPair.ext
    · grind
    · grind
  have R : 0<norm (V j-V i) := norm_pos_of_ne_zero _ (fun E=>N (by grind))
  obtain ⟨l,r,D,L,R',X,Y⟩ := edge_has_singular_corners V (distinct_centers U) (i,j) K a p q A Z
    (doubled_singular V i j K i (Or.inl rfl)) (doubled_left V i j)
    (doubled_singular V i j K j (Or.inr rfl)) (doubled_right V i j) pq R
  exact ⟨l,r,D,L,R',edge_closure_on_carrier V (i,j) K a l A Z X,
    edge_closure_on_carrier V (i,j) K a r A Z Y,X,Y⟩

end A359009.CapPolygonEdges235
