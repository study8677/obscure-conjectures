import OddPolygonCircularEdges
import OddPolygonAlternatingPower
import OddPolygonNoShared

namespace A359009.OddPolygonNoAlternating
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open AlternatingPolygonPower OddPolygonAlternatingPower OddPolygonCandidate OddPolygonArrangement OddPolygonCircularEdges
open OddPolygonNoShared (point_eq_any)
open SharedAnchorArcBlock ChordSeparation RadicalPower
open CapPairCandidate (opposite_of_neg_product)

abbrev Pt := ComplexPair Completion
local notation "pw" => Power

theorem nonregular_of_two {n : Nat} {V : Nat→Pt} {a b : Label} {x : Pt}
    (A : a∈labels n) (B : b∈labels n) (N : a≠b) (X : pw V a x=0) (Y : pw V b x=0) :
    ¬Regular n V x := fun R=>existing_zero_only R A B X (Ne.symm N) Y

theorem doubled_left (V : Nat→Pt) (i j : Nat) : pw V (i,j) (V i+V i)=0 := residual_left _ _
theorem doubled_right (V : Nat→Pt) (i j : Nat) : pw V (i,j) (V j+V j)=0 := by
  change residual (V i) (V j) _=0
  rw [residual_swap]
  exact residual_left _ _

theorem alternating_forbidden (n : Nat) (Odd : n%2=1) (P : Int→Completion×Completion) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j)) (U : ∀ i,normSq (P i).1 (P i).2=1)
    (H : P n=(-1,0)) (S : ∀ j : Int,0<j→j<n→0<(P j).2) (a b c d : Nat)
    (AB : a<b) (BC : b<c) (CD : c<d) (Dn : d<n) :
    ¬WitnessedTwoEdge n (Pts P) (b,d) (a,c) := by
  intro W
  obtain ⟨K',L',N,u,Reg,Uz,x,y,NE,X,Bx,Y,By,Cx,Cy⟩ := W
  have K := (label_iff n b d).mpr K'
  have L := (label_iff n a c).mpr L' 
  let V := Pts P
  let z := V b+V b
  let w := V d+V d
  have Z : pw V (b,d) z=0 := doubled_left V b d
  have W : pw V (b,d) w=0 := doubled_right V b d
  have Nz : ¬Regular n V z := nonregular_of_two K ((label_iff n b c).mpr (by omega))
    (by intro E; have := Prod.mk.inj E; omega) Z (doubled_left V b c)
  have Nw : ¬Regular n V w := nonregular_of_two K ((label_iff n c d).mpr (by omega))
    (by intro E; have := Prod.mk.inj E; omega) W (doubled_right V c d)
  have Np : V d-V b≠0 := by
    unfold V
    rw [point_eq_any,point_eq_any,diff_factor P O A U]
    intro J
    rcases no_zero_divisors _ _ J with J|J
    · have E := U ((d:Int)+b)
      change norm (ofPair (P ((d:Int)+b)))=1 at E
      rw [J] at E
      change (0:Completion)*0+0*0=1 at E
      grind
    · have E := congrArg ComplexPair.im J
      change 2*(P ((d:Int)-b)).2=0 at E
      have L := S ((d:Int)-b) (by omega) (by omega)
      have T := mul_pos (show (0:Completion)<2 by grind) L
      grind
  have Pos : 0<norm (V d-V b) := norm_pos_of_ne_zero _ Np
  have M : pw V (a,c) z*pw V (a,c) w<0 := by
    change residual (V a) (V c) (V b+V b)*residual (V a) (V c) (V d+V d)<0
    unfold V
    simp only [point_eq_any]
    exact alternating_outer_power n Odd P O A U H S a b c d (by omega) (by omega) (by omega) (by omega) (by omega)
  have ZW : z≠w := by
    intro E
    apply Np
    unfold z w at E
    have Hr := congrArg ComplexPair.re E
    have Hi := congrArg ComplexPair.im E
    simp only [re_add] at Hr
    simp only [im_add] at Hi
    apply ComplexPair.ext
    · change (V d).re-(V b).re=0
      grind
    · change (V d).im-(V b).im=0
      grind
  have T' : side z w x*side z w y<0 := separating_power_intersections
    (V b) (V d) (V a) (V c) x y z w X Y Z W Bx By NE ZW M
  have T : side x y z*side x y w<0 := chords_separate
    (V b+V d) z w x y (norm (V d-V b))
    (radial_eq _ _ _ Z) (radial_eq _ _ _ W) (radial_eq _ _ _ X) (radial_eq _ _ _ Y)
    ZW NE T' 
  exact two_side_vertices_forbid_edge V (b,d) K u x y z w Reg Uz NE X Y Z W
    (nonregular_of_two K L N X Bx) (nonregular_of_two K L N Y By) Nz Nw Pos T Cx Cy

end A359009.OddPolygonNoAlternating
