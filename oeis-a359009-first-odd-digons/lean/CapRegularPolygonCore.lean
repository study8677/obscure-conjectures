import UnitCircleEndpoints
import CapSingularFinite

namespace A359009.CapRegularPolygonCore
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open AlternatingPolygonPower CapSingularFinite CapAlternatingExclude CapArrangement CapPhaseIso
open RadicalPower SharedAnchorArcBlock AnchorIntersections

abbrev Pt := ComplexPair Completion

structure Ordered235 (P : Int→Completion×Completion) : Prop where
  zero : P 0=(1,0)
  add : ∀ i j,P (i+j)=cmul (P i) (P j)
  unit : ∀ i,normSq (P i).1 (P i).2=1
  halfturn : P 235=(-1,0)
  positive : ∀ i,0<i→i<235→0<(P i).2

theorem point_norm {P : Int→Completion×Completion} (U : Ordered235 P) (i : Nat) :
    norm (PointList P i)=1 := U.unit (2*(i:Int))

theorem point_ne {P : Int→Completion×Completion} (U : Ordered235 P)
    (i j : Nat) (I : i<j) (J : j<235) : PointList P i≠PointList P j := by
  intro E
  have Z : point P (j:Int)-point P (i:Int)=0 := by
    rw [←point_eq,←point_eq,E]
    grind
  rw [diff_factor P U.zero U.add U.unit] at Z
  rcases no_zero_divisors _ _ Z with Z|Z
  · have T : norm (ofPair (P ((j:Int)+i)))=1 := U.unit _
    rw [Z] at T
    change (0:Completion)*0+0*0=1 at T
    grind
  · have T := congrArg ComplexPair.im Z
    change 2*(P ((j:Int)-i)).2=0 at T
    have Q := mul_pos (show (0:Completion)<2 by grind) (U.positive ((j:Int)-i) (by omega) (by omega))
    grind

theorem points_inj {P : Int→Completion×Completion} (U : Ordered235 P)
    (i j : Nat) (I : i<235) (J : j<235) (E : PointList P i=PointList P j) : i=j := by
  by_cases Q : i=j
  · exact Q
  rcases Nat.lt_or_gt_of_ne Q with Q|Q
  · exact False.elim (point_ne U i j Q J E)
  · exact False.elim (point_ne U j i Q I E.symm)

theorem sum_factor (P : Int→Completion×Completion) (U : Ordered235 P) (i j : Int) :
    point P i+point P j=ofPair (P (i+j))*⟨2*(P (i-j)).1,0⟩ := by
  unfold point
  rw [show i+i=(i+j)+(i-j) by omega,show j+j=(i+j)+ -(i-j) by omega,U.add (i+j) (i-j),
    U.add (i+j) (-(i-j)),unit_phase_conj P U.zero U.add U.unit,ofPair_mul,ofPair_mul]
  have E : ofPair (P (i-j))+ofPair (cconj (P (i-j)))=(⟨2*(P (i-j)).1,0⟩:Pt) := by
    apply ComplexPair.ext
    · simp only [re_add]
      change (P (i-j)).1+(P (i-j)).1=2*(P (i-j)).1
      grind
    · simp only [im_add]
      change (P (i-j)).2+ -(P (i-j)).2=0
      grind
  rw [←E]
  grind

theorem no_antipodes {P : Int→Completion×Completion} (U : Ordered235 P) (i j : Nat)
    (I : i<j) (J : j<235) : PointList P i+PointList P j≠0 := by
  intro E
  have E' : PointList P j+PointList P i=0 := by grind
  rw [point_eq,point_eq,sum_factor P U] at E'
  rcases no_zero_divisors _ _ E' with E|E
  · have T : norm (ofPair (P ((j:Int)+i)))=1 := U.unit _
    rw [E] at T
    change (0:Completion)*0+0*0=1 at T
    grind
  · have T := congrArg ComplexPair.re E
    change 2*(P ((j:Int)-i)).1=0 at T
    have H := real_nonzero235 P U.add U.halfturn U.positive ((j:Int)-i) (by omega) (by omega)
    grind

theorem distinct_centers {P : Int→Completion×Completion} (U : Ordered235 P) :
    CenterDistinct (PointList P) := by
  intro k K l L NE E
  obtain ⟨i,j⟩ := k
  obtain ⟨b,c⟩ := l
  have ⟨I,J⟩ := (label_iff i j).mp K
  have ⟨B,C⟩ := (label_iff b c).mp L
  have T := UnitCircleEndpoints.unit_sum_rigid _ _ _ _ (point_norm U i) (point_norm U j)
    (point_norm U b) (point_norm U c) E (no_antipodes U i j I J)
  rcases T with ⟨X,Y⟩|⟨X,Y⟩
  · exact NE (Prod.ext (points_inj U b i (by omega) (by omega) X).symm
      (points_inj U c j (by omega) (by omega) Y).symm)
  · have C' := points_inj U b j (by omega) (by omega) X
    have B' := points_inj U c i (by omega) (by omega) Y
    omega

theorem polygon_singular_finite {P : Int→Completion×Completion} (U : Ordered235 P) :
    ∃ L : List Pt, ∀ p,p∈L↔SingularAt (PointList P) p :=
  finite_singular _ (distinct_centers U)

end A359009.CapRegularPolygonCore
