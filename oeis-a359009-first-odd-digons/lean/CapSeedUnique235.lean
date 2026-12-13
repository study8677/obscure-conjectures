import CapSeedArcClosure
import CapAlternatingExclude

namespace A359009.CapSeedUnique235
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open CapConnected CapArrangement CapArcEdges CapArcGraph CapLocalContinuity CapCorners CapSquareRoot CapAlgebra
open CapRun CapAnchor235 CapNumerics235 CapGeometry235 CapFixed FixedPairReplay CanonicalRowReplay Vertices235
open CapSeedArcClosure CapInsideComponentUnique CapAlternatingExclude CircularEdgeObstruction ChordSeparation CapArrangementIso

abbrev Pt := ComplexPair Completion

def EdgeIn (P : Nat→Pt) (k : Label) (a x y : Pt) : Prop :=
  ∃ v : Pt,Regular P v∧pw P k v=0∧
    Closure (Component (Regular P) v) x∧Closure (Component (Regular P) v) y∧
      ∀ z,Component (Regular P) v z→Closure (Component (Away P) a) z

theorem double_unit (p : Pt) (U : norm p=1) : norm (p+p)=4 := by
  unfold norm OrderedCircle.normSq at *
  simp only [re_add,im_add]
  grind

theorem seed_unique_given_edge_corners {P : Nat→Pt}
    (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (U : ∀ i<235,norm (P i)=1)
    (D : ∀ i j : Nat,i<j→j<235→P i≠P j)
    (a x y : Pt) (NE : x≠y)
    (SX : pw P (0,2) x=0) (SY : pw P (0,2) y=0)
    (LX : pw P (18,140) x=0) (LY : pw P (18,140) y=0)
    (S : EdgeIn P (0,2) a x y) (L : EdgeIn P (18,140) a x y) :
    Component (Away P) a=OpenCap P := by
  obtain ⟨u,v,_,All,Su,Sv,Lu,Lv⟩ := seed_corners_in_arc_closures M
  let k : Label := (0,2)
  let l : Label := (18,140)
  have K : k∈labels := (label_iff 0 2).mpr (by decide)
  have J : l∈labels := (label_iff 18 140).mpr (by decide)
  have KD : k≠l := by decide
  have NX := nonregular_of_two K J KD SX LX
  have NY := nonregular_of_two K J KD SY LY
  have Xbig := closed_cap_outside_circumcircle M x (Std.le_of_eq SX) (Std.le_of_eq LX.symm)
  have Ybig := closed_cap_outside_circumcircle M y (Std.le_of_eq SY) (Std.le_of_eq LY.symm)
  obtain ⟨⟨p,Pp⟩,⟨q,Qq⟩,_,_⟩ := arcs_nonempty_connected M
  have SR := small_regular M p Pp
  have LR := large_regular M q Qq
  have FX : Closure (SmallArc P) x ∧ Closure (LargeArc P) x := by
    rcases (All x).mp ⟨SX,LX⟩ with E|E
    · rw [E]; exact ⟨Su,Lu⟩
    · rw [E]; exact ⟨Sv,Lv⟩
  have FY : Closure (SmallArc P) y ∧ Closure (LargeArc P) y := by
    rcases (All y).mp ⟨SY,LY⟩ with E|E
    · rw [E]; exact ⟨Su,Lu⟩
    · rw [E]; exact ⟨Sv,Lv⟩
  have outside_side (i : Nat) (I : i<235) (j : Label) (X : pw P j x=0) (Y : pw P j y=0)
      (V : pw P j (P i+P i)=0) : side x y (P i+P i)≠0 := by
    intro W
    have Vn := double_unit (P i) (U i I)
    rcases secant_at_most_two (P j.1+P j.2) x y (P i+P i) (norm (P j.2-P j.1))
      (radial_eq _ _ _ X) (radial_eq _ _ _ Y) (radial_eq _ _ _ V) NE W with Q|Q
    · rw [Q] at Vn; grind
    · rw [Q] at Vn; grind
  have small_cl (z : Pt) (Z : Closure (SmallArc P) z) :
      Closure (Component (Regular P) p) z := by
    intro e E
    obtain ⟨w,W,Nw⟩ := Z e E
    exact ⟨w,(small_edge M p w Pp).mpr W,Nw⟩
  have large_cl (z : Pt) (Z : Closure (LargeArc P) z) :
      Closure (Component (Regular P) q) z := by
    intro e E
    obtain ⟨w,W,Nw⟩ := Z e E
    exact ⟨w,(large_edge M q w Qq).mpr W,Nw⟩
  obtain ⟨sv,SRv,SZ,Csx,Csy,Cs⟩ := S
  obtain ⟨lv,LRv,LZ,Clx,Cly,Cl⟩ := L
  have DS : 0<norm (P k.2-P k.1) := by
    apply norm_pos_of_ne_zero
    intro E
    have E' : P 2-P 0=0 := E
    exact D 0 2 (by decide) (by decide) (by grind)
  have DL : 0<norm (P l.2-P l.1) := by
    apply norm_pos_of_ne_zero
    intro E
    have E' : P 140-P 18=0 := E
    exact D 18 140 (by decide) (by decide) (by grind)
  have wS : pw P k (P 0+P 0)=0 := doubled_left P 0 2
  have wL : pw P l (P 18+P 18)=0 := doubled_left P 18 140
  have wSN : ¬Regular P (P 0+P 0) := nonregular_of_two K
    ((label_iff 0 1).mpr (by decide)) (by decide) wS (doubled_left P 0 1)
  have wLN : ¬Regular P (P 18+P 18) := nonregular_of_two J
    ((label_iff 0 18).mpr (by decide)) (by decide) wL (doubled_right P 0 18)
  have SmallEq := at_most_one_sector P k K sv p x y (P 0+P 0) SRv SZ SR Pp.1
    NE SX SY NX NY DS wS wSN (outside_side 0 (by decide) k SX SY wS)
    Csx Csy (small_cl x FX.1) (small_cl y FY.1)
  have LargeEq := at_most_one_sector P l J lv q x y (P 18+P 18) LRv LZ LR Qq.1
    NE LX LY NX NY DL wL wLN (outside_side 18 (by decide) l LX LY wL)
    Clx Cly (large_cl x FX.2) (large_cl y FY.2)
  have Csp := Cs p (SmallEq.symm ▸ CapLiteral235.regular_self P p SR)
  have Clq := Cl q (LargeEq.symm ▸ CapLiteral235.regular_self P q LR)
  have Pcl : Closure (OpenCap P) p := ((regular_frontier M p).mpr (Or.inl Pp)).1.1
  have Qcl : Closure (OpenCap P) q := ((regular_frontier M q).mpr (Or.inr Qq)).1.1
  have Eq : Component (Away P) (anchor P)=OpenCap P := funext fun t=>propext (actual_component M t)
  rw [←Eq] at Pcl Qcl ⊢
  exact two_points_force_same_inside P k K p q a (anchor P) SR Pp.1 (large_other_negative P q Qq)
    Csp Pcl Clq Qcl

end A359009.CapSeedUnique235
