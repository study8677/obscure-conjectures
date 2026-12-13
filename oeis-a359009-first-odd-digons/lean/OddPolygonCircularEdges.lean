import OddPolygonArrangement
import CircularEdgeObstruction

namespace A359009.OddPolygonCircularEdges
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open CapConnected CapAlgebra OddPolygonCandidate OddPolygonArrangement
open RadicalPower ChordSeparation CircularStereographic CircularArcConnected CircularArcNoHoles
open CircularEdgeObstruction (connected_component component_sub pair_opposite)

abbrev Pt := ComplexPair Completion
local notation "pw" => Power

theorem regular_self {n : Nat} (P : Nat→Pt) (a : Pt) (A : Regular n P a) :
    Component (Regular n P) a a := by
  refine ⟨fun p=>p=a,rfl,rfl,fun p H=>H.symm ▸ A,?_⟩
  intro U V Uo Vo cov dj x y X Y XU YV
  subst x
  subst y
  exact dj a rfl XU YV

/-- If either side arc of a circle between two crossing vertices has
an additional nonregular point, one regular edge cannot span that side.
When both sides do, no edge on the selected carrier can have both
vertices as endpoints. -/
theorem two_side_vertices_forbid_edge
    {n : Nat} (P : Nat→Pt) (k : Label) (K : k∈labels n) (a x y z w : Pt)
    (A : Regular n P a) (A0 : pw P k a=0) (NE : x≠y)
    (X : pw P k x=0) (Y : pw P k y=0) (Z : pw P k z=0) (W : pw P k w=0)
    (NX : ¬Regular n P x) (NY : ¬Regular n P y) (NZ : ¬Regular n P z) (NW : ¬Regular n P w)
    (R : 0<norm (P k.2-P k.1))
    (O : side x y z*side x y w<0)
    (Cx : Closure (Component (Regular n P) a) x)
    (Cy : Closure (Component (Regular n P) a) y) : False := by
  let T := Component (Regular n P) a
  let c := P k.1+P k.2
  let u := x-c
  have pole : c+u=x := by unfold u; grind
  let ρ := norm (P k.2-P k.1)
  have on (p : Pt) (E : pw P k p=0) : norm (p-c)=ρ := by
    unfold Power at E
    rw [power_identity] at E
    unfold c ρ
    grind
  have Xn := on x X
  have Yn := on y Y
  have N : 0<norm u := by unfold u; rw [Xn]; exact R
  have neq : y≠c+u := by rw [pole]; exact NE.symm
  obtain ⟨t,Yt⟩ := all_except_pole c u y N (Yn.trans Xn.symm) neq
  have Cn := connected_component (Regular n P) a
  have Sub (p : Pt) (Pp : T p) : Regular n P p := component_sub Pp
  have cir (p : Pt) (Pp : T p) : norm (p-c)=ρ := on p (edge_zero_label a p A k K A0 Pp)
  have sideNZ (p : Pt) (Pp : T p) : side x y p≠0 := by
    intro H
    rcases secant_at_most_two c x y p ρ Xn Yn (cir p Pp) NE H with E|E
    · exact NX (E ▸ Sub p Pp)
    · exact NY (E ▸ Sub p Pp)
  have As : T a := regular_self P a A
  by_cases H : 0<side x y a
  · have sub (p : Pt) (Q : T p) : Sector c u t true p := by
      refine ⟨(cir p Q).trans Xn.symm,?_⟩
      change 0<side (c+u) (point c u t) p
      rw [pole,Yt]
      exact side_sign_rigid_pos T Cn x y a p sideNZ As Q H
    have all : ∀ p : Pt,Sector c u t true p→T p :=
      sector_no_holes T c u t true N Cn sub (by rwa [pole]) (by rwa [Yt])
    rcases pair_opposite _ _ O with ⟨L,M⟩|⟨L,M⟩
    · apply NW (Sub w (all w ⟨(on w W).trans Xn.symm,?_⟩))
      change 0<side (c+u) (point c u t) w
      rwa [pole,Yt]
    · apply NZ (Sub z (all z ⟨(on z Z).trans Xn.symm,?_⟩))
      change 0<side (c+u) (point c u t) z
      rwa [pole,Yt]
  · have H' : side x y a<0 := by have := sideNZ a As; grind
    have sub (p : Pt) (Q : T p) : Sector c u t false p := by
      refine ⟨(cir p Q).trans Xn.symm,?_⟩
      change side (c+u) (point c u t) p<0
      rw [pole,Yt]
      exact side_sign_rigid_neg T Cn x y a p sideNZ As Q H'
    have all : ∀ p : Pt,Sector c u t false p→T p :=
      sector_no_holes T c u t false N Cn sub (by rwa [pole]) (by rwa [Yt])
    rcases pair_opposite _ _ O with ⟨L,M⟩|⟨L,M⟩
    · apply NZ (Sub z (all z ⟨(on z Z).trans Xn.symm,?_⟩))
      change side (c+u) (point c u t) z<0
      rwa [pole,Yt]
    · apply NW (Sub w (all w ⟨(on w W).trans Xn.symm,?_⟩))
      change side (c+u) (point c u t) w<0
      rwa [pole,Yt]


def UpperEdge (c x y : Pt) (ρ : Completion) (p : Pt) : Prop :=
    norm (p-c)=ρ∧0<side x y p

def LowerEdge (c x y : Pt) (ρ : Completion) (p : Pt) : Prop :=
    norm (p-c)=ρ∧side x y p<0

theorem edge_is_one_of_sectors {n : Nat} (P : Nat→Pt) (k : Label) (K : k∈labels n) (a x y : Pt)
    (A : Regular n P a) (A0 : pw P k a=0) (NE : x≠y)
    (X : pw P k x=0) (Y : pw P k y=0) (NX : ¬Regular n P x) (NY : ¬Regular n P y)
    (R : 0<norm (P k.2-P k.1))
    (Cx : Closure (Component (Regular n P) a) x)
    (Cy : Closure (Component (Regular n P) a) y) :
    let c := P k.1+P k.2
    let ρ := norm (P k.2-P k.1)
    Component (Regular n P) a=UpperEdge c x y ρ ∨
      Component (Regular n P) a=LowerEdge c x y ρ := by
  let T := Component (Regular n P) a
  let c := P k.1+P k.2
  let u := x-c
  have pole : c+u=x := by unfold u; grind
  let ρ := norm (P k.2-P k.1)
  have on (p : Pt) (E : pw P k p=0) : norm (p-c)=ρ := by
    unfold Power at E
    rw [power_identity] at E
    unfold c ρ
    grind
  have Xn := on x X
  have Yn := on y Y
  have N : 0<norm u := by unfold u; rw [Xn]; exact R
  have neq : y≠c+u := by rw [pole]; exact NE.symm
  obtain ⟨t,Yt⟩ := all_except_pole c u y N (Yn.trans Xn.symm) neq
  have Cn := connected_component (Regular n P) a
  have cir (p : Pt) (Pp : T p) : norm (p-c)=ρ := on p (edge_zero_label a p A k K A0 Pp)
  have sideNZ (p : Pt) (Pp : T p) : side x y p≠0 := by
    intro H
    rcases secant_at_most_two c x y p ρ Xn Yn (cir p Pp) NE H with E|E
    · exact NX (E ▸ component_sub Pp)
    · exact NY (E ▸ component_sub Pp)
  have As : T a := regular_self P a A
  have Ueq (p : Pt) : Sector c u t true p↔UpperEdge c x y ρ p := by
    unfold Sector UpperEdge
    rw [pole,Yt]
    change (norm (p-c)=norm u∧0<side x y p)↔(norm (p-c)=ρ∧0<side x y p)
    rw [show norm u=ρ from Xn]
  have Leq (p : Pt) : Sector c u t false p↔LowerEdge c x y ρ p := by
    unfold Sector LowerEdge
    rw [pole,Yt]
    change (norm (p-c)=norm u∧side x y p<0)↔(norm (p-c)=ρ∧side x y p<0)
    rw [show norm u=ρ from Xn]
  by_cases H : 0<side x y a
  · have sub (p : Pt) (Q : T p) : Sector c u t true p := (Ueq p).mpr
      ⟨cir p Q,side_sign_rigid_pos T Cn x y a p sideNZ As Q H⟩
    have all := sector_no_holes T c u t true N Cn sub (by rwa [pole]) (by rwa [Yt])
    exact Or.inl (funext fun p=>propext ⟨fun Q=>(Ueq p).mp (sub p Q),fun Q=>all p ((Ueq p).mpr Q)⟩)
  · have H' : side x y a<0 := by have := sideNZ a As; grind
    have sub (p : Pt) (Q : T p) : Sector c u t false p := (Leq p).mpr
      ⟨cir p Q,side_sign_rigid_neg T Cn x y a p sideNZ As Q H'⟩
    have all := sector_no_holes T c u t false N Cn sub (by rwa [pole]) (by rwa [Yt])
    exact Or.inr (funext fun p=>propext ⟨fun Q=>(Leq p).mp (sub p Q),fun Q=>all p ((Leq p).mpr Q)⟩)

theorem at_most_one_sector {n : Nat} (P : Nat→Pt) (k : Label) (K : k∈labels n) (a b x y z : Pt)
    (A : Regular n P a) (A0 : pw P k a=0) (B : Regular n P b) (B0 : pw P k b=0)
    (NE : x≠y) (X : pw P k x=0) (Y : pw P k y=0)
    (NX : ¬Regular n P x) (NY : ¬Regular n P y) (R : 0<norm (P k.2-P k.1))
    (Z : pw P k z=0) (NZ : ¬Regular n P z) (Sz : side x y z≠0)
    (Cax : Closure (Component (Regular n P) a) x)
    (Cay : Closure (Component (Regular n P) a) y)
    (Cbx : Closure (Component (Regular n P) b) x)
    (Cby : Closure (Component (Regular n P) b) y) :
    Component (Regular n P) a=Component (Regular n P) b := by
  have Ha := edge_is_one_of_sectors P k K a x y A A0 NE X Y NX NY R Cax Cay
  have Hb := edge_is_one_of_sectors P k K b x y B B0 NE X Y NX NY R Cbx Cby
  dsimp only at Ha Hb
  have T : norm (z-(P k.1+P k.2))=norm (P k.2-P k.1) := by
    unfold Power at Z
    rw [power_identity] at Z
    grind
  have one (w : Pt) (E : Component (Regular n P) w=UpperEdge (P k.1+P k.2) x y (norm (P k.2-P k.1))) :
      ¬0<side x y z := by
    intro V
    have Q : UpperEdge (P k.1+P k.2) x y (norm (P k.2-P k.1)) z := ⟨T,V⟩
    exact NZ (component_sub (E.symm ▸ Q))
  have two (w : Pt) (E : Component (Regular n P) w=LowerEdge (P k.1+P k.2) x y (norm (P k.2-P k.1))) :
      ¬side x y z<0 := by
    intro V
    have Q : LowerEdge (P k.1+P k.2) x y (norm (P k.2-P k.1)) z := ⟨T,V⟩
    exact NZ (component_sub (E.symm ▸ Q))
  rcases Ha with P1|P1 <;> rcases Hb with P2|P2
  · exact P1.trans P2.symm
  · exact False.elim (by have := one a P1; have := two b P2; grind)
  · exact False.elim (by have := two a P1; have := one b P2; grind)
  · exact P1.trans P2.symm

end A359009.OddPolygonCircularEdges
