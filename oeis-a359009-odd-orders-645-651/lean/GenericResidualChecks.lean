import GenericWindowWitness
import GenericThirdPower
import OddGridIntegerLight1155

namespace GeneralOddShell
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder Recovery1155
local notation "R" => RatCompletion
attribute [local instance] Ring.intCast
set_option maxRecDepth 1000000
set_option maxHeartbeats 12000000

def orientA {n : Nat} (a b : Fin n) (r : Bool) := if r then b else a
def orientB {n : Nat} (a b : Fin n) (r : Bool) := if r then a else b

theorem orientation_relation {n : Nat} (a b : Fin n) (r : Bool) :
    (orientA a b r=a ∧ orientB a b r=b) ∨
    (orientA a b r=b ∧ orientB a b r=a) := by
  cases r
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

structure ResidualPair (n : Nat) where
  a : Fin n
  b : Fin n
  c : Fin n
  d : Fin n

structure GridRow (n : Nat) where
  pair : ResidualPair n
  revNeg : Bool
  revPos : Bool
  neg : Fin n
  pos : Fin n

def GridRow.negBox {n : Nat} (W : GridRow n) (S : Int) (T : Fin n→V) : I :=
  let L := W.pair
  oddGridPowerBox S (T (orientA L.a L.b W.revNeg)) (T (orientB L.a L.b W.revNeg))
    (T W.neg) (T L.c) (T L.d)

def GridRow.posBox {n : Nat} (W : GridRow n) (S : Int) (T : Fin n→V) : I :=
  let L := W.pair
  oddGridPowerBox S (T (orientA L.a L.b W.revPos)) (T (orientB L.a L.b W.revPos))
    (T W.pos) (T L.c) (T L.d)

def GridRow.ok {n : Nat} (W : GridRow n) (S : Int) (T : Fin n→V) : Bool :=
  decide (W.neg≠orientB W.pair.a W.pair.b W.revNeg ∧ W.pos≠orientB W.pair.a W.pair.b W.revPos ∧
    (W.negBox S T).hi<0 ∧ 0<(W.posBox S T).lo)

theorem grid_row_excludes_pair {n : Nat} (P : Polygon n)
    (S : Int) (hS : 0<S) (T : Fin n→V) (cover : ∀ i,Covers (T i) ((P.vert i).scalePow (S:R)))
    (W : GridRow n) (ok : W.ok S T=true) (ab : W.pair.a≠W.pair.b) (cd : W.pair.c≠W.pair.d)
    (ne : P.chord W.pair.a W.pair.b ab≠P.chord W.pair.c W.pair.d cd)
    (C : PairArcData P (P.chord W.pair.a W.pair.b ab) (P.chord W.pair.c W.pair.d cd)) :
    False := by
  obtain ⟨gn,hn,g,h⟩ := _root_.of_decide_eq_true ok
  exact P.grid_integer_row_excludes_boundary S hS T cover
    W.pair.a W.pair.b W.pair.c W.pair.d _ _ W.neg _ _ W.pos ab cd ne
    (orientation_relation _ _ _) gn (orientation_relation _ _ _) hn g h
    C.left.E C.left.connected C.left.on C.left.reg C.x C.y C.neq C.xA C.xB C.yA C.yB C.left.xcl C.left.ycl

structure ThirdRow (n : Nat) where
  pair : ResidualPair n
  x : Fin n
  y : Fin n

def ThirdRow.box {n : Nat} (W : ThirdRow n) (T : Fin n→V) : I :=
  let a := T W.pair.a
  let b := T W.pair.b
  let c := T W.pair.c
  let d := T W.pair.d
  let x := T W.x
  let y := T W.y
  ThirdBox1155 ((c.add d).sub (a.add b)) ((x.add y).sub (a.add b))
    (a.sub b).normSq (c.sub d).normSq (x.sub y).normSq

theorem generic_real_third_box {n : Nat} (P : Polygon n)
    (S : Int) (hS : 0<S) (T : Fin n→V) (CV : ∀ i,Covers (T i) ((P.vert i).scalePow (S:R)))
    (W : ThirdRow n) (ab : W.pair.a≠W.pair.b) (cd : W.pair.c≠W.pair.d) (xy : W.x≠W.y)
    (check : (W.box T).hi<0) :
    let A := P.chord W.pair.a W.pair.b ab
    let B := P.chord W.pair.c W.pair.d cd
    let C := P.chord W.x W.y xy
    ThirdValue1155 (B.center.sub A.center) (C.center.sub A.center) A.rsq B.rsq C.rsq<0 := by
  let a := P.vert W.pair.a
  let b := P.vert W.pair.b
  let c := P.vert W.pair.c
  let d := P.vert W.pair.d
  let x := P.vert W.x
  let y := P.vert W.y
  let h := (S:R)
  have hp : 0<h := pos_intCast_of_pos _ hS
  have h2 := mul_pos hp hp
  have h4 : 0<h*h*h*h := mul_pos (mul_pos h2 hp) hp
  have h8 := mul_pos h4 h4
  have Z := third_box_sound1155
    (V.sub_sound (V.add_sound (CV W.pair.c) (CV W.pair.d)) (V.add_sound (CV W.pair.a) (CV W.pair.b)))
    (V.sub_sound (V.add_sound (CV W.x) (CV W.y)) (V.add_sound (CV W.pair.a) (CV W.pair.b)))
    (V.normSq_sound (V.sub_sound (CV W.pair.a) (CV W.pair.b)))
    (V.normSq_sound (V.sub_sound (CV W.pair.c) (CV W.pair.d)))
    (V.normSq_sound (V.sub_sound (CV W.x) (CV W.y)))
  have va (v w : Point R) : (v.scalePow h).add (w.scalePow h)=(v.add w).scalePow h := by
    apply point_ext_rc <;> simp only [Point.add,Point.scalePow] <;> grind only
  have vs (v w : Point R) : (v.scalePow h).sub (w.scalePow h)=(v.sub w).scalePow h := by
    apply point_ext_rc <;> simp only [Point.sub,Point.scalePow] <;> grind only
  have vn (v : Point R) : (v.scalePow h).normSq=h*h*v.normSq := by
    simp only [Point.normSq,Point.scalePow];grind only
  change Contains (W.box T) (ThirdValue1155
    (((c.scalePow h).add (d.scalePow h)).sub ((a.scalePow h).add (b.scalePow h)))
    (((x.scalePow h).add (y.scalePow h)).sub ((a.scalePow h).add (b.scalePow h)))
    (((a.scalePow h).sub (b.scalePow h)).normSq)
    (((c.scalePow h).sub (d.scalePow h)).normSq)
    (((x.scalePow h).sub (y.scalePow h)).normSq)) at Z
  simp only [va,vs,vn,third_homogeneous1155] at Z
  let Q := ThirdValue1155 ((c.add d).sub (a.add b)) ((x.add y).sub (a.add b))
    (a.sub b).normSq (c.sub d).normSq (x.sub y).normSq
  change Q<0
  have B : (h*h*h*h)*(h*h*h*h)*Q≤((W.box T).hi:R) := Z.2
  have N : ((W.box T).hi:R)<0 := neg_intCast_of_neg _ check
  by_cases f : Q<0
  · exact f
  · have pos := mul_nonneg (show 0≤(h*h*h*h)*(h*h*h*h) by grind) (show 0≤Q by grind)
    grind only

theorem third_row_excludes_pair {n : Nat} (P : Polygon n)
    (S : Int) (hS : 0<S) (T : Fin n→V) (CV : ∀ i,Covers (T i) ((P.vert i).scalePow (S:R)))
    (W : ThirdRow n) (ab : W.pair.a≠W.pair.b) (cd : W.pair.c≠W.pair.d) (xy : W.x≠W.y)
    (check : (W.box T).hi<0)
    (ne : P.chord W.pair.a W.pair.b ab≠P.chord W.pair.c W.pair.d cd)
    (U : PairArcData P (P.chord W.pair.a W.pair.b ab) (P.chord W.pair.c W.pair.d cd)) :
    False := by
  let A := P.chord W.pair.a W.pair.b ab
  let B := P.chord W.pair.c W.pair.d cd
  let C := P.chord W.x W.y xy
  have spl := third_power_negative1155 A B C ne U.x U.y U.neq U.xA U.yA U.xB U.yB
    (generic_real_third_box P S hS T CV W ab cd xy check)
  have AC : A≠C := by
    intro eq
    have pn : A.power U.x=0 := U.xA
    rw [←eq,pn] at spl
    grind only
  have am : A∈P.carriers := (P.carriers_iff _).mpr ⟨_,_,_,rfl⟩
  have cm : C∈P.carriers := (P.carriers_iff _).mpr ⟨_,_,_,rfl⟩
  rcases spl with s|s
  · exact no_regular_connected_set_between_separated_endpoints _ _ A C am cm AC
      U.left.E U.left.connected U.left.on U.left.reg U.x U.y U.left.xcl U.left.ycl s.1 s.2
  · exact no_regular_connected_set_between_separated_endpoints _ _ A C am cm AC
      U.left.E U.left.connected U.left.on U.left.reg U.y U.x U.left.ycl U.left.xcl s.1 s.2

def ResidualPair.leftLabel {n : Nat} (W : ResidualPair n) : Nat×Nat :=
  sortedPair W.a.val W.b.val

def ResidualPair.rightLabel {n : Nat} (W : ResidualPair n) : Nat×Nat :=
  sortedPair W.c.val W.d.val

def ResidualPair.discBox {n : Nat} (W : ResidualPair n) (T : Fin n→V) : I :=
  oddGridDiscBox (T W.a) (T W.b) (T W.c) (T W.d)

theorem carrier_eq_ordered_label {n : Nat} {P : Polygon n} {A : Carrier} {i j : Fin n}
    (h : CarrierLabel P A (sortedPair i.val j.val)) :
    ∃ ij : i≠j,A=P.chord i j ij := by
  obtain ⟨a,b,ab,eq,H⟩ := h
  have lo := congrArg Prod.fst H
  have hi := congrArg Prod.snd H
  change min a.val b.val=min i.val j.val at lo
  change max a.val b.val=max i.val j.val at hi
  have cases1 : (a.val=i.val ∧ b.val=j.val) ∨ (a.val=j.val ∧ b.val=i.val) := by omega
  rcases cases1 with ⟨fa,fb⟩|⟨fa,fb⟩
  · have ea : a=i := Fin.ext fa
    have eb : b=j := Fin.ext fb
    subst i
    subst j
    exact ⟨ab,eq⟩
  · have ea : a=j := Fin.ext fa
    have eb : b=i := Fin.ext fb
    subst i
    subst j
    exact ⟨Ne.symm ab,eq.trans (diameterCarrier_symm _ _ _)⟩

theorem carrier_label_unique {n : Nat} {P : Polygon n} {A B : Carrier} {u : Nat×Nat}
    (ha : CarrierLabel P A u) (hb : CarrierLabel P B u) : A=B := by
  obtain ⟨a,b,ab,ea,rfl⟩ := ha
  obtain ⟨ab2,eb⟩ := carrier_eq_ordered_label hb
  exact ea.trans eb.symm

theorem relabel_arc_pair {n : Nat} {P : Polygon n} {A B : Carrier} (ne : A≠B)
    (C : PairArcData P A B) (W : ResidualPair n)
    (ha : CarrierLabel P A W.leftLabel) (hb : CarrierLabel P B W.rightLabel) :
    ∃ ab : W.a≠W.b, ∃ cd : W.c≠W.d,
      P.chord W.a W.b ab≠P.chord W.c W.d cd ∧
      Nonempty (PairArcData P (P.chord W.a W.b ab) (P.chord W.c W.d cd)) := by
  obtain ⟨ab,ea⟩ := carrier_eq_ordered_label ha
  obtain ⟨cd,eb⟩ := carrier_eq_ordered_label hb
  subst A
  subst B
  exact ⟨ab,cd,ne,⟨C⟩⟩

noncomputable def circleDisc (A B : Carrier) : R :=
  let D := (A.center.sub B.center).normSq
  4*(A.rsq*B.rsq)-(A.rsq+B.rsq-D)*(A.rsq+B.rsq-D)

theorem two_corners_disc_nonneg {n : Nat} {P : Polygon n}
    {A B : Carrier} (ne : A≠B) (C : PairArcData P A B) : 0≤circleDisc A B := by
  let w := B.center.sub A.center
  let p := C.x.sub A.center
  let q := C.y.sub A.center
  have centerNe : B.center≠A.center := by
    intro center
    apply ne
    refine Carrier.ext_fields center.symm ?_
    have x := C.xA
    have y := C.xB
    unfold Carrier.has Carrier.power circlePower at x y
    rw [center] at y
    grind only
  have D0 : w.normSq≠0 := by
    have h := norm_positive_of_nonzero_coord w (point_sub_ne_coord _ _ centerNe)
    grind only
  have pA : p.normSq=A.rsq := by have h := C.xA;change p.normSq-A.rsq=0 at h;grind only
  have qA : q.normSq=A.rsq := by have h := C.yA;change q.normSq-A.rsq=0 at h;grind only
  have undo (z : Point R) : (z.sub A.center).sub w=z.sub B.center := by
    apply point_ext_rc <;> simp only [w,Point.sub] <;> grind only
  have pB : (p.sub w).normSq=B.rsq := by
    dsimp [p]
    rw [undo]
    have h := C.xB
    unfold Carrier.has Carrier.power circlePower at h
    grind only
  have qB : (q.sub w).normSq=B.rsq := by
    dsimp [q]
    rw [undo]
    have h := C.yB
    unfold Carrier.has Carrier.power circlePower at h
    grind only
  have pq : p≠q := by
    intro eq
    apply C.neq
    have x := congrArg Point.x eq
    have y := congrArg Point.y eq
    dsimp [p,q] at x y
    simp only [Point.sub] at x y
    exact point_ext_rc _ _ (by grind only) (by grind only)
  have z := two_common_chord_identity1155 w p q A.rsq B.rsq D0 pq pA qA pB qB
  have nonneg := mul_nonneg (normSq_nonneg w) (normSq_nonneg (p.sub q))
  have wEq : (A.center.sub B.center).normSq=w.normSq := by
    simp only [w,Point.sub,Point.normSq]
    grind only
  unfold circleDisc
  rw [wEq]
  grind only

theorem disc_row_excludes_pair {n : Nat} (P : Polygon n)
    (S : Int) (T : Fin n→V) (CV : ∀ i,Covers (T i) ((P.vert i).scalePow (S:R)))
    (W : ResidualPair n) (ab : W.a≠W.b) (cd : W.c≠W.d)
    (ck : (W.discBox T).hi<0)
    (ne : P.chord W.a W.b ab≠P.chord W.c W.d cd)
    (U : PairArcData P (P.chord W.a W.b ab) (P.chord W.c W.d cd)) : False := by
  let a := P.vert W.a
  let b := P.vert W.b
  let c := P.vert W.c
  let d := P.vert W.d
  let h := (S:R)
  let A := P.chord W.a W.b ab
  let B := P.chord W.c W.d cd
  have Z := oddGridDiscBox_sound (CV W.a) (CV W.b) (CV W.c) (CV W.d)
  have va (v w : Point R) : (v.scalePow h).add (w.scalePow h)=(v.add w).scalePow h := by
    apply point_ext_rc <;> simp only [Point.add,Point.scalePow] <;> grind only
  have vs (v w : Point R) : (v.scalePow h).sub (w.scalePow h)=(v.sub w).scalePow h := by
    apply point_ext_rc <;> simp only [Point.sub,Point.scalePow] <;> grind only
  have vn (v : Point R) : (v.scalePow h).normSq=h*h*v.normSq := by
    simp only [Point.normSq,Point.scalePow];grind only
  change Contains (W.discBox T)
    (4*(((a.scalePow h).sub (b.scalePow h)).normSq*((c.scalePow h).sub (d.scalePow h)).normSq)-
      ((((a.scalePow h).sub (b.scalePow h)).normSq+((c.scalePow h).sub (d.scalePow h)).normSq-
        (((a.scalePow h).add (b.scalePow h)).sub ((c.scalePow h).add (d.scalePow h))).normSq)*
       (((a.scalePow h).sub (b.scalePow h)).normSq+((c.scalePow h).sub (d.scalePow h)).normSq-
        (((a.scalePow h).add (b.scalePow h)).sub ((c.scalePow h).add (d.scalePow h))).normSq))) at Z
  simp only [va,vs,vn] at Z
  change Contains (W.discBox T)
    (4*((h*h*A.rsq)*(h*h*B.rsq))-
      (h*h*A.rsq+h*h*B.rsq-h*h*(A.center.sub B.center).normSq)*
      (h*h*A.rsq+h*h*B.rsq-h*h*(A.center.sub B.center).normSq)) at Z
  have Eq : 4*((h*h*A.rsq)*(h*h*B.rsq))-
      (h*h*A.rsq+h*h*B.rsq-h*h*(A.center.sub B.center).normSq)*
      (h*h*A.rsq+h*h*B.rsq-h*h*(A.center.sub B.center).normSq) =
      (h*h)*(h*h)*circleDisc A B := by unfold circleDisc;grind only
  rw [Eq] at Z
  have top := Z.2
  have neg : ((W.discBox T).hi:R)<0 := neg_intCast_of_neg _ ck
  have g := zsq_nonneg h
  have nn := mul_nonneg (mul_nonneg g g) (two_corners_disc_nonneg ne U)
  grind only

#print axioms disc_row_excludes_pair
#print axioms grid_row_excludes_pair
#print axioms third_row_excludes_pair
end GeneralOddShell
