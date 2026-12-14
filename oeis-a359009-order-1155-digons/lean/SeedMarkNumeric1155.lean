import RootCutSound1155
import ThirdPoly1155
import N1155ChartSymmetry

namespace N1155
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder Recovery1155
local notation "R" => RatCompletion
attribute [local instance] Ring.intCast
set_option maxRecDepth 1000000
set_option maxHeartbeats 400000

noncomputable def seedBoundaryMark1155 (a : Point R) (j : Nat) : Point R :=
   chart a ((a.cpow j).scalePow 2)

def seedCoord1155 (large : Bool) (j : Nat) : Bool :=
  let a := highTable 0
  let b := highTable 22
  let c := highTable 214
  let d := highTable 1153
  let z := highTable j
  let A := a.add b
  let B := c.add d
  let v := B.sub A
  let D := v.normSq
  let U := (D.add (a.sub b).normSq).sub (c.sub d).normSq
  let twice := V.mk (iscale 2 z.x) (iscale 2 z.y)
  let w := twice.sub A
  let mid := if large then D else (⟨0,0⟩ : I)
  let X := iscale 2 ((Vdot1155 v w).sub mid)
  let Y := Vcross1155 v w
  let hi := (iscale 2 mid).sub U
  decide (0<Y.lo ∧ X.hi<hi.lo ∧ -hi.lo<X.lo)

theorem seed_coord_sound1155 (a : Point R)
    (H : Covers seedBox (a.scalePow (seedScale:R))) (large : Bool) (j : Nat) (jb : j≤1155)
    (ok : seedCoord1155 large j=true) :
    let v := seedBoundaryMark1155 a j
    let b := if large then (data a).d else 0
    0<v.y ∧ 2*(v.x-b)<2*(b-(data a).u) ∧ -(2*(b-(data a).u))<2*(v.x-b) := by
  let h := (seedScale:R)
  let h2 := h*h
  have h0 : 0<h := pos_intCast_of_pos _ (by decide)
  have h20 := mul_pos h0 h0
  let va := a.cpow 0
  let vb := a.cpow 22
  let vc := a.cpow 214
  let vd := a.cpow 1153
  let vz := a.cpow j
  let D := (data a).d
  let U := (data a).u
  let v := seedBoundaryMark1155 a j
  let b := if large then D else 0
  let W := (vz.scalePow 2).sub (centerA a)
  have vc1 (u v : Point R) : (u.scalePow h).add (v.scalePow h)=(u.add v).scalePow h := by
    apply point_ext_rc <;> simp only [Point.scalePow,Point.add] <;> grind only
  have vc2 (u v : Point R) : (u.scalePow h).sub (v.scalePow h)=(u.sub v).scalePow h := by
    apply point_ext_rc <;> simp only [Point.scalePow,Point.sub] <;> grind only
  have nv (u : Point R) : (u.scalePow h).normSq=h2*u.normSq := by dsimp [h2];simp only [Point.scalePow,Point.normSq];grind only
  have dv (u v : Point R) : (u.scalePow h).dot (v.scalePow h)=h2*u.dot v := by dsimp [h2];simp only [Point.scalePow,Point.dot];grind only
  have xv (u v : Point R) : (u.scalePow h).cross (v.scalePow h)=h2*u.cross v := by dsimp [h2];simp only [Point.scalePow,Point.cross];grind only
  let aB := highTable 0
  let bB := highTable 22
  let cB := highTable 214
  let dB := highTable 1153
  let zB := highTable j
  let AB := aB.add bB
  let VB := (cB.add dB).sub AB
  let DB := VB.normSq
  let UB := (DB.add (aB.sub bB).normSq).sub (cB.sub dB).normSq
  let WB := (V.mk (iscale 2 zB.x) (iscale 2 zB.y)).sub AB
  let bC := if large then DB else (⟨0,0⟩ : I)
  let XB := iscale 2 ((Vdot1155 VB WB).sub bC)
  let YB := Vcross1155 VB WB
  let HB := (iscale 2 bC).sub UB
  have N (t : Nat) (tb : t≤1155) := rootHighFromSeed a H t tb
  have ABc : Covers AB ((centerA a).scalePow h) := by
    have P := V.add_sound (N 0 (by decide)) (N 22 (by decide))
    rw [vc1] at P
    exact P
  have VBc : Covers VB ((frame a).scalePow h) := by
    have P := V.sub_sound (V.add_sound (N 214 (by decide)) (N 1153 (by decide))) ABc
    rw [vc1,vc2] at P
    exact P
  have WBc : Covers WB (W.scalePow h) := by
    have z := N j jb
    have p := scaled_box_two1155 h vz.x _ z.1
    have q := scaled_box_two1155 h vz.y _ z.2
    have m : Covers (V.mk (iscale 2 zB.x) (iscale 2 zB.y)) ((vz.scalePow 2).scalePow h) := ⟨p,q⟩
    have x := V.sub_sound m ABc
    rwa [vc2] at x
  have dc : Contains DB (h2*D) := by have c := V.normSq_sound VBc; rwa [nv] at c
  have uc : Contains UB (h2*(2*U)) := by
    have L := V.normSq_sound (V.sub_sound (N 0 (by decide)) (N 22 (by decide)))
    have K := V.normSq_sound (V.sub_sound (N 214 (by decide)) (N 1153 (by decide)))
    rw [vc2,nv] at L K
    have q := I.sub_sound (I.add_sound dc L) K
    change Contains UB (h2*D+h2*(data a).r-h2*(data a).Rbig) at q
    have eq : h2*D+h2*(data a).r-h2*(data a).Rbig=h2*(2*U) := by
      have T := cap_u_id (data a)
      change 2*U=D+(data a).r-(data a).Rbig at T
      grind only
    rwa [eq] at q
  have bz : Contains bC (h2*b) := by
    cases large
    · change Contains (⟨0,0⟩ : I) (h2*0)
      unfold Contains
      simp only [Ring.intCast_zero,Semiring.mul_zero];exact ⟨Std.le_refl _,Std.le_refl _⟩
    · exact dc
  have xc : Contains XB (h2*(2*(v.x-b))) := by
    have P := Vdot_sound1155 VBc WBc
    rw [dv] at P
    change Contains _ (h2*v.x) at P
    have Q := I.sub_sound P bz
    have q : h2*v.x-h2*b=h2*(v.x-b) := by grind only
    rw [q] at Q
    exact scaled_box_two1155 h2 _ _ Q
  have yc : Contains YB (h2*v.y) := by have P := Vcross_sound1155 VBc WBc;rwa [xv] at P
  have hc : Contains HB (h2*(2*(b-U))) := by
    have Q := I.sub_sound (scaled_box_two1155 h2 b _ bz) uc
    have q : h2*(2*b)-h2*(2*U)=h2*(2*(b-U)) := by grind only
    rwa [q] at Q
  obtain ⟨y1,x1,x2⟩ : 0<YB.lo ∧ XB.hi<HB.lo ∧ -HB.lo<XB.lo := _root_.of_decide_eq_true ok
  refine ⟨scaled_pos_cut1155 h2 _ h20 ?_,scaled_lt_cut1155 h2 _ _ h20
    (disjoint_boxes_order1155 _ _ _ _ xc hc x1),scaled_lt_cut1155 h2 _ _ h20 ?_⟩
  · have u := yc.1
    have p : 0<(YB.lo:R) := pos_intCast_of_pos _ y1
    grind only
  · have HN := I.neg_sound hc
    have e : -(h2*(2*(b-U)))=h2*(-(2*(b-U))) := by grind only
    rw [e] at HN
    exact disjoint_boxes_order1155 _ _ _ _ HN xc x2

theorem seed_mark_cuts1155 (a : Point R)
    (H : Covers seedBox (a.scalePow (seedScale:R))) (large : Bool) :
    let v := seedBoundaryMark1155 a (if large then 1153 else 0)
    let b := if large then (data a).d else 0
    0<v.y ∧ 2*(v.x-b)<2*(b-(data a).u) ∧ -(2*(b-(data a).u))<2*(v.x-b) := by
  cases large
  · exact seed_coord_sound1155 a H false 0 (by decide) (by decide +kernel)
  · exact seed_coord_sound1155 a H true 1153 (by decide) (by decide +kernel)

#print axioms seed_mark_cuts1155
end N1155
