import QuickRootCut
import QuarterGapShortChord
import GenericIntervalCut
import QuickIntervals

namespace GeneralOddShell.QuarterGapPilot
open GeneralOddShell.FastIntervalPilot
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder Recovery1155
local notation "R" => RatCompletion
attribute [local instance] Ring.intCast
set_option maxRecDepth 1000000
set_option maxHeartbeats 12000000

def quarterCap (n d : Nat) : Nat := if d=(n+1)/4 then 3 else 2

def quarterRootCutOK (n : Nat) (S : Int) (boxAt : Nat→V) (d e : Nat) (u : Cut) : Bool :=
  let t := shellSlots n d e
  let p := quickScale 2 (boxAt d).x
  let q := quickScale 2 (boxAt e).x
  let r := quickScale 2 (boxAt d).y
  let s := quickScale 2 (boxAt e).y
  let c3 := (boxAt (quarterCap n d)).x
  let Dsum := quickScale S (p.quickSq.add q.quickSq)
  let Dcoeff := quickScale 2 (p.quickMul q)
  let L := quickScale S ((s.sub r).quickSq)
  let U := quickScale S ((s.add r).quickSq)
  let J := quickScale S (r.quickSq.sub s.quickSq)
  let G := quickScale 2 (r.quickSq.quickMul ((⟨S,S⟩ : I).add c3))
  let D := fun i=>Dsum.sub (Dcoeff.quickMul (boxAt (shellIx1155 d e i)).x)
  let poly := fun i=>((D i).quickMul G).sub (((D i).add J).quickSq)
  let l := cutL u; let m := cutM u; let k := cutK u; let h := cutH u
  decide (0<p.lo ∧ 0<q.lo ∧ 0≤r.lo ∧ 0≤s.lo ∧ l≤m ∧ m≤k ∧ k≤h ∧ h≤t) &&
  (l==0 || decide ((D (l-1)).hi<L.lo)) &&
  (h==t || decide (U.hi<(D h).lo)) &&
  (m==k || decide (0<(poly m).lo ∧ 0<(poly (k-1)).lo))

theorem quarter_root_cut_sound {n : Nat} (_nh : 0<n)
    (P : Polygon n) (S : Int) (hS : 0<S) (boxAt : Nat→V)
    (boxCover : ∀ j,Contains (boxAt j).x ((S:R)*(halfVal P j).x) ∧
      Contains (boxAt j).y ((S:R)*(halfVal P j).y))
    (phaseOrder : ∀ i j,i<j→j≤n→(halfVal P j).x<(halfVal P i).x)
    (d e i : Nat) (u : Cut) (ih : i<shellSlots n d e) (cert : quarterRootCutOK n S boxAt d e u=true)
    (distLow : let r := 2*(halfVal P d).y; let s := 2*(halfVal P e).y
      (s-r)*(s-r)≤slotDistanceSq P d e i)
    (distHigh : let r := 2*(halfVal P d).y; let s := 2*(halfVal P e).y
      slotDistanceSq P d e i≤(s+r)*(s+r))
    (wedge : let r := 2*(halfVal P d).y; let s := 2*(halfVal P e).y
      shellGap1155 (slotDistanceSq P d e i) (r*r) (s*s) ((1-(halfVal P (quarterCap n d)).x)/2)≤0) :
    (cutL u≤i∧i<cutM u) ∨ (cutK u≤i∧i<cutH u) := by
  let t := shellSlots n d e
  let p := 2*(halfVal P d).x
  let q := 2*(halfVal P e).x
  let r := 2*(halfVal P d).y
  let s := 2*(halfVal P e).y
  let c := (halfVal P (quarterCap n d)).x
  let H := (S:R)
  let h3 := H*H*H
  let h6 := h3*h3
  let pB := quickScale 2 (boxAt d).x
  let qB := quickScale 2 (boxAt e).x
  let rB := quickScale 2 (boxAt d).y
  let sB := quickScale 2 (boxAt e).y
  let cB := (boxAt (quarterCap n d)).x
  let D := slotDistanceSq P d e
  let sumB := quickScale S (pB.quickSq.add qB.quickSq)
  let coefB := quickScale 2 (pB.quickMul qB)
  let loB := quickScale S ((sB.sub rB).quickSq)
  let hiB := quickScale S ((sB.add rB).quickSq)
  let jB := quickScale S (rB.quickSq.sub sB.quickSq)
  let gB := quickScale 2 (rB.quickSq.quickMul ((⟨S,S⟩ : I).add cB))
  let DB := fun j=>sumB.sub (coefB.quickMul (boxAt (shellIx1155 d e j)).x)
  let GB := fun j=>((DB j).quickMul gB).sub (((DB j).add jB).quickSq)
  change (decide (0<pB.lo ∧ 0<qB.lo ∧ 0≤rB.lo ∧ 0≤sB.lo ∧
      cutL u≤cutM u ∧ cutM u≤cutK u ∧ cutK u≤cutH u ∧ cutH u≤t) &&
    (cutL u==0 || decide ((DB (cutL u-1)).hi<loB.lo)) &&
    (cutH u==t || decide (hiB.hi<(DB (cutH u)).lo)) &&
    (cutM u==cutK u || decide (0<(GB (cutM u)).lo ∧ 0<(GB (cutK u-1)).lo)))=true at cert
  obtain ⟨rem,c3⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨rem,c2⟩ := Bool.and_eq_true_iff.mp rem
  obtain ⟨c0,c1⟩ := Bool.and_eq_true_iff.mp rem
  obtain ⟨pL,qL,_,_,cut⟩ := _root_.of_decide_eq_true c0
  have H0 : 0<H := pos_intCast_of_pos _ hS
  have h30 : 0<h3 := mul_pos (mul_pos H0 H0) H0
  have h60 : 0<h6 := mul_pos h30 h30
  have hp : Contains pB (H*p) := quickScale_two H _ _ (boxCover d).1
  have hq : Contains qB (H*q) := quickScale_two H _ _ (boxCover e).1
  have hr : Contains rB (H*r) := quickScale_two H _ _ (boxCover d).2
  have hs : Contains sB (H*s) := quickScale_two H _ _ (boxCover e).2
  have hc : Contains cB (H*c) := (boxCover (quarterCap n d)).1
  have pa : 0<p := scaled_pos_cut1155 H p H0 (by have := hp.1;have : (0:R)<(pB.lo:R) := pos_intCast_of_pos _ pL;grind only)
  have qa : 0<q := scaled_pos_cut1155 H q H0 (by have := hq.1;have : (0:R)<(qB.lo:R) := pos_intCast_of_pos _ qL;grind only)
  have low : Contains loB (h3*((s-r)*(s-r))) := by
    have B := quickScale_sound S (I.quickSq_sound (I.sub_sound hs hr))
    change Contains loB (H*((H*s-H*r)*(H*s-H*r))) at B
    have E : H*((H*s-H*r)*(H*s-H*r))=h3*((s-r)*(s-r)) := by dsimp [h3];grind only
    rwa [E] at B
  have high : Contains hiB (h3*((s+r)*(s+r))) := by
    have B := quickScale_sound S (I.quickSq_sound (I.add_sound hs hr))
    change Contains hiB (H*((H*s+H*r)*(H*s+H*r))) at B
    have E : H*((H*s+H*r)*(H*s+H*r))=h3*((s+r)*(s+r)) := by dsimp [h3];grind only
    rwa [E] at B
  have d_sound (j : Nat) : Contains (DB j) (h3*D j) := by
    have B := I.sub_sound (quickScale_sound S (I.add_sound (I.quickSq_sound hp) (I.quickSq_sound hq)))
      (I.quickMul_sound (quickScale_sound 2 (I.quickMul_sound hp hq)) (boxCover (shellIx1155 d e j)).1)
    let x := (halfVal P (shellIx1155 d e j)).x
    change Contains (DB j) (H*((H*p)*(H*p)+(H*q)*(H*q))-((2:Int):R)*((H*p)*(H*q))*(H*x)) at B
    rw [Ring.intCast_ofNat] at B
    have E : H*((H*p)*(H*p)+(H*q)*(H*q))-2*((H*p)*(H*q))*(H*x)=h3*D j := by
      change H*((H*p)*(H*p)+(H*q)*(H*q))-2*((H*p)*(H*q))*(H*x)=h3*(p*p+q*q-2*p*q*x)
      dsimp [h3]
      grind only
    rwa [E] at B
  let sinSq := (1-c)/2
  let Q := fun j=>shellGap1155 (D j) (r*r) (s*s) sinSq
  have gap_sound (j : Nat) : Contains (GB j) (h6*Q j) := by
    have cSum : Contains ((⟨S,S⟩ : I).add cB) (H+H*c) :=
      I.add_sound ⟨Std.le_refl _,Std.le_refl _⟩ hc
    have B := I.sub_sound (I.quickMul_sound (d_sound j) (quickScale_sound 2 (I.quickMul_sound (I.quickSq_sound hr) cSum)))
      (I.quickSq_sound (I.add_sound (d_sound j) (quickScale_sound S (I.sub_sound (I.quickSq_sound hr) (I.quickSq_sound hs)))))
    change Contains (GB j) (h3*D j*(((2:Int):R)*((H*r)*(H*r)*(H+H*c)))-
      (h3*D j+H*((H*r)*(H*r)-(H*s)*(H*s)))*(h3*D j+H*((H*r)*(H*r)-(H*s)*(H*s)))) at B
    rw [Ring.intCast_ofNat] at B
    have E : h3*D j*(2*((H*r)*(H*r)*(H+H*c)))-
        (h3*D j+H*((H*r)*(H*r)-(H*s)*(H*s)))*(h3*D j+H*((H*r)*(H*r)-(H*s)*(H*s)))=h6*Q j := by
      dsimp [h6,h3,Q,shellGap1155,shellDisc1155,sinSq]
      grind only
    rwa [E] at B
  have mono (a' b' : Nat) (ab : a'≤b') (bh : b'<t) : D a'≤D b' := by
    by_cases eq : a'=b'
    · rw [eq];exact Std.le_refl _
    · have A : shellIx1155 d e a'<shellIx1155 d e b' := by unfold shellIx1155;omega
      have B : shellIx1155 d e b'≤n := by dsimp [t,shellSlots,shellIx1155] at *;omega
      have x := phaseOrder _ _ A B
      have K := mul_pos (mul_pos (show (0:R)<2 by grind only) pa) qa
      have W := mul_pos K (show 0<(halfVal P (shellIx1155 d e a')).x-(halfVal P (shellIx1155 d e b')).x by grind only)
      change p*p+q*q-2*p*q*(halfVal P (shellIx1155 d e a')).x ≤
        p*p+q*q-2*p*q*(halfVal P (shellIx1155 d e b')).x
      grind only
  have L : cutL u=0 ∨ D (cutL u-1)<(s-r)*(s-r) := by
    rcases Bool.or_eq_true_iff.mp c1 with z|h
    · exact Or.inl (beq_iff_eq.mp z)
    · exact Or.inr (scaled_lt_cut1155 h3 _ _ h30
        (disjoint_boxes_order1155 _ _ _ _ (d_sound _) low (_root_.of_decide_eq_true h)))
  have U : cutH u=t ∨ (s+r)*(s+r)<D (cutH u) := by
    rcases Bool.or_eq_true_iff.mp c2 with z|h
    · exact Or.inl (beq_iff_eq.mp z)
    · exact Or.inr (scaled_lt_cut1155 h3 _ _ h30
        (disjoint_boxes_order1155 _ _ _ _ high (d_sound _) (_root_.of_decide_eq_true h)))
  have G : cutM u=cutK u ∨ (0<Q (cutM u) ∧ 0<Q (cutK u-1)) := by
    rcases Bool.or_eq_true_iff.mp c3 with z|h
    · exact Or.inl (beq_iff_eq.mp z)
    · obtain ⟨m,k⟩ := _root_.of_decide_eq_true h
      have J (j : Nat) (g : 0<(GB j).lo) : 0<Q j := scaled_pos_cut1155 h6 _ h60 (by
        have eq := (gap_sound j).1
        have pos : (0:R)<((GB j).lo:R) := pos_intCast_of_pos _ g
        grind only)
      exact Or.inr ⟨J _ m,J _ k⟩
  exact geom_shell_cut D _ _ (r*r) (s*s) sinSq t i u ih mono cut L U G distLow distHigh wedge

#print axioms quarter_root_cut_sound
end GeneralOddShell.QuarterGapPilot
