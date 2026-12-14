import RootBoxCutTable1155
import GeometricCut1155
import PhaseStrict1155

namespace Recovery1155
open IntCap Lean.Grind Lean.Grind.OrderedRing
open N1155 (seedScale seedBox)
attribute [local instance] Ring.intCast
set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

theorem scaled_pos_cut1155 (k x : F) (kp : 0<k) (hx : 0<k*x) : 0<x := by
  by_cases h : 0<x
  · exact h
  · have z := mul_nonneg (show 0≤k by grind only) (show 0≤ -x by grind only)
    grind only

theorem scaled_lt_cut1155 (k x y : F) (kp : 0<k) (hx : k*x<k*y) : x<y := by
  by_cases h : x<y
  · exact h
  · have z := mul_nonneg (show 0≤k by grind only) (show 0≤x-y by grind only)
    grind only

theorem scaled_box_two1155 (k x : F) (u : I) (C : Contains u (k*x)) :
    Contains (iscale 2 u) (k*(2*x)) := by
  have h := iscale_sound 2 C
  rw [Ring.intCast_ofNat] at h
  have eq : (2:F)*(k*x)=k*(2*x) := by grind only
  rwa [eq] at h

theorem disjoint_boxes_order1155 (u v : I) (x y : F)
    (xu : Contains u x) (yv : Contains v y) (L : u.hi<v.lo) : x<y := by
  have e := castLE (F:=F) u.hi (v.lo-1) (by omega)
  rw [Ring.intCast_sub,Ring.intCast_one] at e
  have := xu.2
  have := yv.1
  grind only

def shellSlots1155 (d e : Nat) := (1155-(d+e)%2)/2+1
def shellIx1155 (d e i : Nat) := (d+e)%2+2*i
def shellDvalue1155 (a : Point F) (d e i : Nat) :=
  let p := 2*(phaseValue a d).x
  let q := 2*(phaseValue a e).x
  p*p+q*q-2*p*q*(phaseValue a (shellIx1155 d e i)).x

theorem shellIx_bound1155 {d e i : Nat} (ih : i<shellSlots1155 d e) : shellIx1155 d e i≤1155 := by
  unfold shellSlots1155 shellIx1155 at *
  omega

theorem root_cut_sound1155
    (a : Point F) (S : Covers seedBox (a.scalePow (seedScale:F)))
    (phaseStrict : ∀ j<1155,(phaseHighBox (j+1)).x.hi<(phaseHighBox j).x.lo)
    (d e i : Nat) (u : Cut) (ih : i<shellSlots1155 d e) (cert : rootCutOK d e u=true)
    (distLow : let r := 2*(phaseValue a d).y; let s := 2*(phaseValue a e).y
      (s-r)*(s-r)≤shellDvalue1155 a d e i)
    (distHigh : let r := 2*(phaseValue a d).y; let s := 2*(phaseValue a e).y
      shellDvalue1155 a d e i≤(s+r)*(s+r))
    (wedge : let r := 2*(phaseValue a d).y; let s := 2*(phaseValue a e).y
      shellGap1155 (shellDvalue1155 a d e i) (r*r) (s*s) ((1-(phaseValue a 3).x)/2)≤0) :
    (cutL u≤i∧i<cutM u) ∨ (cutK u≤i∧i<cutH u) := by
  let t := shellSlots1155 d e
  let p := 2*(phaseValue a d).x
  let q := 2*(phaseValue a e).x
  let r := 2*(phaseValue a d).y
  let s := 2*(phaseValue a e).y
  let c := (phaseValue a 3).x
  let H := (seedScale:F)
  let h3 := H*H*H
  let h6 := h3*h3
  let pB := iscale 2 (phaseHighBox d).x
  let qB := iscale 2 (phaseHighBox e).x
  let rB := iscale 2 (phaseHighBox d).y
  let sB := iscale 2 (phaseHighBox e).y
  let cB := (phaseHighBox 3).x
  let D := shellDvalue1155 a d e
  let sumB := iscale seedScale (pB.sq.add qB.sq)
  let coefB := iscale 2 (pB.mul qB)
  let loB := iscale seedScale ((sB.sub rB).sq)
  let hiB := iscale seedScale ((sB.add rB).sq)
  let jB := iscale seedScale (rB.sq.sub sB.sq)
  let gB := iscale 2 (rB.sq.mul ((⟨seedScale,seedScale⟩ : I).add cB))
  let DB := fun j=>sumB.sub (coefB.mul (phaseHighBox (shellIx1155 d e j)).x)
  let GB := fun j=>((DB j).mul gB).sub (((DB j).add jB).sq)
  change (decide (0<pB.lo ∧ 0<qB.lo ∧ 0≤rB.lo ∧ 0≤sB.lo ∧
      cutL u≤cutM u ∧ cutM u≤cutK u ∧ cutK u≤cutH u ∧ cutH u≤t) &&
    (cutL u==0 || decide ((DB (cutL u-1)).hi<loB.lo)) &&
    (cutH u==t || decide (hiB.hi<(DB (cutH u)).lo)) &&
    (cutM u==cutK u || decide (0<(GB (cutM u)).lo ∧ 0<(GB (cutK u-1)).lo)))=true at cert
  obtain ⟨rem,c3⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨rem,c2⟩ := Bool.and_eq_true_iff.mp rem
  obtain ⟨c0,c1⟩ := Bool.and_eq_true_iff.mp rem
  obtain ⟨pL,qL,_,_,cut⟩ := _root_.of_decide_eq_true c0
  have H0 : 0<H := pos_intCast_of_pos _ (by decide)
  have h30 : 0<h3 := mul_pos (mul_pos H0 H0) H0
  have h60 : 0<h6 := mul_pos h30 h30
  have hp : Contains pB (H*p) := scaled_box_two1155 H _ _ (phaseHighBox_sound a S d).1
  have hq : Contains qB (H*q) := scaled_box_two1155 H _ _ (phaseHighBox_sound a S e).1
  have hr : Contains rB (H*r) := scaled_box_two1155 H _ _ (phaseHighBox_sound a S d).2
  have hs : Contains sB (H*s) := scaled_box_two1155 H _ _ (phaseHighBox_sound a S e).2
  have hc : Contains cB (H*c) := (phaseHighBox_sound a S 3).1
  have pa : 0<p := scaled_pos_cut1155 H p H0 (by have := hp.1;have := pos_intCast_of_pos (R:=F) _ pL;grind only)
  have qa : 0<q := scaled_pos_cut1155 H q H0 (by have := hq.1;have := pos_intCast_of_pos (R:=F) _ qL;grind only)
  have low : Contains loB (h3*((s-r)*(s-r))) := by
    have B := iscale_sound seedScale (I.sq_sound (I.sub_sound hs hr))
    change Contains loB (H*((H*s-H*r)*(H*s-H*r))) at B
    have E : H*((H*s-H*r)*(H*s-H*r))=h3*((s-r)*(s-r)) := by dsimp [h3];grind only
    rwa [E] at B
  have high : Contains hiB (h3*((s+r)*(s+r))) := by
    have B := iscale_sound seedScale (I.sq_sound (I.add_sound hs hr))
    change Contains hiB (H*((H*s+H*r)*(H*s+H*r))) at B
    have E : H*((H*s+H*r)*(H*s+H*r))=h3*((s+r)*(s+r)) := by dsimp [h3];grind only
    rwa [E] at B
  have d_sound (j : Nat) : Contains (DB j) (h3*D j) := by
    have B := I.sub_sound (iscale_sound seedScale (I.add_sound (I.sq_sound hp) (I.sq_sound hq)))
      (I.mul_sound (iscale_sound 2 (I.mul_sound hp hq)) (phaseHighBox_sound a S (shellIx1155 d e j)).1)
    let x := (phaseValue a (shellIx1155 d e j)).x
    change Contains (DB j) (H*((H*p)*(H*p)+(H*q)*(H*q))-((2:Int):F)*((H*p)*(H*q))*(H*x)) at B
    rw [Ring.intCast_ofNat] at B
    have E : H*((H*p)*(H*p)+(H*q)*(H*q))-2*((H*p)*(H*q))*(H*x)=h3*D j := by
      dsimp [h3,D,shellDvalue1155,x,p,q]
      grind only
    rwa [E] at B
  let sinSq := (1-c)/2
  let Q := fun j=>shellGap1155 (D j) (r*r) (s*s) sinSq
  have gap_sound (j : Nat) : Contains (GB j) (h6*Q j) := by
    have cSum : Contains ((⟨seedScale,seedScale⟩ : I).add cB) (H+H*c) :=
      I.add_sound ⟨Std.le_refl _,Std.le_refl _⟩ hc
    have B := I.sub_sound (I.mul_sound (d_sound j) (iscale_sound 2 (I.mul_sound (I.sq_sound hr) cSum)))
      (I.sq_sound (I.add_sound (d_sound j) (iscale_sound seedScale (I.sub_sound (I.sq_sound hr) (I.sq_sound hs)))))
    change Contains (GB j) (h3*D j*(((2:Int):F)*((H*r)*(H*r)*(H+H*c)))-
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
      have B : shellIx1155 d e b'≤1155 := shellIx_bound1155 bh
      have x := strictly_decreasing_phase1155 a S phaseStrict _ _ A B
      have K := mul_pos (mul_pos (show (0:F)<2 by grind only) pa) qa
      have W := mul_pos K (show 0<(phaseValue a (shellIx1155 d e a')).x-(phaseValue a (shellIx1155 d e b')).x by grind only)
      dsimp [D,shellDvalue1155]
      dsimp [p,q] at W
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
        have pos := pos_intCast_of_pos (R:=F) _ g
        grind only)
      exact Or.inr ⟨J _ m,J _ k⟩
  exact geom_shell_cut D _ _ (r*r) (s*s) sinSq t i u ih mono cut L U G distLow distHigh wedge

#print axioms root_cut_sound1155
end Recovery1155
