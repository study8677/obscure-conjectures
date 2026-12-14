import QuarterGapEligible
import GenericRootCertificate
import QuickRootCut

namespace GeneralOddShell.QuarterGapPilot
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder Recovery1155
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 12000000

def QuarterWindowGate {n : Nat} (P : Polygon n) (cuts : Nat→Nat→Cut) : Prop :=
  ∀ d e i, 0<d → d≤e → e≤n/2 → i<shellSlots n d e →
    ShellEligible (slotDistanceSq P d e i) (slotRadius P d) (slotRadius P e) (halfVal P (quarterCap n d)).x →
    CutHits (cuts d e) i

theorem odd_digon_has_actual_candidate_with_quarter_gate {n : Nat} (P : Polygon n)
    (odd : n%2=1) (hn : 6<n)
    (phaseOrder : ∀ i j,i<j→j≤n→(halfVal P j).x<(halfVal P i).x)
    (phaseAbove : ∀ j,0<j→j<n→0<(halfVal P j).y)
    (phaseDot3 : 0<(halfVal P 3).x)
    (cuts : Nat→Nat→Cut)
    (pass : QuarterWindowGate P cuts)
    (w : Point R) (wa : away P.carriers w)
    (two : twoBoundaryEdges (regularBoundary P.carriers P.marks w)) :
    ∃ d e i,0<d ∧ d≤e ∧ e≤n/2 ∧ i<shellSlots n d e ∧
      ((cutL (cuts d e)≤i∧i<cutM (cuts d e)) ∨
       (cutK (cuts d e)≤i∧i<cutH (cuts d e))) ∧
      Nonempty (NormalizedArcCandidate P d e i) := by
  obtain ⟨A,B,p,q,x,y,am,bm,ab,pr,qr,pa,qb,xy,xa,ya,xb,yb,ep,eq,gp,gq,_,_⟩ :=
    any_odd_digon_has_two_shared_corners (by omega : 3≤n) odd P w wa two
  obtain ⟨a⟩ := every_carrier_short P A am
  obtain ⟨b⟩ := every_carrier_short P B bm
  let E := ConnectedComponent (regular P.carriers P.marks) p
  let G := ConnectedComponent (regular P.carriers P.marks) q
  have eReg (v : Point R) (h : E v) : regular P.carriers P.marks v := in_component_in_set h
  have gReg (v : Point R) (h : G v) : regular P.carriers P.marks v := in_component_in_set h
  have eOn (v : Point R) (h : E v) : A.has v :=
    carrier_constant_on_regular_component _ _ _ (fun _ h=>h) A am p v h pa
  have gOn (v : Point R) (h : G v) : B.has v :=
    carrier_constant_on_regular_component _ _ _ (fun _ h=>h) B bm q v h qb
  let L : ArcBetween P A x y := ⟨E,p,component_own_point _ _ pr,component_connected _ _,eOn,eReg,ep,eq⟩
  let R₀ : ArcBetween P B x y := ⟨G,q,component_own_point _ _ qr,component_connected _ _,gOn,gReg,gp,gq⟩
  let C : PairArcData P A B := ⟨x,y,xy,xa,ya,xb,yb,L,R₀⟩
  have finish {U V : Carrier} (u : ShortCarrier P U) (v : ShortCarrier P V)
      (uv : U≠V) (o : u.len≤v.len) (X : PairArcData P U V) :
      ∃ d e i,0<d ∧ d≤e ∧ e≤n/2 ∧ i<shellSlots n d e ∧
        ((cutL (cuts d e)≤i∧i<cutM (cuts d e)) ∨
         (cutK (cuts d e)≤i∧i<cutH (cuts d e))) ∧
        Nonempty (NormalizedArcCandidate P d e i) := by
    let k := shift n u.a.val v.a.val
    let i := fixedSlot n u.len v.len k
    have kn : k<n := Nat.mod_lt _ (by omega)
    have uu := u.bound
    have vv := v.bound
    have ih : i<shellSlots n u.len v.len :=
      (fixedSlot_spec (d:=u.len) (e:=v.len) (k:=k) (by omega) (by omega) kn).1
    have H := shared_arc_at_fixed_slot_eligible_quarter P odd hn phaseOrder phaseAbove phaseDot3
      u v uv X.left.E X.left.connected X.left.z X.x X.y X.left.zE X.left.xcl X.left.ycl
      X.left.on X.left.reg X.neq X.xA X.yA X.xB X.yB
    change ShellEligible (slotDistanceSq P u.len v.len i) _ _ _ at H
    have cutOK := pass u.len v.len i u.pos o v.bound ih H
    obtain ⟨t,f,small,big⟩ := fixedSlot_normalizes_labels u.sortedData v.sortedData
    let T := dihedralIso (P.gen.cpow t) (cpow_unit P.gen P.unit t) f
    have a0 := transform_label P t f u.hasLabel
    have b0 := transform_label P t f v.hasLabel
    change labelMap n t f (sortedPair u.a.val u.b.val)=(0,u.len) at small
    change labelMap n t f (sortedPair v.a.val v.b.val)=normalizedOther n u.len v.len i at big
    rw [small] at a0
    rw [big] at b0
    exact ⟨u.len,v.len,i,u.pos,o,v.bound,ih,cutOK,
      ⟨⟨carrierTransform T U,carrierTransform T V,fun e=>uv (carrierTransform_inj T e),
        a0,b0,transform_pair P t f X⟩⟩⟩
  by_cases o : a.len≤b.len
  · exact finish a b ab o C
  · exact finish b a (Ne.symm ab) (by omega) C.swap

theorem no_odd_digon_with_quarter_gate {n : Nat} (P : Polygon n)
    (odd : n%2=1) (hn : 6<n)
    (S : Int) (hS : 0<S) (T : Fin n→V)
    (CV : ∀ i,Covers (T i) ((P.vert i).scalePow (S:R)))
    (ordered : ∀ j<n,(halfBox (by omega : 0<n) T (j+1)).x.hi<(halfBox (by omega : 0<n) T j).x.lo)
    (above : ∀ j,0<j→j<n→0<(halfBox (by omega : 0<n) T j).y.lo)
    (c3 : 0<(halfBox (by omega : 0<n) T 3).x.lo)
    (cuts : Nat→Nat→Cut)
    (pass : QuarterWindowGate P cuts)
    (residual : ∀ d e i,0<d→d≤e→e≤n/2→i<shellSlots n d e→CutHits (cuts d e) i→
      ResidualCertificate S T (0,d) (normalizedOther n d e i)) :
    ∀ w, away P.carriers w→¬twoBoundaryEdges (regularBoundary P.carriers P.marks w) := by
  intro w wa two
  have n0 : 0<n := by omega
  obtain ⟨d,e,i,dp,de,en,ih,hit,⟨Q⟩⟩ :=
    odd_digon_has_actual_candidate_with_quarter_gate P odd hn
      (phase_order_from_boxes P n0 S hS T CV ordered)
      (phase_above_from_boxes P n0 S hS T CV above)
      (phase_dot_three_from_boxes P n0 S hS T CV c3)
      cuts pass w wa two
  exact residual_certificate_eliminates P S hS T CV Q.neq Q.pair Q.labelA Q.labelB
    (residual d e i dp de en ih hit)

structure QuarterOddOrderCertificate (n : Nat) where
  root : RootCertificate n
  odd : n%2=1
  large : 6<n
  ordered : ∀ j<n,(halfBox (by omega : 0<n) root.vertexBoxes (j+1)).x.hi<
    (halfBox (by omega : 0<n) root.vertexBoxes j).x.lo
  above : ∀ j,0<j→j<n→0<(halfBox (by omega : 0<n) root.vertexBoxes j).y.lo
  c3 : 0<(halfBox (by omega : 0<n) root.vertexBoxes 3).x.lo
  cuts : Nat→Nat→Recovery1155.Cut
  cutsOK : ∀ d e,0<d→d≤e→e≤n/2→
    quarterRootCutOK n root.S (halfBox (by omega : 0<n) root.vertexBoxes) d e (cuts d e)=true
  residual : ∀ d e i,0<d→d≤e→e≤n/2→i<shellSlots n d e→CutHits (cuts d e) i→
    ResidualCertificate root.S root.vertexBoxes (0,d) (normalizedOther n d e i)

theorem QuarterOddOrderCertificate.no_digon {n : Nat} (C : QuarterOddOrderCertificate n) :
    ∃ P : Polygon n, ∀ w,away P.carriers w→¬twoBoundaryEdges (regularBoundary P.carriers P.marks w) := by
  obtain ⟨P,cover⟩ := C.root.polygon
  have cv : ∀ j,Covers (C.root.vertexBoxes j) ((P.vert j).scalePow (C.root.S:R)) := cover
  have n0 : 0<n := by have := C.large; omega
  let B := halfBox n0 C.root.vertexBoxes
  have hh := halfBox_sound P n0 C.root.S C.root.vertexBoxes cv
  have bb : ∀ j,Contains (B j).x ((C.root.S:R)*(halfVal P j).x) ∧
                Contains (B j).y ((C.root.S:R)*(halfVal P j).y) := hh
  have phase := phase_order_from_boxes P n0 C.root.S C.root.sp C.root.vertexBoxes cv C.ordered
  have gate : QuarterWindowGate P C.cuts := by
    intro d e i dp de en hi H
    exact quarter_root_cut_sound n0 P C.root.S C.root.sp B bb phase d e i (C.cuts d e)
      hi (C.cutsOK d e dp de en) H.2.1 H.2.2.1 H.2.2.2
  exact ⟨P,no_odd_digon_with_quarter_gate P C.odd C.large C.root.S C.root.sp C.root.vertexBoxes
    cv C.ordered C.above C.c3 C.cuts gate C.residual⟩

#print axioms odd_digon_has_actual_candidate_with_quarter_gate
#print axioms no_odd_digon_with_quarter_gate
#print axioms QuarterOddOrderCertificate.no_digon
end GeneralOddShell.QuarterGapPilot
