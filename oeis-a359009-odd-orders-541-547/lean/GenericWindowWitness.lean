import GenericDihedralAction
import GenericIntervalCut

namespace GeneralOddShell
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder A359IVT Recovery1155
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 12000000

theorem shared_arc_at_fixed_slot_eligible {n : Nat} (P : Polygon n)
    (odd : n%2=1) (hn : 6<n)
    (phaseOrder : ∀ i j,i<j→j≤n→(halfVal P j).x<(halfVal P i).x)
    (phaseAbove : ∀ j,0<j→j<n→0<(halfVal P j).y)
    (phaseDot3 : 0<(halfVal P 3).x)
    {A B : Carrier} (a : ShortCarrier P A) (b : ShortCarrier P B) (ne : A≠B)
    (E : PlaneSet) (con : Connected E) (z x y : Point R) (zE : E z)
    (xE : BoxClosure E x) (yE : BoxClosure E y)
    (EOn : ∀ v,E v→A.has v) (EReg : ∀ v,E v→regular P.carriers P.marks v)
    (xy : x≠y) (xa : A.has x) (ya : A.has y) (xb : B.has x) (yb : B.has y) :
    let i := fixedSlot n a.len b.len (shift n a.a.val b.a.val)
    ShellEligible (slotDistanceSq P a.len b.len i) (slotRadius P a.len)
        (slotRadius P b.len) (halfVal P 3).x := by
  let r := slotRadius P a.len
  let s := slotRadius P b.len
  let c := (halfVal P 3).x
  have arc : (x.sub y).normSq≤A.rsq*(2-2*c) := by
    have On : ∀ v,E v→(P.chord a.a a.b a.ne).has v := by
      rw [←a.label]
      exact EOn
    have raw := chord_regular_arcs_near_generic P odd hn phaseOrder phaseAbove phaseDot3
      a.a a.b a.ne E con z x y zE xE yE On EReg
    rw [←a.label] at raw
    exact raw
  have al := a.bound
  have bl := b.bound
  have rp := phaseAbove a.len a.pos (by omega)
  have sp := phaseAbove b.len b.pos (by omega)
  have r0 : 0≤r := by dsimp [r,slotRadius];grind only
  have s0 : 0≤s := by dsimp [s,slotRadius];grind only
  have necessary := two_circle_shell_necessary1155 A B ne x y xy xa ya xb yb r s c r0 s0
    (a.rsq_eq odd) (b.rsq_eq odd) arc
  have centerNe : B.center≠A.center := by
    intro center
    apply ne
    refine Carrier.ext_fields center.symm ?_
    unfold Carrier.has Carrier.power circlePower at xa xb
    rw [center] at xb
    grind only
  have Dpos := norm_positive_of_nonzero_coord (B.center.sub A.center)
    (point_sub_ne_coord B.center A.center centerNe)
  let i := fixedSlot n a.len b.len (shift n a.a.val b.a.val)
  have H := fixedSlot_center P odd a.a.isLt b.a.isLt
    (d:=a.len) (e:=b.len) (by omega) (by omega)
  have center_eq : (B.center.sub A.center).normSq=slotDistanceSq P a.len b.len i := by
    rw [a.center_eq,b.center_eq]
    exact H
  change ShellEligible (slotDistanceSq P a.len b.len i) r s c
  rw [←center_eq]
  exact ⟨Dpos,necessary⟩

def CarrierLabel {n : Nat} (P : Polygon n) (A : Carrier) (u : Nat×Nat) : Prop :=
  ∃ a b : Fin n, ∃ ne : a≠b, A=P.chord a b ne ∧ sortedPair a.val b.val=u

def ShortCarrier.sortedData {n : Nat} {P : Polygon n} {A : Carrier} (a : ShortCarrier P A) :
    ShortLabel n (sortedPair a.a.val a.b.val) :=
  ⟨a.a.val,a.b.val,a.len,a.a.isLt,a.b.isLt,a.pos,a.bound,a.step,rfl⟩

theorem ShortCarrier.hasLabel {n : Nat} {P : Polygon n} {A : Carrier} (a : ShortCarrier P A) :
    CarrierLabel P A (sortedPair a.a.val a.b.val) :=
  ⟨a.a,a.b,a.ne,a.label,rfl⟩

theorem transform_label {n : Nat} (P : Polygon n) (t : Nat) (f : Bool)
    {A : Carrier} {u : Nat×Nat} (h : CarrierLabel P A u) :
    let T := dihedralIso (P.gen.cpow t) (cpow_unit P.gen P.unit t) f
    CarrierLabel P (carrierTransform T A) (labelMap n t f u) := by
  obtain ⟨a,b,e,rfl,rfl⟩ := h
  refine ⟨symFin t f a,symFin t f b,fun q=>e (symFin_injective P t f q),
    transform_chord P t f a b e,?_⟩
  exact (labelMap_sorted n t f a.val b.val).symm

structure ArcBetween {n : Nat} (P : Polygon n) (A : Carrier) (x y : Point R) where
  E : PlaneSet
  z : Point R
  zE : E z
  connected : Connected E
  on : ∀ p,E p→A.has p
  reg : ∀ p,E p→regular P.carriers P.marks p
  xcl : BoxClosure E x
  ycl : BoxClosure E y

structure PairArcData {n : Nat} (P : Polygon n) (A B : Carrier) where
  x : Point R
  y : Point R
  neq : x≠y
  xA : A.has x
  yA : A.has y
  xB : B.has x
  yB : B.has y
  left : ArcBetween P A x y
  right : ArcBetween P B x y

def PairArcData.swap {n : Nat} {P : Polygon n} {A B : Carrier}
    (C : PairArcData P A B) : PairArcData P B A :=
  ⟨C.x,C.y,C.neq,C.xB,C.yB,C.xA,C.yA,C.right,C.left⟩

theorem transform_has {n : Nat} (P : Polygon n) (t : Nat) (f : Bool) (A : Carrier) (x : Point R) :
    let T := dihedralIso (P.gen.cpow t) (cpow_unit P.gen P.unit t) f
    (carrierTransform T A).has (T.to x)↔A.has x := by
  dsimp only
  unfold Carrier.has
  rw [carrierTransform_power]

noncomputable def transform_arc {n : Nat} (P : Polygon n) (t : Nat) (f : Bool)
    {A : Carrier} {x y : Point R} (arc : ArcBetween P A x y) :
    let T := dihedralIso (P.gen.cpow t) (cpow_unit P.gen P.unit t) f
    ArcBetween P (carrierTransform T A) (T.to x) (T.to y) := by
  let T := dihedralIso (P.gen.cpow t) (cpow_unit P.gen P.unit t) f
  refine ⟨T.image arc.E,T.to arc.z,(T.image_at _ _).mpr arc.zE,T.connected_image _ arc.connected,
    ?_,?_,T.closure_image _ _ arc.xcl,T.closure_image _ _ arc.ycl⟩
  · intro p hp
    have h := (transform_has P t f A (T.inv p)).mpr (arc.on _ hp)
    change (carrierTransform T A).has (T.to (T.inv p)) at h
    rwa [T.ti] at h
  · intro p hp
    have h := (transform_regular_iff P t f (T.inv p)).mpr (arc.reg _ hp)
    change regular _ _ (T.to (T.inv p)) at h
    rwa [T.ti] at h

noncomputable def transform_pair {n : Nat} (P : Polygon n) (t : Nat) (f : Bool)
    {A B : Carrier} (C : PairArcData P A B) :
    let T := dihedralIso (P.gen.cpow t) (cpow_unit P.gen P.unit t) f
    PairArcData P (carrierTransform T A) (carrierTransform T B) := by
  let T := dihedralIso (P.gen.cpow t) (cpow_unit P.gen P.unit t) f
  refine ⟨T.to C.x,T.to C.y,?_,(transform_has P t f A C.x).mpr C.xA,
    (transform_has P t f A C.y).mpr C.yA,
    (transform_has P t f B C.x).mpr C.xB,(transform_has P t f B C.y).mpr C.yB,
    transform_arc P t f C.left,transform_arc P t f C.right⟩
  intro e
  apply C.neq
  have i := congrArg T.inv e
  rwa [T.it,T.it] at i

structure NormalizedArcCandidate {n : Nat} (P : Polygon n) (d e i : Nat) where
  A : Carrier
  B : Carrier
  neq : A≠B
  labelA : CarrierLabel P A (0,d)
  labelB : CarrierLabel P B (normalizedOther n d e i)
  pair : PairArcData P A B

theorem odd_digon_has_actual_candidate_in_certified_window {n : Nat} (P : Polygon n)
    (odd : n%2=1) (hn : 6<n)
    (phaseOrder : ∀ i j,i<j→j≤n→(halfVal P j).x<(halfVal P i).x)
    (phaseAbove : ∀ j,0<j→j<n→0<(halfVal P j).y)
    (phaseDot3 : 0<(halfVal P 3).x)
    (S : Int) (hS : 0<S) (boxAt : Nat→V)
    (boxCover : ∀ j,Contains (boxAt j).x ((S:R)*(halfVal P j).x) ∧
      Contains (boxAt j).y ((S:R)*(halfVal P j).y))
    (cuts : Nat→Nat→Cut)
    (pass : ∀ d e,0<d→d≤e→e≤n/2→genericRootCutOK n S boxAt d e (cuts d e)=true)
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
    have H := shared_arc_at_fixed_slot_eligible P odd hn phaseOrder phaseAbove phaseDot3
      u v uv X.left.E X.left.connected X.left.z X.x X.y X.left.zE X.left.xcl X.left.ycl
      X.left.on X.left.reg X.neq X.xA X.yA X.xB X.yB
    change ShellEligible (slotDistanceSq P u.len v.len i) _ _ _ at H
    have cutOK := generic_root_cut_sound (by omega) P S hS boxAt boxCover phaseOrder u.len v.len i
      (cuts u.len v.len) ih (pass u.len v.len u.pos o v.bound) H.2.1 H.2.2.1 H.2.2.2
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

#print axioms odd_digon_has_actual_candidate_in_certified_window
end GeneralOddShell
