import GenericOriginalCenter
import GenericGridBound
import GenericOddTopology
import GenericChordShellBases

namespace GeneralOddShell
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder A359IVT Recovery1155
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

structure ShortCarrier {n : Nat} (P : Polygon n) (A : Carrier) where
  a : Fin n
  b : Fin n
  ne : a≠b
  len : Nat
  pos : 0<len
  bound : len≤n/2
  step : (a.val+len)%n=b.val
  label : A=P.chord a b ne

theorem every_carrier_short {n : Nat} (P : Polygon n) (A : Carrier) (am : A∈P.carriers) :
    Nonempty (ShortCarrier P A) := by
  obtain ⟨a,b,ab,rfl⟩ := (P.carriers_iff A).mp am
  let d := (finChordDiff b a).val
  have an := a.isLt
  have bn := b.isLt
  have dn : d<n := (finChordDiff b a).isLt
  have step : (a.val+d)%n=b.val :=
    congrArg Fin.val (shifted_finChordDiff b a)
  have dp : 0<d := by
    by_cases h : d=0
    · rw [h,Nat.add_zero,Nat.mod_eq_of_lt an] at step
      exact False.elim (ab (Fin.ext step))
    · omega
  by_cases short : d≤n/2
  · exact ⟨⟨a,b,ab,d,dp,short,step,rfl⟩⟩
  · have step2 : (b.val+(n-d))%n=a.val := by
      have cases1 := mod_lt_double_cases (a.val+d) n (by omega)
      rw [step] at cases1
      have K : b.val+(n-d)=a.val ∨ b.val+(n-d)=a.val+n := by omega
      rcases K with h|h
      · rw [h,Nat.mod_eq_of_lt an]
      · rw [h,Nat.add_mod_right,Nat.mod_eq_of_lt an]
    have swapped : P.chord a b ab=P.chord b a (Ne.symm ab) :=
      diameterCarrier_symm _ _ _
    exact ⟨⟨b,a,Ne.symm ab,n-d,by omega,by omega,step2,swapped⟩⟩

theorem ShortCarrier.center_eq {n : Nat} {P : Polygon n} {A : Carrier} (a : ShortCarrier P A) :
    A.center=(P.gen.cpow a.a.val).add (P.gen.cpow ((a.a.val+a.len)%n)) := by
  refine (congrArg Carrier.center a.label).trans ?_
  rw [a.step]
  rfl

theorem ShortCarrier.rsq_eq {n : Nat} {P : Polygon n} {A : Carrier} (a : ShortCarrier P A) (odd : n%2=1) :
    A.rsq=(2*(halfVal P a.len).y)*(2*(halfVal P a.len).y) := by
  have m := chord_radius_shift_generic P odd a.a.val a.len
  rw [a.step] at m
  exact (congrArg Carrier.rsq a.label).trans m

noncomputable def slotRadius {n : Nat} (P : Polygon n) (d : Nat) : R := 2*(halfVal P d).y
noncomputable def slotDistanceSq {n : Nat} (P : Polygon n) (d e i : Nat) : R :=
  let p := 2*(halfVal P d).x
  let q := 2*(halfVal P e).x
  p*p+q*q-2*p*q*(halfVal P ((d+e)%2+2*i)).x

def ShellEligible (D r s c : R) : Prop :=
  0<D ∧ (s-r)*(s-r)≤D ∧ D≤(s+r)*(s+r) ∧ shellGap1155 D (r*r) (s*s) ((1-c)/2)≤0

theorem shared_arc_has_eligible_slot {n : Nat} (P : Polygon n)
    (odd : n%2=1) (hn : 6<n)
    (phaseOrder : ∀ i j,i<j→j≤n→(halfVal P j).x<(halfVal P i).x)
    (phaseAbove : ∀ j,0<j→j<n→0<(halfVal P j).y)
    (phaseDot3 : 0<(halfVal P 3).x)
    {A B : Carrier} (a : ShortCarrier P A) (b : ShortCarrier P B) (ne : A≠B)
    (E : PlaneSet) (con : Connected E) (z x y : Point R) (zE : E z)
    (xE : BoxClosure E x) (yE : BoxClosure E y)
    (EOn : ∀ v,E v→A.has v) (EReg : ∀ v,E v→regular P.carriers P.marks v)
    (xy : x≠y) (xa : A.has x) (ya : A.has y) (xb : B.has x) (yb : B.has y) :
    ∃ i,i<(n-(a.len+b.len)%2)/2+1 ∧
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
  obtain ⟨i,ih,H⟩ := center_distance_relative_slot P odd a.a.isLt b.a.isLt
    (d:=a.len) (e:=b.len) (by omega) (by omega)
  have center_eq : (B.center.sub A.center).normSq=slotDistanceSq P a.len b.len i := by
    rw [a.center_eq,b.center_eq]
    exact H
  exact ⟨i,ih,center_eq ▸ ⟨Dpos,necessary⟩⟩

theorem every_odd_digon_has_shell_slot {n : Nat} (P : Polygon n)
    (odd : n%2=1) (hn : 6<n)
    (phaseOrder : ∀ i j,i<j→j≤n→(halfVal P j).x<(halfVal P i).x)
    (phaseAbove : ∀ j,0<j→j<n→0<(halfVal P j).y)
    (phaseDot3 : 0<(halfVal P 3).x)
    (w : Point R) (wa : away P.carriers w)
    (two : twoBoundaryEdges (regularBoundary P.carriers P.marks w)) :
    ∃ d e i : Nat,0<d ∧ d≤e ∧ e≤n/2 ∧ i<(n-(d+e)%2)/2+1 ∧
      ShellEligible (slotDistanceSq P d e i) (slotRadius P d) (slotRadius P e) (halfVal P 3).x := by
  obtain ⟨A,B,p,q,x,y,am,bm,ab,pr,qr,pa,qb,xy,xa,ya,xb,yb,ep,eq,gp,gq,_,_⟩ :=
    any_odd_digon_has_two_shared_corners (by omega : 3≤n) odd P w wa two
  obtain ⟨a⟩ := every_carrier_short P A am
  obtain ⟨b⟩ := every_carrier_short P B bm
  let E := ConnectedComponent (regular P.carriers P.marks) p
  let G := ConnectedComponent (regular P.carriers P.marks) q
  have ep0 : E p := component_own_point _ _ pr
  have gp0 : G q := component_own_point _ _ qr
  have eReg (v : Point R) (h : E v) : regular P.carriers P.marks v := in_component_in_set h
  have gReg (v : Point R) (h : G v) : regular P.carriers P.marks v := in_component_in_set h
  have eOn (v : Point R) (h : E v) : A.has v :=
    carrier_constant_on_regular_component _ _ _ (fun _ h=>h) A am p v h pa
  have gOn (v : Point R) (h : G v) : B.has v :=
    carrier_constant_on_regular_component _ _ _ (fun _ h=>h) B bm q v h qb
  by_cases le : a.len≤b.len
  · obtain ⟨i,ih,h⟩ := shared_arc_has_eligible_slot P odd hn phaseOrder phaseAbove phaseDot3
      a b ab E (component_connected _ _) p x y ep0 ep eq eOn eReg xy xa ya xb yb
    exact ⟨a.len,b.len,i,a.pos,le,b.bound,ih,h⟩
  · obtain ⟨i,ih,h⟩ := shared_arc_has_eligible_slot P odd hn phaseOrder phaseAbove phaseDot3
      b a (Ne.symm ab) G (component_connected _ _) q x y gp0 gp gq gOn gReg xy xb yb xa ya
    exact ⟨b.len,a.len,i,b.pos,by omega,a.bound,ih,h⟩

#print axioms every_odd_digon_has_shell_slot
end GeneralOddShell
