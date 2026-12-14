import QuarterGapCut
import GenericWindowWitness
import GenericDihedralAction
import GenericIntervalCut

namespace GeneralOddShell.QuarterGapPilot
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder A359IVT Recovery1155
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 12000000

theorem shared_arc_at_fixed_slot_eligible_quarter {n : Nat} (P : Polygon n)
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
        (slotRadius P b.len) (halfVal P (quarterCap n a.len)).x := by
  let r := slotRadius P a.len
  let s := slotRadius P b.len
  let c := (halfVal P (quarterCap n a.len)).x
  have arc : (x.sub y).normSq≤A.rsq*(2-2*c) := by
    have On : ∀ v,E v→(P.chord a.a a.b a.ne).has v := by
      rw [←a.label]
      exact EOn
    by_cases h : a.len=(n+1)/4
    · have raw := chord_regular_arcs_near_generic P odd hn phaseOrder phaseAbove phaseDot3
        a.a a.b a.ne E con z x y zE xE yE On EReg
      rw [←a.label] at raw
      simpa only [c,quarterCap,h,ite_true] using raw
    · have Dot2 := Std.lt_trans phaseDot3 (phaseOrder 2 3 (by decide) (by omega))
      have hnlen : 2*a.len<n := by have := a.bound; omega
      have shiftEq := congrArg Fin.val (shifted_finChordDiff a.b a.a)
      change (a.a.val+(finChordDiff a.b a.a).val)%n=a.b.val at shiftEq
      have hdif := (finChordDiff a.b a.a).isLt
      have abnd := a.a.isLt
      have dbl (j : Nat) (jl : j<n) := mod_lt_double_cases (a.a.val+j) n (by omega)
      have d₁ := dbl _ hdif
      have d₂ := dbl a.len (by omega)
      rw [shiftEq] at d₁
      rw [a.step] at d₂
      have hlen : (finChordDiff a.b a.a).val=a.len := by omega
      have raw := chord_regular_arcs_near_two_of_not_quarter P odd hn phaseOrder phaseAbove Dot2
        a.a a.b a.ne a.len hlen hnlen h E con z x y zE xE yE On EReg
      rw [←a.label] at raw
      simpa only [c,quarterCap,h,ite_false] using raw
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

#print axioms shared_arc_at_fixed_slot_eligible_quarter
end GeneralOddShell.QuarterGapPilot
