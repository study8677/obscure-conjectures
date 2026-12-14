import PhysicalGridBound1155
import ShellNecessity1155

namespace Recovery1155
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 4500000

theorem normalized_1155_shell_candidate_sound (P : Polygon 1155)
    (S : Covers N1155.seedBox (P.gen.scalePow (N1155.seedScale:R)))
    (phaseStrict : ∀ j<1155,(phaseHighBox (j+1)).x.hi<(phaseHighBox j).x.lo)
    (phaseY : ∀ j,0<j→j<1155→0<(phaseHighBox j).y.lo)
    (d e i : Nat) (dp : 0<d) (de : d≤e) (eb : e≤577) (ib : i<shellSlots1155 d e)
    (u : Cut) (cert : rootCutOK d e u=true)
    (E : PlaneSet) (con : Connected E) (p q z : Point R) (pq : p≠q)
    (pE : BoxClosure E p) (qE : BoxClosure E q) (zE : E z)
    (ereg : ∀ w,E w→regular P.carriers P.marks w) :
    let k := shellStart1155 d e i
    let A := P.chord 0 ⟨d,by omega⟩ (by intro x;have f := congrArg Fin.val x;change 0=d at f;omega)
    let B := P.chord ⟨k,by unfold k shellStart1155 unphase;omega⟩ ⟨(k+e)%1155,by omega⟩
      (by intro x;have f := congrArg Fin.val x;change k=(k+e)%1155 at f;unfold k shellStart1155 unphase at f;omega)
    A≠B→A.has p→A.has q→B.has p→B.has q→(∀ w,E w→A.has w)→
    (cutL u≤i∧i<cutM u) ∨ (cutK u≤i∧i<cutH u) := by
  dsimp only
  intro ne ap aq bp bq eA
  let r := 2*(phaseValue P.gen d).y
  let s := 2*(phaseValue P.gen e).y
  let k := shellStart1155 d e i
  have rp : 0≤r := by have H := phase_mark_above1155 P S phaseY d dp (by omega);dsimp [r];grind only
  have sp : 0≤s := by have H := phase_mark_above1155 P S phaseY e (by omega) (by omega);dsimp [s];grind only
  have R1 := chord_radius_phase1155 P d
  have R2 := chord_radius_shift1155 P k e
  have W := chord_regular_arcs_near1155 P S phaseStrict phaseY 0 ⟨d,by omega⟩ _ E con z p q zE pE qE eA ereg
  obtain ⟨L,H,G⟩ := two_circle_shell_necessary1155 _ _ ne p q pq ap aq bp bq r s _ rp sp R1 R2 W
  have cD := center_distance_shell1155 P d e i (by omega) eb ib
  let A0 := Point.one.add (P.gen.cpow d)
  let B0 := (P.gen.cpow k).add (P.gen.cpow ((k+e)%1155))
  change (s-r)*(s-r)≤(B0.sub A0).normSq at L
  change (B0.sub A0).normSq≤(s+r)*(s+r) at H
  change shellGap1155 (B0.sub A0).normSq (r*r) (s*s) ((1-(phaseValue P.gen 3).x)/2)≤0 at G
  change (B0.sub A0).normSq=_ at cD
  rw [cD] at L H G
  exact root_cut_sound1155 P.gen S phaseStrict d e i u ib cert L H G

#print axioms normalized_1155_shell_candidate_sound
end Recovery1155
