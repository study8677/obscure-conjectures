import QuarterGapChord
import QuarterGapGeometry

namespace GeneralOddShell.QuarterGapPilot
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder
local notation "R" => RatCompletion
attribute [local instance] Ring.intCast
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

theorem chord_regular_arcs_near_two_of_not_quarter {n : Nat} (P : Polygon n)
    (odd : n%2=1) (hn : 6<n)
    (phaseOrder : ∀ i j,i<j→j≤n→(halfVal P j).x<(halfVal P i).x)
    (phaseAbove : ∀ j,0<j→j<n→0<(halfVal P j).y)
    (phaseDot2 : 0<(halfVal P 2).x)
    (a b : Fin n) (ab : a≠b) (d : Nat) (hd : (finChordDiff b a).val=d)
    (short : 2*d<n) (notQuarter : d≠(n+1)/4)
    (E : PlaneSet) (con : Connected E) (z p q : Point R)
    (zE : E z) (pE : BoxClosure E p) (qE : BoxClosure E q)
    (Eon : ∀ x,E x→(P.chord a b ab).has x) (Ereg : ∀ x,E x→regular P.carriers P.marks x) :
    (p.sub q).normSq ≤ (P.chord a b ab).rsq*(2-2*(halfVal P 2).x) := by
  have hrev := reverseChordDiff a b ab
  have zD : 0<d := by
    have hFin := (finChordDiff a b).isLt
    omega
  have z₁ : 4*d+1≠n := by omega
  have z₂ : 4*d≠n+1 := by omega
  obtain ⟨R₁,R₂⟩ := shortChordOmissions P a b ab d hd short
  obtain ⟨A,B⟩ := chord_omitted_residues_not_adjacent zD short z₁ z₂
  have O₁ : (((P.dualPhaseOmissions a b).1%n)+1)%n≠(P.dualPhaseOmissions a b).2%n := by
    rw [R₁,R₂]
    exact A
  have O₂ : (((P.dualPhaseOmissions a b).2%n)+1)%n≠(P.dualPhaseOmissions a b).1%n := by
    rw [R₁,R₂]
    exact B
  exact chord_regular_arcs_near_two_nonadjacent P odd hn phaseOrder phaseAbove phaseDot2
    a b ab O₁ O₂ E con z p q zE pE qE Eon Ereg

#print axioms chord_regular_arcs_near_two_of_not_quarter

end GeneralOddShell.QuarterGapPilot
