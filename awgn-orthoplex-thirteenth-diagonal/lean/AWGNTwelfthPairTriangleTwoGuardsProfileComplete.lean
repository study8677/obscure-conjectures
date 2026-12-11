import AWGNTwelfthTwoMacroTwoGuardOnlyRetainedTriangle
import AWGNTwelfthSecondaryRetainedTriangleTriple
import AWGNTwelfthSecondaryRetainedTriangleSpare

namespace AwgnCompletion
local notation "R" => RatCompletion

set_option maxHeartbeats 12000000 in
theorem TenthLowFamilyLabelsSixResidual.two_macro_two_guard_height_seven_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (hq : B.q=2) (hb : B.b=2) (hh : h=7)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (dep : B.dependent P) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (y : Fin f→Fin (n+6)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    OneMacroTerminalSixResidual base Z B.F (f+1) ∨ Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨
    Nonempty (ThreeGroupSizedSubtargetWitness (fun D=>D∈base) Z B.F (f+1)) := by
  rcases B.two_macro_two_guards_only_retained_triangle_pending hq hb hh P dep K0 sp y yl with one|two|three|pending
  · exact Or.inl one
  · exact Or.inr (Or.inl two)
  · exact Or.inr (Or.inr three)
  obtain ⟨i,j,l,d,r,_ij,ld,ip,jt,rp,_iz,op,H,fin⟩ := pending
  have rank : B.k i+B.k j=3 := by omega
  rcases fin with pair|triple
  · exact Or.inl (H.three_tail_secondary_with_retained_triangle_and_spare_terminal rank jt d ld r rp op pair K0 sp yl)
  · exact Or.inl (H.three_tail_secondary_positive_with_retained_triangle_terminal rank jt d ld r rp op triple K0 sp yl)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
