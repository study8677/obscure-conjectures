import AWGNTwelfthPureTripleLoneSpareTerminal
import AWGNTwelfthLoneGuardInitialOnlyPurePending
import AWGNTwelfthLoneGuardHistoricalTripleTerminal
import AWGNTwelfthLoneGuardInitialDispatch
import AWGNTwelfthLoneGuardFourCircuitDispatch
import AWGNTwelfthLoneGuardTriangleDispatch
import AWGNTwelfthLoneGuardActivatedPairDispatch
import AWGNTwelfthRankThreeMixedPairCircuit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent joinVectors)

set_option maxHeartbeats 23000000 in
theorem TenthLowFamilyLabelsSixResidual.rank_three_lone_guard_only_initial_opposed_pending {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h)
    (ha : B.a=3) (hq : B.q=3) (hb : B.b=1) (cnt : base.length=7+f)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (dep : B.dependent P) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (y : Fin f→Fin (n+6)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    OneMacroTerminalSixResidual base Z B.F (f+1) ∨ Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨
    Nonempty (ThreeGroupSizedSubtargetWitness (fun D=>D∈base) Z B.F (f+1)) ∨ B.opposed_two_macros P := by
  rcases B.rank_three_lone_guard_initial_only_pure_pending ha hq hb cnt P dep K0 sp y yl with one|two|three|old|pure
  · exact Or.inl one
  · exact Or.inr (Or.inl two)
  · exact Or.inr (Or.inr (Or.inl three))
  · exact Or.inr (Or.inr (Or.inr old))
  · obtain ⟨I,c,Ii,Iz,cp,cz,_basis⟩ := pure
    let g : Fin B.b := ⟨0,by omega⟩
    have cnt' : base.length=6+B.b+f := by rw [cnt,hb]
    have rank := B.rank_three_count_from_six_and_guards cnt' (I 0) (I 1) (I 2)
      (fun e=>(by decide : (0:Fin 3)≠1) (Ii e))
      (fun e=>(by decide : (0:Fin 3)≠2) (Ii e))
      (fun e=>(by decide : (1:Fin 3)≠2) (Ii e))
    exact Or.inl (B.rank_three_pure_triple_with_lone_spare_terminal P I Ii Iz c cp cz rank g K0 sp y yl)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
