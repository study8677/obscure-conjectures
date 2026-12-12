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
theorem TenthLowFamilyLabelsSixResidual.rank_three_lone_guard_initial_only_pure_pending {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h)
    (ha : B.a=3) (hq : B.q=3) (hb : B.b=1) (cnt : base.length=7+f)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (dep : B.dependent P) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (y : Fin f→Fin (n+6)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    OneMacroTerminalSixResidual base Z B.F (f+1) ∨ Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨
    Nonempty (ThreeGroupSizedSubtargetWitness (fun D=>D∈base) Z B.F (f+1)) ∨ B.opposed_two_macros P ∨
    (∃ (I : Fin 3→Fin B.q) (c : Fin 3→R), Function.Injective I ∧ (∀ i,(P.cov (I i)).pk.weight=0) ∧
      (∀ i,0<c i) ∧ coordinates (fun i=>(P.cov (I i)).pk.val) c=(fun _=>0) ∧
      (∀ i,CoordinateIndependent (fun j=>(P.cov (I (omitFamilyIndex i j))).pk.val))) := by
  rcases B.rank_three_lone_guard_initial_dispatch ha hq hb cnt P dep K0 sp y yl with one|two|three|old|pure|hist
  · exact Or.inl one
  · exact Or.inr (Or.inl two)
  · exact Or.inr (Or.inr (Or.inl three))
  · exact Or.inr (Or.inr (Or.inr (Or.inl old)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr pure)))
  · obtain ⟨i,d,r,I,H,R0,rp,iz,opp,ii,ni,rk,tr⟩ := hist
    let col := Fin.natAdd (B.k i) (0:Fin 1)
    have orth u : dot (v (B.D d)) (P.cov (I u)).pk.val=0 := by
      obtain ⟨H'⟩ := B.low_one_guard_initial_activation i (I u) (Ne.symm (ni u)) d P iz r rp opp K0 sp y yl
      simpa only [col,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using H'.pJ col
    exact Or.inl (R0.lone_guard_historical_triple_terminal ii ni rk orth K0 sp yl tr)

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
