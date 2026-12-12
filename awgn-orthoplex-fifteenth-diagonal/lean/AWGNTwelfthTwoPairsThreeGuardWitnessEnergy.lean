import AWGNThreeGroupSizedSubtargetWitness
import AWGNTwelfthTwoPairsThreeGuardsOnlyOneConsumed
import AWGNTwelfthRankThreeOneGuardTripleEnergy
import AWGNTwelfthLoneGuardTriangleDispatch
import AWGNOneMacroHistoryEnergySixResidual
import AWGNTwelfthRankThreeOneGuardTripleTerminal
import AWGNCodimTwoThreeDivergenceRoutes
import AWGNTwelfthRankThreeTwoGuardsAfterOpposed
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 1300000 in
theorem TenthLowFamilyLabelsSixResidual.two_pairs_three_guard_witness_energy {m n f h : Nat}
    {V : Fin m→Fin (n+6)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+6)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (K : R)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) (centroidBlocks C) ω v h)
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈centroidBlocks C)
      (centroidCodeScaled X T) (fun t=>(1:R)/T t) K B.A ω v B.l)
    (out : OneMacroTerminalSixResidual (centroidBlocks C) (centroidCodeScaled X T) B.F (f+1) ∨
      Nonempty (TwoMacroSubtargetWitness (centroidBlocks C) (centroidCodeScaled X T) B.F (f+1)) ∨
      (∃ g : Nat,0<g ∧ Nonempty (DependentSizedSubtargetWitness g (fun D=>D∈centroidBlocks C) (centroidCodeScaled X T) B.F (f+1))))
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a) :
    (∃ τ : Nat→Nat, StrictSteps τ ∧ ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((f+1:Nat):R))*(((f+1:Nat):R))-((f+1:Nat):R))-ε≤
        orderedTangentEnergy φ (T (τ t)*T (τ t)) (X (τ t))) := by
  classical
  have i : Fin B.q := ⟨0,by have H:=B.multi;omega⟩
  rcases out with one|two|three
  · exact one_macro_terminal_tangent_energySixResidual C full reg ho X hX T (B.A i) B.F
      (B.am i) B.fm (fun i j=>Ne.symm (B.fa j _ i)) B.fi (P.cov i).pk.α
      (fun t u=>le_of_lt ((P.cov i).pk.ap t u)) (P.cov i).pk.am φ φ0 φ1 one
  · obtain ⟨w⟩ := two
    exact TwoMacroSubtargetWitness.tangent_energy C full reg ho X hX T B.F B.fm B.fi w φ φ0 φ1
  · obtain ⟨g,gp,⟨w⟩⟩ := three
    exact ⟨w.σ,w.ss,dependent_family_subtarget_energy w.arity (by omega) C full reg ho
      (fun t=>X (w.σ t)) (fun i j=>limit_along_strict_steps _ _ (hX i j) w.σ w.ss) (fun t=>T (w.σ t))
      w.A B.F w.ag B.fm w.af w.aa B.fi w.α w.ap w.am φ φ0 φ1 w.edges⟩

end AwgnCompletion

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
