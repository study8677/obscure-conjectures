import AWGNEighteenthThreeCoverThreeHistoryReduction
import AWGNEighteenthThreeHistorySolve
import AWGNDependentFamilySubtargetEnergy
import AWGNOneMacroHistoryEnergyAnyResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum OriginData IndexedRank VectorBlock orthogBlocks)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 8000000 in
theorem nineteenth_three_cover_rank_three_energy_d18 {r : Nat}
    (K : R) (hk : 0≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    {V : Fin (r+r+15)→Fin (r+17)→R} {L : List (VectorBlock R (r+17))}
    {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange (r+r+15))) (ho : L.Pairwise orthogBlocks)
    (reg : C.regularBlocks=[])
    (Z : Nat→Fin (r+r+15)→Fin (r+17)→R) (hZ : ∀ i j,RealConverges (fun t=>Z t i j) (V i j))
    (U : Nat→R) (Up : ∀ t,0<U t)
    {ω : CentroidBlock (r+r+15)→R} {v : CentroidBlock (r+r+15)→Fin (r+17)→R}
    {h f : Nat} (key : f+h-9=r-2) (σ : Nat→Nat) (ss : StrictSteps σ)
    (B : LowFamilyLabelsAnyResidual (n:=r+8) (f:=f) (zdim:=9) (centroidBlocks C) ω v h)
    (P : VariableSimplexFrameAnyResidual (n:=r+8) (zdim:=9) (fun D=>D∈centroidBlocks C)
      (fun t=>centroidCodeScaled Z U (σ t)) (fun t=>(1:R)/U (σ t)) K B.A ω v B.l)
    (ha : B.a=3) (hq : B.q=3) (cap : B.b≤5) (pairs : ∀ i,B.k i=1)
    (yL : ∀ i j,RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (v (B.F i) j/ω (B.F i))) :
    ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t))) := by
  let y := fun i j=>v (B.F i) j/ω (B.F i)
  have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
  have hh : h=6+B.b := by have q:=B.height_count;omega
  have target : 2+f-(5-B.b)=r-2 := by omega
  let ix : Fin B.q := ⟨0,by omega⟩
  let α : Fin (B.k ix+1)→R := fun j=>if j=0 then 1 else 0
  have αp j : 0≤α j := by dsimp [α];split <;> grind only
  have αm : AwgnFieldProjection.finSum α=1 := by
    unfold α
    rw [AwgnFieldProjection.finSum_single (fun _=>1)]
  have lift (x : OneMacroTerminalAnyResidual (n:=r+8) (zdim:=9) (centroidBlocks C) (fun t=>centroidCodeScaled Z U (σ t)) B.F (2+f-(5-B.b))) :
      ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t))) := by
    obtain ⟨τ,_ts,e⟩ := one_macro_terminal_tangent_energyAnyResidual (n:=r+8) (zdim:=9) C full reg ho
      (fun t=>Z (σ t)) (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t))
      (B.A ix) B.F (B.am ix) B.fm (fun i j=>Ne.symm (B.fa j ix i)) B.fi (fun _=>α) (fun _=>αp) (fun _=>αm)
      φ hφ0 hφ1 x
    exact ⟨τ,by simpa only [target] using e⟩
  have lift2 (x : Nonempty (TwoMacroSubtargetWitness (centroidBlocks C) (fun t=>centroidCodeScaled Z U (σ t)) B.F (2+f-(5-B.b)))) :
      ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t))) := by
    obtain ⟨term⟩ := x
    obtain ⟨τ,_ts,e⟩ := TwoMacroSubtargetWitness.tangent_energy C full reg ho (fun t=>Z (σ t))
        (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.F B.fm B.fi term φ hφ0 hφ1
    exact ⟨τ,by simpa only [target] using e⟩
  have out : TwoHistoryGuardOutcome_d18 (P.guardContext_d18 y hk sp yL) (5-B.b) := by
    rcases B.three_cover_three_history_reduction_d18 hq pairs ha cap P hk sp y yL with h|⟨_,_,i,iz,⟨S⟩⟩
    · exact h
    · have h := S.solve_d18 i iz (by omega : 0<6-B.b)
      simpa only [show 6-B.b-1=5-B.b by omega] using h
  rcases out with ⟨g,gp,⟨many⟩⟩|two|one
  · have e := dependent_family_subtarget_energy many.arity (by omega) C full reg ho
      (fun t=>Z (σ (many.σ t)))
      (fun i j=>limit_along_strict_steps _ _ (limit_along_strict_steps _ _ (hZ i j) σ ss) many.σ many.ss)
      (fun t=>U (σ (many.σ t))) many.A B.F many.ag B.fm many.af many.aa B.fi many.α many.ap many.am φ hφ0 hφ1 many.edges
    exact ⟨many.σ,by simpa only [target] using e⟩
  · exact lift2 two
  · exact lift one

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
