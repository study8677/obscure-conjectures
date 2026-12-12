import AWGNFullGuardDuoSolve
import AWGNTwelfthTwoPairsThreeGuardWitnessEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 7000000 in
theorem TenthLowFamilyLabelsSixResidual.height_eight_two_macro_energy {m n f h : Nat}
    {V : Fin m→Fin (n+6)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+6)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R) (Tp : ∀ t,0<T t)
    (K : R) (K0 : 0≤K)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) (centroidBlocks C) ω v h) (hq : B.q=2) (hh : h=8)
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈centroidBlocks C)
      (centroidCodeScaled X T) (fun t=>(1:R)/T t) K B.A ω v B.l)
    (y : Fin f→Fin (n+6)→R) (yl : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (B.F i) j) (y i j))
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a) :
    ∃ τ : Nat→Nat, StrictSteps τ ∧ ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((f+2:Nat):R))*(((f+2:Nat):R))-((f+2:Nat):R))-ε≤
        orderedTangentEnergy φ (T (τ t)*T (τ t)) (X (τ t)) := by
  have sp t : 0<(1:R)/T t := inverse_positive_of_positive _ (Tp t)
  let state := B.fullGuardDuoEntry hq hh P K0 sp y yl
  obtain ⟨g,gp,⟨w⟩⟩ := state.solve P.WL K0 sp P.iw P.iv B.fm B.fi yl
  exact ⟨w.σ,w.ss,dependent_family_subtarget_energy w.arity (by omega) C full reg ho
    (fun t=>X (w.σ t)) (fun i j=>limit_along_strict_steps _ _ (hX i j) w.σ w.ss) (fun t=>T (w.σ t))
    w.A B.F w.ag B.fm w.af w.aa B.fi w.α w.ap w.am φ φ0 φ1 w.edges⟩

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
