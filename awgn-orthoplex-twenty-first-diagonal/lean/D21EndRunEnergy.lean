import D21TerminalSettledPairs
import D21TerminalWeightedEnergy
import D21TerminalEnergyLimit

namespace AwgnD21.EndRunEnergy
open AwgnCompletion
open AwgnFieldProjection
open AwgnD21.StageState
open AwgnD21.ReachableRun
open AwgnD21.GuardTransport
open AwgnD21.ProjectionTailData
open AwgnD21.TerminalSettledPairs
open AwgnD21.TerminalWeightedEnergy
open AwgnD21.TerminalEnergyLimit
open AwgnD21.TerminalPairLift
open AwgnD21.Subsequence
open AwgnD21.Frame
open Lean.Grind.OrderedRing

local notation "R" => RatCompletion

/-- Conclude the full tangent-energy coefficient on the actual
terminating subsequence. The original affine site weights and the
retuned macro weights are kept separate. -/
theorem end_run_tangent_lower {n m d e axes k : Nat}
    (hk : 1≤k) {P : OriginalFrame R n axes e}
    {W0 : Fin axes → Fin e → R} {N0 : Fin d → Fin e → R}
    {ini : AwgnD21.Activation.Ledger} (Run : EndRun P W0 N0 k ini)
    (dim : axes+d=e) (wi : CoordinateIndependent W0)
    (un : ∀ j,dot (N0 j) (N0 j)=1)
    (ort : ∀ i j,i≠j→dot (N0 i) (N0 j)=0)
    (wo : ∀ i j,dot (W0 i) (N0 j)=0)
    (L : List (CentroidBlock m))
    (sites : (L.flatMap (fun B=>List.ofFn B.ix)).Nodup)
    (label : Fin n → CentroidBlock m) (inj : Function.Injective label) (listed : ∀ j,label j∈L)
    (X : Nat → Fin m → Fin e → R) (T : Nat → R)
    (w : (B : CentroidBlock m) → Nat → Fin (B.n+1) → R)
    (mass : ∀ B∈L,∀ t,finSum (w B t)=1)
    (weight : ∀ η : R,0<η→∃ B,∀ t,B≤t→
      (∀ C∈L,∀ i,0≤w C t i) ∧ (∀ C∈L,∀ D∈L,∀ i j,w C t i*w D t j≤1/4+η))
    (raw : ∀ t i j,dot (P.raw t i) (P.raw t j)=(T t*T t)*dot
      (coordinates (fun a=>X t ((label i).ix a)) (w (label i) t))
      (coordinates (fun a=>X t ((label j).ix a)) (w (label j) t)))
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a) :
    ∀ ε : R,0<ε→∃ B,∀ t,B≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T (Run.σ t)*T (Run.σ t)) (X (Run.σ t)) := by
  obtain ⟨E,count,dup,off,S,good,conv⟩ := settled_raw_edges Run dim wi un ort wo
  let A := Run.terminal
  let K : R := 4*((k:R)*(k:R)-(k:R))
  have K0 : 0≤K := by
    have a := nat_real_nonnegative k
    have b := nat_real_le hk
    have c := mul_nonneg a (show (0:R)≤(k:R)-1 by grind)
    dsimp [K]
    grind
  have ct : K≤8*(E.length:R) := by
    have a := nat_real_le count
    have c := congrArg (fun n : Nat=>(n:R)) (Nat.sub_add_cancel hk)
    rw [natr_add] at c
    rw [natr_mul,natr_mul] at a
    change ((k-1:Nat):R)+1=(k:R) at c
    change (k:R)*((k-1:Nat):R)≤2*(E.length:R) at a
    have q := mul_le_mul_of_nonneg_left a (show (0:R)≤4 by grind)
    dsimp [K]
    grind only
  apply terminal_energy_eventual E _ _ K K0 ct S good conv
  intro η ep
  obtain ⟨A₀,hA⟩ := weight η ep
  obtain ⟨A₁,hB⟩ := Run.track.wf.common_tail
  refine ⟨max A₀ A₁,fun t ht=>?_⟩
  have hh := hA (Run.σ t) (Nat.le_trans (by omega : A₀≤t) (ge_id Run.σ Run.strict t))
  have H := hB t (by omega)
  have c0 : (0:R)≤1/4+η := by grind
  exact lift_terminal_energy A.owner (A.weight t) (fun i=>Std.le_of_lt ((H.1 i).1)) H.2.2.1 E dup off
    L sites label inj listed (X (Run.σ t)) (P.raw (Run.σ t)) (T (Run.σ t)*T (Run.σ t)) (1/4+η)
    c0 (fun B=>w B (Run.σ t)) hh.1 (fun B hm=>mass B hm (Run.σ t)) hh.2 (raw (Run.σ t)) φ φ0 φ1

end AwgnD21.EndRunEnergy
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local assumption: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected dependency {ax} in {name}"
      n := n + 1
  logInfo m!"audited {n} local declarations"
