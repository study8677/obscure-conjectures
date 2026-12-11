import AWGNPreparedGuardSponsorRay

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

theorem HistoricalCompactOn.noReturnFromHistoryOnExactClock {m n d a b e h : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {U : Fin b→CentroidBlock m}
    {E : Fin e→Fin d→R} {F : Fin h→Fin d→R}
    {L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {L' : ActivatedSimplexGuards W Z o good s K H Q S G fr U F}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    {σ δ : Nat→Nat}
    (Y : HistoricalCompactOn L' W0 ω v δ) (X : HistoricalCompactOn L W0 ω v σ)
    (sp : ∀ t,0<s t) (ag : ∀ j,good (A j)) (dis : ∀ a b,A a≠U b)
    (χ : Nat→Nat) (hs : StrictSteps χ) (clk : ∀ t,L.σ (σ (χ t))=L'.σ (δ t))
    (D : Fin d→R) (c : R) (cp : 0<c) (xz : X.weight=0)
    (eq : X.val=(fun j=> -(c*D j))) (pol : dot D Y.val≤0) :
    dot D Y.val=0 := by
  let τ := fun t=>L.σ (σ t)
  let raw := fun t=>coordinates (fun a=>Z (τ t) (A a)) (L.θ (σ t))
  let val := fun t=>orthogonalResidual (fun j=>W (τ t) (X.block.p j)) (X.block.hp t) (raw t)
  let wt := fun t=>compactSiteWeight (fun _ : Fin 1=>val t) 0
  let S0 := HistoricalGuardSponsor.ofPreparedRay X.block ag (fun t u=>le_of_lt (L.tp (σ t) u))
    (fun t=>L.tm (σ t)) wt (fun _=>le_of_lt (compact_weight_positive _ _)) (xz ▸ X.limW)
    D c cp X.val eq X.limV
  let Packet (seq : Nat→Nat) := ∃ T : HistoricalGuardSponsor (fun t=>W (seq t)) (fun t=>Z (seq t))
    o good (fun t=>s (seq t)) K S D,∀ a b,T.atoms a≠U b
  have old : Packet (fun t=>τ (χ t)) := ⟨S0.along χ hs,dis⟩
  obtain ⟨T,td⟩ : Packet (fun t=>L'.σ (δ t)) := (funext clk) ▸ old
  exact Y.noReturnFromSponsor sp D T td pol

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
