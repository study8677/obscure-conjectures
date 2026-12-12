import AWGNSampledHistorySponsorExactClock

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

theorem HistoricalCompactOn.sponsorFromHistoryOnExactClock {m n d a b e h : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {U : Fin b→CentroidBlock m}
    {E : Fin e→Fin d→R} {F : Fin h→Fin d→R}
    {L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {L' : ActivatedSimplexGuards W Z o good s K H Q S G fr U F}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    {σ δ : Nat→Nat}
    (X : HistoricalCompactOn L W0 ω v σ)
    (ag : ∀ j,good (A j)) (dis : ∀ a b,A a≠U b)
    (χ : Nat→Nat) (hs : StrictSteps χ) (clk : ∀ t,L.σ (σ (χ t))=L'.σ (δ t))
    (D : Fin d→R) (c : R) (cp : 0<c) (xz : X.weight=0)
    (eq : X.val=(fun j=> -(c*D j))) :
    ∃ T : HistoricalGuardSponsor (fun t=>W (L'.σ (δ t))) (fun t=>Z (L'.σ (δ t)))
      o good (fun t=>s (L'.σ (δ t))) K S D,∀ a b,T.atoms a≠U b := by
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
  exact ⟨T,td⟩

theorem HistoricalCompactOn.noReturnFromTwoHistoriesOnExactClocks {m n d a b e h a₂ e₂ : Nat}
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
    {A₂ : Fin a₂→CentroidBlock m} {E₂ : Fin e₂→Fin d→R}
    {L₂ : ActivatedSimplexGuards W Z o good s K H Q S G fr A₂ E₂} {σ₂ : Nat→Nat}
    (X₂ : HistoricalCompactOn L₂ W0 ω v σ₂) (ag₂ : ∀ j,good (A₂ j)) (dis₂ : ∀ a b,A₂ a≠U b)
    (χ₂ : Nat→Nat) (hs₂ : StrictSteps χ₂) (clk₂ : ∀ t,L₂.σ (σ₂ (χ₂ t))=L'.σ (δ t))
    (D : Fin d→R) (c c₂ : R) (cp : 0<c) (cp₂ : 0<c₂)
    (xz : X.weight=0) (xz₂ : X₂.weight=0)
    (eq : X.val=(fun j=> -(c*D j))) (eq₂ : X₂.val=(fun j=> -(c₂* -(D j)))) :
    dot D Y.val=0 := by
  obtain ⟨T,td⟩ := HistoricalCompactOn.sponsorFromHistoryOnExactClock (L':=L') (δ:=δ)
    X ag dis χ hs clk D c cp xz eq
  obtain ⟨T₂,td₂⟩ := HistoricalCompactOn.sponsorFromHistoryOnExactClock (L':=L') (δ:=δ)
    X₂ ag₂ dis₂ χ₂ hs₂ clk₂ (fun j=> -(D j)) c₂ cp₂ xz₂ eq₂
  exact Y.noReturnFromOpposedSponsors sp D T T₂ td td₂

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
