import AWGNSampledHistorySponsorExactClock
import AWGNFourteenthHistoryOneCoverOpposedCoverGuardLineStageExact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 11000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_opposed_cover_ray_cross_exact
    {m n f h a b e h' : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (j : Fin B.q)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (sp : ∀ t,0<s t)
    {A : Fin a→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    {M : Fin b→CentroidBlock m} {F : Fin h'→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (σ : Nat→Nat) (X : HistoricalCompactOn L P.W0 ω v σ)
    (xz : X.weight=0) (jz : (P.cov j).pk.weight=0)
    (u : R) (up : 0<u) (opp : ∀ a,X.val a+u*(P.cov j).pk.val a=0)
    (ag : ∀ a,A a∈base) (oldSep : ∀ a b,A a≠M b) (newSep : ∀ a b,B.A j a≠M b)
    (Stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame M F)
    (δ : Nat→Nat) (ds : StrictSteps δ) (Y : HistoricalCompactOn Stage P.W0 ω v δ)
    (χ : Nat→Nat) (hs : StrictSteps χ)
    (clock : ∀ t,L.σ (σ (χ t))=Stage.σ (δ t)) :
    dot (P.cov j).pk.val Y.val=0 := by
  let τ := fun t=>L.σ (σ t)
  let raw := fun t=>coordinates (fun i=>Z (τ t) (A i)) (L.θ (σ t))
  let rv := fun t=>orthogonalResidual (fun i=>P.W (τ t) (X.block.p i)) (X.block.hp t) (raw t)
  let wt := fun t=>compactSiteWeight (fun _ : Fin 1=>rv t) 0
  have cancel : X.val=(fun a=> -(u*(P.cov j).pk.val a)) :=
    funext (fun a=>awgn_add_eq_zero_negative _ _ (opp a))
  let sponsor := HistoricalGuardSponsor.ofPreparedRay X.block ag (fun t i=>le_of_lt (L.tp (σ t) i))
    (fun t=>L.tm (σ t)) wt (fun _=>le_of_lt (compact_weight_positive _ _))
    (xz ▸ X.limW) (P.cov j).pk.val u up X.val cancel X.limV
  let Statement (seq : Nat→Nat) :=
    ∃ t : HistoricalGuardSponsor (fun t=>P.W (seq t)) (fun t=>Z (seq t)) P.o
      (fun D=>D∈base) (fun t=>s (seq t)) K P.S (P.cov j).pk.val,∀ a b,t.atoms a≠M b
  have init : Statement (fun t=>τ (χ t)) := ⟨sponsor.along χ hs,oldSep⟩
  obtain ⟨pS,psep⟩ : Statement (fun t=>Stage.σ (δ t)) := funext clock ▸ init
  let η := fun t=>Stage.σ (δ t)
  have es := strict_steps_compose_sequences Stage.σ δ Stage.ss ds
  have opp' : (P.cov j).pk.val=(fun a=> -(1* -(P.cov j).pk.val a)) := by funext a;grind only
  let neg := (HistoricalGuardSponsor.ofCover (P.cov j).pk (B.am j) sp
    (fun a=> -(P.cov j).pk.val a) 1 (by grind only) jz opp').along η es
  exact Y.noReturnFromOpposedSponsors sp _ pS neg psep newSep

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
