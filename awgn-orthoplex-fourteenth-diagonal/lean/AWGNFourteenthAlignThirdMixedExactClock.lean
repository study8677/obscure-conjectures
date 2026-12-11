import AWGNFourteenthAlignedDisjointGuardActivationSevenResidual
import AWGNRetainedHistoryTransportExact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 16000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.align_third_mixed_on_exact_clock
    {m n f h a b e u : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (c i : Fin B.q) (ci : c≠i) (d : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (cz : (P.cov c).pk.weight=0) (r : R) (rp : 0<r)
    (opp : ∀ j,(P.cov c).pk.val j+r*v (B.D d) j=0)
    {A : Fin a→CentroidBlock m} {M : Fin b→CentroidBlock m}
    {E : Fin e→Fin (n+7)→R} {D : Fin u→Fin (n+7)→R}
    (La : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (Ra : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame M D)
    (time : ∀ t,Ra.σ t=La.σ t) (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn La P.W0 ω v σ)
    (Y : HistoricalCompactOn (Ra.withExactScheduleSix La.σ time) P.W0 ω v σ) :
    ∃ (S : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
          (B.activatesOneSites c d) (B.activatesOneProbes c d))
      (L' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
      (R' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame M D)
      (tc : ∀ t,L'.σ t=S.σ t) (td : ∀ t,R'.σ t=S.σ t)
      (δ : Nat→Nat) (_ds : StrictSteps δ)
      (_O : HistoricalCompactOn S P.W0 ω v δ)
      (X' : HistoricalCompactOn (L'.withExactScheduleSix S.σ tc) P.W0 ω v δ)
      (Y' : HistoricalCompactOn (R'.withExactScheduleSix S.σ td) P.W0 ω v δ),
        X'.val=X.val ∧ X'.weight=X.weight ∧ Y'.val=Y.val ∧ Y'.weight=Y.weight := by
  let φ := fun t=>La.σ (σ t)
  have fs := strict_steps_compose_sequences La.σ σ La.ss ss
  let P' := P.rebase φ fs
  obtain ⟨T⟩ := B.low_one_guard_initial_activation c i ci d P' cz r rp opp K0 (fun t=>sp (φ t)) y
    (fun a j=>limit_along_strict_steps _ _ (yl a j) φ fs)
  let S := T.stage.unbaseSevenResidual (fr:=P.frame) φ fs
  let R0 := Ra.withExactScheduleSix La.σ time
  let τ := T.stage.σ
  have ts : StrictSteps τ := T.stage.ss
  have tm t : S.σ t=La.σ (σ (τ t)) := rfl
  have tn t : S.σ t=R0.σ (σ (τ t)) := rfl
  let L' := La.alongSixResidual (fun t=>σ (τ t)) (strict_steps_compose_sequences σ τ ss ts)
  let R' := R0.alongSixResidual (fun t=>σ (τ t)) (strict_steps_compose_sequences σ τ ss ts)
  have tc t : L'.σ t=S.σ t := rfl
  have td t : R'.σ t=S.σ t := rfl
  obtain ⟨δ,ds,⟨O⟩⟩ := S.compactOn_some P.WL T.mem T.inj sp ω v P.iw P.iv
  obtain ⟨X',xv,xw⟩ := X.alignRetainedAfterExactStage S La τ ss ts tm δ ds
  obtain ⟨Y',yv,yw⟩ := Y.alignRetainedAfterExactStage S R0 τ ss ts tn δ ds
  exact ⟨S,L',R',tc,td,δ,ds,O,X',Y',xv,xw,yv,yw⟩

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
