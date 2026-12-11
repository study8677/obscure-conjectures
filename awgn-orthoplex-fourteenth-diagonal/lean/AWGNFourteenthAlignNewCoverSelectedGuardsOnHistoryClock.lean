import AWGNFourteenthAlignedDisjointGuardActivationSevenResidual
import AWGNFourteenthLowSomeGuardsInitialActivation
import AWGNRetainedHistoryTransportExact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 16000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.align_new_cover_selected_guards_on_history_clock
    {m n f h a e r : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (c i : Fin B.q) (ci : c≠i) (D : Fin r→Fin B.b) (Di : Function.Injective D)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (cz : (P.cov c).pk.weight=0) (r' : Fin r→R) (rp : ∀ d,0<r' d)
    (opp : (P.cov c).pk.val=(fun j=> -(AwgnFieldProjection.coordinates (fun d=>v (B.D (D d))) r' j)))
    (cj : ∀ d,AwgnFieldProjection.dot (v (B.D (D d))) (P.cov i).pk.val=0)
    (dy : ∀ d j,AwgnFieldProjection.dot (v (B.D (D d))) (y j)=0)
    {A : Fin a→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (La : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn La P.W0 ω v σ) :
    ∃ (S : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
          (B.activatesSomeSites c D) (B.activatesSomeProbes c D))
      (L' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
      (tc : ∀ t,L'.σ t=S.σ t) (δ : Nat→Nat) (_ds : StrictSteps δ)
      (_O : HistoricalCompactOn S P.W0 ω v δ)
      (X' : HistoricalCompactOn (L'.withExactScheduleSix S.σ tc) P.W0 ω v δ),
        X'.val=X.val ∧ X'.weight=X.weight := by
  let φ := fun t=>La.σ (σ t)
  have fs := strict_steps_compose_sequences La.σ σ La.ss ss
  let P' := P.rebase φ fs
  obtain ⟨T⟩ := B.low_some_guards_initial_activation c i ci D Di P' cz r' rp opp cj K0 (fun t=>sp (φ t)) y
    (fun a j=>limit_along_strict_steps _ _ (yl a j) φ fs) dy
  let S := T.stage.unbaseSevenResidual (fr:=P.frame) φ fs
  let τ := T.stage.σ
  have ts : StrictSteps τ := T.stage.ss
  have tm t : S.σ t=La.σ (σ (τ t)) := rfl
  let L' := La.alongSixResidual (fun t=>σ (τ t)) (strict_steps_compose_sequences σ τ ss ts)
  have tc t : L'.σ t=S.σ t := rfl
  obtain ⟨δ,ds,⟨O⟩⟩ := S.compactOn_some P.WL T.mem T.inj sp ω v P.iw P.iv
  obtain ⟨X',xv,xw⟩ := X.alignRetainedAfterExactStage S La τ ss ts tm δ ds
  exact ⟨S,L',tc,δ,ds,O,X',xv,xw⟩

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
