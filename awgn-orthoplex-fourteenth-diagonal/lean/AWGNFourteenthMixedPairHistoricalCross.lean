import AWGNFourteenthRankFourMixedThenPureRetainedLine

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot joinVectors)
open AwgnBisection (StrictSteps)

theorem FourteenthLowFamilyLabelsSevenResidual.mixed_pair_historical_cross {m n f h a e : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i : Fin B.q) (d : Fin B.b)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0)
    {A : Fin a→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (si : ∀ u k,B.A i u≠A k) (sd : ∀ k,B.D d≠A k)
    (sp : ∀ t,0<s t) :
    ∀ a,dot (B.activatesOneProbes i d a) X.val=0 := by
  let τ := fun t=>L.σ (σ t)
  have ts := strict_steps_compose_sequences L.σ σ L.ss ss
  have cancel : (P.cov i).pk.val=(fun a=> -(u*v (B.D d) a)) :=
    funext (fun a=>awgn_add_eq_zero_negative _ _ (ab a))
  let Q := (HistoricalGuardSponsor.ofCover (P.cov i).pk (B.am i) sp (v (B.D d)) u up iz cancel).along τ ts
  have dz := X.noReturnFromSponsor sp (v (B.D d)) Q si (X.polar _ (B.dm d) sd (B.dz d))
  have ti := X.orthogonalPositiveCore (B.A i) (B.am i) (B.az i) si (B.l i) (B.lp i) (B.lz i)
  intro a
  exact Fin.addCases (motive:=fun a=>dot (B.activatesOneProbes i d a) X.val=0)
    (fun a=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using ti a.succ)
    (fun _=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using dz) a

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
