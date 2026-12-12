import AWGNFourteenthPureTriangleCalibratedStageCross
import AWGNFourteenthGuardTriangleHistoricalCross

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)
open AwgnBisection (StrictSteps)

theorem FourteenthLowFamilyLabelsSevenResidual.pure_triangle_historical_sponsor_cross {m n f h a e : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (I : Fin 3→Fin B.q) (Iz : ∀ i,(P.cov (I i)).pk.weight=0)
    (c : Fin 3→R) (cp : ∀ i,0<c i) (cz : coordinates (fun i=>(P.cov (I i)).pk.val) c=(fun _=>0))
    {A : Fin a→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (dis : ∀ i u k,B.A (I i) u≠A k) (sp : ∀ t,0<s t) :
    (∀ i,dot (P.cov (I i)).pk.val X.val=0) ∧
    (∀ i u,dot (v (B.A (I i) u)) X.val=0) := by
  let τ := fun t=>L.σ (σ t)
  have ts := strict_steps_compose_sequences L.σ σ L.ss ss
  let p := fun k=>(P.cov (I k)).pk
  have pol k : dot (p k).val X.val≤0 := by
    have same : (p k).val=(fun j=> -((1:R)*(-(p k).val j))) := by funext j;grind only
    let sponsor := (HistoricalGuardSponsor.ofCover (p k) (B.am (I k)) sp
          (fun j=> -(p k).val j) (1:R) (by grind only) (Iz k) same).along τ ts
    exact X.polarOfDisjointCompactSponsor sp (p k).val sponsor (dis k)
  exact ⟨positive_dependency_polar_is_orthogonal (fun i=>(p i).val) c cp cz X.val pol,
    fun i=>X.orthogonalPositiveCore _ (B.am (I i)) (B.az (I i)) (dis i) (B.l (I i)) (B.lp (I i)) (B.lz (I i))⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
