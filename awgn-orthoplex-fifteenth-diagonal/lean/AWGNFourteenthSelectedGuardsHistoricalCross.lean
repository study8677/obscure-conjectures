import AWGNFourteenthLowSomeGuardsInitialActivation
import AWGNFourteenthGuardTriangleHistoricalCross
import AWGNFourteenthBothGuardsSecondaryPlane

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors finSum)
open AwgnBisection (StrictSteps)

theorem FourteenthLowFamilyLabelsSevenResidual.selected_guards_historical_cross {m n f h a e b : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i : Fin B.q) (G : Fin b→Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (iz : (P.cov i).pk.weight=0) (r : Fin b→R) (rp : ∀ a,0<r a)
    (bal : (P.cov i).pk.val=(fun j=> -(coordinates (fun a=>v (B.D (G a))) r j)))
    {A : Fin a→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (si : ∀ u k,B.A i u≠A k) (sd : ∀ u k,B.D (G u)≠A k) (sp : ∀ t,0<s t) :
    ∀ u,dot (B.activatesSomeProbes i G u) X.val=0 := by
  let τ := fun t=>L.σ (σ t)
  have ts := strict_steps_compose_sequences L.σ σ L.ss ss
  let p := (P.cov i).pk
  have same : p.val=(fun j=> -((1:R)*(-p.val j))) := by funext j;grind only
  let sponsor := (HistoricalGuardSponsor.ofCover p (B.am i) sp
        (fun j=> -p.val j) (1:R) (by grind only) iz same).along τ ts
  have pol : dot p.val X.val≤0 := X.polarOfDisjointCompactSponsor sp p.val sponsor si
  let U : Fin (b+1)→Fin (n+7)→R := Fin.cases p.val (fun q=>v (B.D (G q)))
  let c : Fin (b+1)→R := Fin.cases 1 r
  have cp q : 0<c q := Fin.cases (motive:=fun q=>0<c q) (by change (0:R)<1;grind only) rp q
  have cz : coordinates U c=(fun _=>0) := by
    funext u
    simp only [coordinates,AwgnFieldProjection.finSum_succ,U,c,Fin.cases_zero,Fin.cases_succ,Lean.Grind.Semiring.one_mul]
    have eq := congrFun bal u
    change p.val u= -(finSum (fun q=>r q*v (B.D (G q)) u)) at eq
    grind only
  have Uo q : dot (U q) X.val=0 :=
    positive_dependency_polar_is_orthogonal U c cp cz X.val
      (Fin.cases (motive:=fun q=>dot (U q) X.val≤0) pol (fun q=>X.polar _ (B.dm (G q)) (sd q) (B.dz (G q)))) q
  have tail := X.orthogonalPositiveCore (B.A i) (B.am i) (B.az i) si (B.l i) (B.lp i) (B.lz i)
  intro q
  exact Fin.addCases (motive:=fun q=>dot (B.activatesSomeProbes i G q) X.val=0)
    (fun q=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_left] using tail q.succ)
    (fun q=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_right,U,Fin.cases_succ] using Uo q.succ) q

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
