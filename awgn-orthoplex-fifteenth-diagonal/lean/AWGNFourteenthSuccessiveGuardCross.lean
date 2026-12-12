import AWGNFourteenthLowOneGuardInitialActivationSevenResidual
import AWGNActivatedHistoryExactSample
import AWGNHistoricalCompactAsGuardSponsor
import AWGNFourteenthAlignedDisjointGuardActivationSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.successive_guard_cross {m n f h a e : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j : Fin B.q) (d l : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (sp : ∀ t,0<s t) {y : Fin f→Fin (n+7)→R}
    (L : LowOneGuardInitialActivationSevenResidual B i j d P y)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L.stage P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (r : R) (rp : 0<r)
    (initial : (P.cov i).pk.val=(fun u=> -(r*v (B.D d) u)))
    (xz : X.weight=0) (c : R) (cp : 0<c) (second : X.val=(fun u=> -(c*v (B.D l) u))) :
    let ρ := fun t=>L.stage.σ (σ t)
    let rs := strict_steps_compose_sequences L.stage.σ σ L.stage.ss ss
    let ps := P.rebase ρ rs
    ∀ {A : Fin a→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
      (G : ActivatedSimplexGuards ps.W (fun t=>Z (ρ t)) ps.o (fun D=>D∈base) (fun t=>s (ρ t))
        K ps.H ps.Q ps.S ps.G ps.frame A E)
      (δ : Nat→Nat) (_ds : StrictSteps δ) (Y : HistoricalCompactOn G ps.W0 ω v δ)
      (_apart : ∀ u v,B.A i u≠A v) (_ds' : ∀ u,B.D d≠A u) (_ls' : ∀ u,B.D l≠A u),
    ∀ u,dot (joinVectors (B.activatesOneProbes i d) (fun _ : Fin 1=>v (B.D l)) u) Y.val=0 := by
  intro ρ rs ps A E G δ ds Y apart ds' ls'
  let xp := X.exactSample ss
  let η := fun t=>G.σ (δ t)
  have es : StrictSteps η := strict_steps_compose_sequences G.σ δ G.ss ds
  let first := HistoricalGuardSponsor.ofCover (ps.cov i).pk (B.am i) (fun t=>sp (ρ t)) (v (B.D d)) r rp iz initial
  let last := xp.asGuardSponsor L.mem (v (B.D l)) c cp xz second
  have sep u a : B.activatesOneSites i d u≠A a :=
    Fin.addCases (motive:=fun u=>B.activatesOneSites i d u≠A a)
      (fun u=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using apart u a)
      (fun _=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using ds' a) u
  have fd := Y.noReturnFromSponsor (fun t=>sp (ρ t)) (v (B.D d)) (first.along η es) apart
    (Y.polar _ (B.dm d) ds' (B.dz d))
  have fl := Y.noReturnFromSponsor (fun t=>sp (ρ t)) (v (B.D l)) (last.along η es) sep
    (Y.polar _ (B.dm l) ls' (B.dz l))
  have tail := Y.orthogonalPositiveCore (B.A i) (B.am i) (B.az i) apart (B.l i) (B.lp i) (B.lz i)
  intro u
  refine Fin.addCases (motive:=fun u=>dot (joinVectors (B.activatesOneProbes i d) (fun _ : Fin 1=>v (B.D l)) u) Y.val=0)
    ?_ (fun _=>by simpa only [joinVectors,Fin.addCases_right] using fl) u
  intro u
  exact Fin.addCases (motive:=fun u=>dot (joinVectors (B.activatesOneProbes i d) (fun _ : Fin 1=>v (B.D l)) (Fin.castAdd 1 u)) Y.val=0)
    (fun u=>by simpa only [joinVectors,Fin.addCases_left,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes] using tail u.succ)
    (fun _=>by simpa only [joinVectors,Fin.addCases_left,Fin.addCases_right,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes] using fd) u

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
