import AWGNSampledHistorySponsorExactClock
import AWGNFourteenthRankThreePureThenHeadTwoGuardsLine

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 10000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.pure_guard_historical_cross
    {m n f h a e : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j : Fin B.q) (d : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (H : FourteenthOpposedInitialBlendSevenResidual B i j P y)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (rel : ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a=0)
    (σ : Nat→Nat)
    (X : HistoricalCompactOn ((H.stageAfter sp 0).castSites (by omega :
      (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1)) P.W0 ω v σ)
    (xz : X.weight=0) (u : R) (up : 0<u) (opp : ∀ a,X.val a+u*v (B.D d) a=0)
    {A : Fin a→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (R' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (δ : Nat→Nat) (ds : StrictSteps δ) (Y : HistoricalCompactOn R' P.W0 ω v δ)
    (pa : ∀ u b,B.A i u≠A b) (pb : ∀ u b,B.A j u≠A b) (pd : ∀ b,B.D d≠A b)
    (χ : Nat→Nat) (hs : StrictSteps χ)
    (clk : ∀ t,((H.stageAfter sp 0).castSites (by omega :
      (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1)).σ (σ (χ t))=R'.σ (δ t)) :
    ∀ a,dot (joinVectors (B.opposedProbes i j (P.cov j).pk.val) (fun _ : Fin 1=>v (B.D d)) a) Y.val=0 := by
  have ez := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P R' δ ds Y i j pa pb iz jz r rp rel sp
  have ar : (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1 := by omega
  have old (a : Fin ((B.k i+B.k j+1)+1)) b : B.opposedSites i j (Fin.cast ar.symm a)≠A b :=
    Fin.addCases (motive:=fun u=>B.opposedSites i j u≠A b)
      (fun u=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using pa u b)
      (fun u=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using pb u b) (Fin.cast ar.symm a)
  have dz := Y.noReturnFromHistoryOnExactClock X sp (fun a=>H.mem (Fin.cast ar.symm a)) old χ hs clk
    (v (B.D d)) u up xz (funext (fun a=>awgn_add_eq_zero_negative _ _ (opp a)))
      (Y.polar _ (B.dm d) pd (B.dz d))
  intro a
  exact Fin.addCases
    (motive:=fun a=>dot (joinVectors (B.opposedProbes i j (P.cov j).pk.val) (fun _ : Fin 1=>v (B.D d)) a) Y.val=0)
    (fun a=>by simpa only [joinVectors,Fin.addCases_left] using ez a)
    (fun _=>by simpa only [joinVectors,Fin.addCases_right] using dz) a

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
