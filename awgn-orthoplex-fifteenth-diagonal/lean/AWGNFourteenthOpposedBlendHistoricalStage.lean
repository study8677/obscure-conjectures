import AWGNFourteenthLowOpposedInitialBlendSevenResidual
import AWGNNestedSharpFromActualRate
import AWGNOpposedHistoricalSponsorsNoReturn

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors)
open AwgnBisection (StrictSteps)

noncomputable def FourteenthOpposedInitialBlendSevenResidual.stageAfter
    {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h}
    {i j : Fin B.q} {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : FourteenthOpposedInitialBlendSevenResidual B i j P y) (sp : ∀ t,0<s t) (J' : Nat) :
    ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
      (B.opposedSites i j) (B.opposedProbes i j (P.cov j).pk.val) := by
  let θ := fun t=>H.α (t+J')
  have ds : StrictSteps (fun t=>t+J') := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J'
  let T := fun (p : Nat→R) (r : R) (h : RealConverges p r)=>limit_along_strict_steps p r h (fun t=>t+J') ds
  let τ := fun t=>t+J'+H.J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (ds t) H.J
  refine ⟨τ,ts,θ,(fun t a=>H.pos (t+J') a),(fun t=>H.mass (t+J')),(fun a b=>T _ _ (H.rate a b)),
    (fun t a=>H.probe (t+J') a), (fun t=>H.g (t+J')), (fun t=>H.gp (t+J')),
    (fun a=>T _ _ (H.van a)), (fun a=>T _ _ (H.room a)), ?_, (fun t=>H.Cal (t+J')),
    (fun a b=>T _ _ (H.cL a b)), ?_⟩
  · intro a b ne
    apply Or.inr
    apply directed_sharp_gauges_of_exact_rate _ _ _ _ (fun t=>sp (τ t)) (fun t=>H.pos (t+J') a) (fun t=>H.pos (t+J') b)
    simpa only [zeroSelfDeficit,ne,ite_false] using T _ _ (H.rate a b)
  · intro a b
    obtain ⟨C,c0,N,Hc⟩ := H.cRoom a b
    exact ⟨C,c0,N,fun t ht=>Hc (t+J') (Nat.le_trans ht (Nat.le_add_right t J'))⟩

set_option maxHeartbeats 9000000 in
theorem historical_compact_orthogonal_to_opposed_simplex_probes_seven
    {m n f h a e : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    {A : Fin a→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (i j : Fin B.q) (si : ∀ u a,B.A i u≠A a) (sj : ∀ u a,B.A j u≠A a)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (opp : ∀ u,(P.cov i).pk.val u+r*(P.cov j).pk.val u=0)
    (sp : ∀ t,0<s t) :
    ∀ a,dot (B.opposedProbes i j (P.cov j).pk.val a) X.val=0 := by
  let ρ := fun t=>L.σ (σ t)
  have rs := strict_steps_compose_sequences L.σ σ L.ss ss
  let q := (P.cov j).pk.val
  have old : (P.cov i).pk.val=(fun u=> -(r*q u)) := funext (fun u=>awgn_add_eq_zero_negative _ _ (opp u))
  have rad : q=(fun a=> -(1* -q a)) := by funext a;grind only
  let plus := (HistoricalGuardSponsor.ofCover (P.cov i).pk (B.am i) sp q r rp iz old).along ρ rs
  let minus := (HistoricalGuardSponsor.ofCover (P.cov j).pk (B.am j) sp (fun u=> -q u) 1 (by grind only) jz rad).along ρ rs
  have qZ : dot q X.val=0 := X.noReturnFromOpposedSponsors sp q plus minus si sj
  have ortI := X.orthogonalPositiveCore (B.A i) (B.am i) (B.az i) si (B.l i) (B.lp i) (B.lz i)
  have ortJ := X.orthogonalPositiveCore (B.A j) (B.am j) (B.az j) sj (B.l j) (B.lp j) (B.lz j)
  intro a
  refine Fin.cases (motive:=fun a=>dot (B.opposedProbes i j q a) X.val=0) qZ ?_ a
  intro a
  refine Fin.addCases (motive:=fun a=>dot (B.opposedProbes i j q a.succ) X.val=0) ?_ ?_ a
  · intro u;simpa only [FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using ortI u.succ
  · intro u;simpa only [FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using ortJ u.succ

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
