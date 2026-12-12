import AWGNStableGroupsAfterPositiveCircuitSponsorsSix
import AWGNFourteenthRankThreeGuardTripleCalibrated

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors finSum)
open AwgnBisection (StrictSteps)

theorem FourteenthLowFamilyLabelsSevenResidual.guard_triangle_historical_cross {m n f h a e : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j : Fin B.q) (d : Fin B.b)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (tri : PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d)))
    {A : Fin a→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (si : ∀ u k,B.A i u≠A k) (sj : ∀ u k,B.A j u≠A k) (sd : ∀ k,B.D d≠A k)
    (sp : ∀ t,0<s t) :
    let Tail := joinVectors (fun u : Fin (B.k i)=>v (B.A i u.succ)) (fun u : Fin (B.k j)=>v (B.A j u.succ))
    let G := Fin.cases (motive:=fun _=>Fin (n+7)→R) (P.cov j).pk.val (Fin.cases (v (B.D d)) Tail)
    ∀ u,dot (G u) X.val=0 := by
  intro Tail G
  let τ := fun t=>L.σ (σ t)
  have ts := strict_steps_compose_sequences L.σ σ L.ss ss
  let p := fun k=>(P.cov k).pk
  have pol k (z : (p k).weight=0) (dis : ∀ u a,B.A k u≠A a) : dot (p k).val X.val≤0 := by
    have same : (p k).val=(fun j=> -((1:R)*(-(p k).val j))) := by funext j;grind only
    let sponsor := (HistoricalGuardSponsor.ofCover (p k) (B.am k) sp
          (fun j=> -(p k).val j) (1:R) (by grind only) z same).along τ ts
    exact X.polarOfDisjointCompactSponsor sp (p k).val sponsor dis
  have gd : dot (v (B.D d)) X.val≤0 := X.polar _ (B.dm d) sd (B.dz d)
  let U : Fin 3→Fin (n+7)→R := Fin.cases (motive:=fun _=>Fin (n+7)→R) (p i).val
    (Fin.cases (p j).val (fun _ : Fin 1=>v (B.D d)))
  obtain ⟨r,u,w,rp,up,wp,rel⟩ := tri
  let c : Fin 3→R := Fin.cases r (Fin.cases u (fun _ : Fin 1=>w))
  have cp l : 0<c l := Fin.cases (motive:=fun l=>0<c l) rp (Fin.cases (motive:=fun l=>0<c l.succ) up (fun _=>wp)) l
  have cz : coordinates U c=(fun _=>0) := by
    funext j
    rw [awgn_coordinates_three]
    exact rel j
  have Uo q : dot (U q) X.val=0 :=
    positive_dependency_polar_is_orthogonal U c cp cz X.val
      (Fin.cases (motive:=fun q=>dot (U q) X.val≤0) (pol i iz si)
        (Fin.cases (motive:=fun q=>dot (U q.succ) X.val≤0) (pol j jz sj) (fun _=>gd))) q
  have ti := X.orthogonalPositiveCore (B.A i) (B.am i) (B.az i) si (B.l i) (B.lp i) (B.lz i)
  have tj := X.orthogonalPositiveCore (B.A j) (B.am j) (B.az j) sj (B.l j) (B.lp j) (B.lz j)
  intro q
  refine Fin.cases (motive:=fun q=>dot (G q) X.val=0) (Uo 1) ?_ q
  refine Fin.cases (motive:=fun q=>dot (G q.succ) X.val=0) (Uo 2) ?_
  intro w
  exact Fin.addCases (motive:=fun w=>dot (Tail w) X.val=0)
    (fun w=>by simpa only [Tail,joinVectors,Fin.addCases_left] using ti w.succ)
    (fun w=>by simpa only [Tail,joinVectors,Fin.addCases_right] using tj w.succ) w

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
