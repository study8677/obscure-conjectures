import AWGNFourteenthHistoryTwoCoversLineFullClosure
import AWGNFourteenthRankFourMixedThenPureRetainedLine
import AWGNFourteenthThreeTailRankExact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot joinVectors)
open AwgnBisection (StrictSteps)

private theorem rank_five_mixed_pair_remaining {q : Nat} (hq : q=3) (i : Fin q) :
    ∃ j k,j≠i ∧ k≠i ∧ j≠k := by
  subst q
  exact (by decide : ∀ i : Fin 3,∃ j k,j≠i ∧ k≠i ∧ j≠k) i

set_option maxHeartbeats 18000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_five_three_covers_guard_initial_mixed_pair {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (ha : B.a=5) (count : base.length=h+f)
    (i : Fin B.q) (d : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  obtain ⟨j,k,ji,ki,jk⟩ := rank_five_mixed_pair_remaining hq i
  have rk := (B.three_tail_rank_exact count hq i j k (Ne.symm ji) (Ne.symm ki) jk).trans ha
  obtain ⟨H⟩ := B.low_one_guard_initial_activation i j (Ne.symm ji) d P iz u up ab K0 sp y yl
  obtain ⟨Q⟩ := B.low_one_guard_initial_activation i k (Ne.symm ki) d P iz u up ab K0 sp y yl
  let E := B.activatesOneProbes i d
  exact B.history_two_covers_line_full_closure j k jk P K0 sp y yl (by omega) H.stage
    H.mem H.inj H.jdis Q.jdis H.fdis H.pInd H.pW H.pY H.pTail Q.pTail H.pJ Q.pJ (by
      intro δ ds L Y S fs clk a
      let M := B.opposedSites j k
      have jM b c : B.A i b≠M c :=
        Fin.addCases (motive:=fun c=>B.A i b≠M c)
          (fun c=>by simpa only [M,opposedSites,Fin.addCases_left] using B.dis i j (Ne.symm ji) b c)
          (fun c=>by simpa only [M,opposedSites,Fin.addCases_right] using B.dis i k (Ne.symm ki) b c) c
      have dM b : B.D d≠M b := Fin.addCases (motive:=fun b=>B.D d≠M b)
        (fun b=>by simpa only [M,opposedSites,Fin.addCases_left] using B.da d j b)
        (fun b=>by simpa only [M,opposedSites,Fin.addCases_right] using B.da d k b) b
      let τ := fun t=>L.σ (δ t)
      have ts : StrictSteps τ := strict_steps_compose_sequences L.σ δ L.ss ds
      have cancel : (P.cov i).pk.val=(fun a=> -(u*v (B.D d) a)) :=
        funext (fun a=>awgn_add_eq_zero_negative _ _ (ab a))
      let S0 := (HistoricalGuardSponsor.ofCover (P.cov i).pk (B.am i) sp (v (B.D d)) u up iz cancel).along τ ts
      have dz := Y.noReturnFromSponsor sp (v (B.D d)) S0 jM (Y.polar _ (B.dm d) dM (B.dz d))
      have cI := Y.orthogonalPositiveCore (B.A i) (B.am i) (B.az i) jM (B.l i) (B.lp i) (B.lz i)
      exact Fin.addCases (motive:=fun a=>dot (E a) Y.val=0)
        (fun a=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_left] using cI a.succ)
        (fun _=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_right] using dz) a)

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
